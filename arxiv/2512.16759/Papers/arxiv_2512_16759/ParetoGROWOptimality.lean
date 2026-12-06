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

public import Papers.arxiv_2512_16759.ParetoBayes
public import Papers.arxiv_2512_16759.ParetoGROW
public import Papers.arxiv_2512_16759.RaoBlackwellEStats
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# GROW Optimality for the Pareto Shape Problem

This module completes the formalization of Appendix B.3 (`sec:pareto-grow`, `main.tex:370-440`) of
`arXiv:2512.16759v2`, proving that the likelihood ratio of the log-spacing statistic is growth-rate
optimal in worst case (GROW) for testing `α = α₀` against `α = α₁` in an i.i.d. `Pareto(m, α)`
sample of size `n ≥ 2` with unknown scale `m > 0` when `n * α₁ > 1`.

## Main declarations

- `Papers.arxiv_2512_16759.paretoShapeHyp`: fixed-shape Pareto parameter subset `α = α₀`.
- `Papers.arxiv_2512_16759.klDiv_paretoSampleMeasure_lt_top` and
  `Papers.arxiv_2512_16759.hasWellDefinedExpectation_extendLogUtility_paretoSample`:
  finite KL divergence between same-scale Pareto sample laws and well-definedness of `E[log E]`.
- `Papers.arxiv_2512_16759.paretoGROWEVar`, `Papers.arxiv_2512_16759.map_paretoLogSpacing`,
  `Papers.arxiv_2512_16759.isNullEVariable_paretoGROWEVar`, and
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_paretoGROWEVar`:
  candidate GROW e-variable `E*`, its `Gamma(n - 1, α)` law, null validity, and constant expected
  log-utility equal to `klDiv (gammaMeasure (n - 1) α₁) (gammaMeasure (n - 1) α₀)`.
- `Papers.arxiv_2512_16759.liftParetoStat` and
  `Papers.arxiv_2512_16759.paretoGROWEVar_isGROWEVariable`:
  measurable Doob-Dynkin lifting on sufficient-statistic coordinates and GROW optimality of `E*`
  under `n * α₁ > 1`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):

- Appendix B.3 (`main.tex:376-409`): finite KL divergence, well-defined GROW criterion, candidate
  e-variable `E*`, and statement of GROW optimality for `n α₁ > 1`.
- Appendix B.3 (`main.tex:408-440`): sufficient-statistic reduction, `Gamma(u, u)` Bayes mixture
  upper bound via KL tensorization, and limit `u ↓ 0`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `main.tex:373`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Parameter hypotheses and finite KL / log-utility well-definedness -/

section ParameterAndWellDefinedness

/-- Null or alternative Pareto parameter subset `{p : ParetoParam | p.1.2 = α}` with fixed shape
`α` and unknown scale `m > 0` (`main.tex:375-379`). -/
@[nolint defsWithUnderscore]
def paretoShapeHyp (α : ℝ) : Set ParetoParam :=
  {p : ParetoParam | p.1.2 = α}

lemma paretoShapeHyp_def (α : ℝ) :
    paretoShapeHyp α = {p : ParetoParam | p.1.2 = α} := by
  unfold paretoShapeHyp; rfl

@[simp]
lemma mem_paretoShapeHyp_iff {α : ℝ} {p : ParetoParam} :
    p ∈ paretoShapeHyp α ↔ p.1.2 = α := by
  rw [paretoShapeHyp_def, mem_ofPred_eq]

private lemma paretoMeasure_eq_withDensity_ratio {m α₁ α₀ : ℝ} (hm : 0 < m) (hα₁ : 0 < α₁)
    (hα₀ : 0 < α₀) :
    paretoMeasure m α₁ = (paretoMeasure m α₀).withDensity fun x ↦
      ENNReal.ofReal (if m ≤ x then (α₁ / α₀) * (x / m) ^ (-(α₁ - α₀)) else 1) := by
  have hq_meas : Measurable fun x : ℝ ↦
      ENNReal.ofReal (if m ≤ x then (α₁ / α₀) * (x / m) ^ (-(α₁ - α₀)) else 1) :=
    Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (ProbabilityTheory.measurable_paretoPDFReal m α₀).ennreal_ofReal hq_meas]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (paretoPDFReal_nonneg hm.le hα₀.le x)]
  congr 1
  by_cases hx : m ≤ x
  · have hxpos : 0 < x := lt_of_lt_of_le hm hx
    rw [paretoPDFReal, ite_eq_left hx, paretoPDFReal, ite_eq_left hx, ite_eq_left hx,
      Real.div_rpow hxpos.le hm.le]
    have hm_pow : m ^ α₀ / m ^ (-(α₁ - α₀)) = m ^ α₁ := by
      rw [← Real.rpow_sub hm]
      congr 1
      ring
    have hx_pow : x ^ (-(α₀ + 1)) * x ^ (-(α₁ - α₀)) = x ^ (-(α₁ + 1)) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc
      α₁ * m ^ α₁ * x ^ (-(α₁ + 1))
        = α₁ * (m ^ α₀ / m ^ (-(α₁ - α₀))) * (x ^ (-(α₀ + 1)) * x ^ (-(α₁ - α₀))) := by
            rw [hm_pow, hx_pow]
      _ = α₀ * m ^ α₀ * x ^ (-(α₀ + 1)) *
            ((α₁ / α₀) * (x ^ (-(α₁ - α₀)) / m ^ (-(α₁ - α₀)))) := by
            field_simp [hα₀.ne']
  · rw [paretoPDFReal, ite_eq_right hx, paretoPDFReal, ite_eq_right hx, zero_mul]

private lemma integrable_log_div_paretoMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ Real.log (x / m)) (paretoMeasure m α) := by
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ (α / 2)) (paretoMeasure m α) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff hm hα (α / 2)).mpr (by linarith)
  have hC : Integrable (fun x : ℝ ↦ ((2 / α) * m ^ (-(α / 2))) * x ^ (α / 2))
      (paretoMeasure m α) := hint_rpow.const_mul _
  refine Integrable.mono' hC ((measurable_id.div_const m).log).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici m α] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le hm hx
  have hxm_ge : 1 ≤ x / m := (one_le_div hm).mpr hx
  have hlog_nn : 0 ≤ Real.log (x / m) := Real.log_nonneg hxm_ge
  have hlog_le : Real.log (x / m) ≤ (2 / α) * (x / m) ^ (α / 2) := by
    have hq : 0 < α / 2 := half_pos hα
    have hrpow_pos : 0 < (x / m) ^ (α / 2) := Real.rpow_pos_of_pos (div_pos hxpos hm) _
    have h1 := Real.log_le_sub_one_of_pos hrpow_pos
    rw [Real.log_rpow (div_pos hxpos hm)] at h1
    have h2 : (α / 2) * Real.log (x / m) ≤ (x / m) ^ (α / 2) := by linarith
    calc
      Real.log (x / m) = (2 / α) * ((α / 2) * Real.log (x / m)) := by field_simp [hα.ne']
      _ ≤ (2 / α) * (x / m) ^ (α / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [Real.norm_of_nonneg hlog_nn]
  calc
    Real.log (x / m) ≤ (2 / α) * (x / m) ^ (α / 2) := hlog_le
    _ = (2 / α) * (x ^ (α / 2) / m ^ (α / 2)) := by rw [Real.div_rpow hxpos.le hm.le]
    _ = (2 / α) * m ^ (-(α / 2)) * x ^ (α / 2) := by
          rw [Real.rpow_neg hm.le, div_eq_mul_inv]; ring

/-- Finite KL divergence between two `n`-sample `Pareto(m, α)` laws sharing scale `m > 0`
(`main.tex:381`). -/
theorem klDiv_paretoSampleMeasure_lt_top {n : ℕ} {m α₀ α₁ : ℝ} (hm : 0 < m) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) :
    klDiv (paretoSampleMeasure n m α₁) (paretoSampleMeasure n m α₀) < ⊤ := by
  have : IsProbabilityMeasure (paretoMeasure m α₀) := isProbabilityMeasure_paretoMeasure hm hα₀
  have : IsProbabilityMeasure (paretoMeasure m α₁) := isProbabilityMeasure_paretoMeasure hm hα₁
  have : IsProbabilityMeasure (paretoSampleMeasure n m α₀) :=
    isProbabilityMeasure_paretoSampleMeasure hm hα₀
  have : IsProbabilityMeasure (paretoSampleMeasure n m α₁) :=
    isProbabilityMeasure_paretoSampleMeasure hm hα₁
  let f : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (if m ≤ x then (α₁ / α₀) * (x / m) ^ (-(α₁ - α₀)) else 1)
  have hf_meas : Measurable f :=
    Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  have hpi : paretoSampleMeasure n m α₁ =
      (paretoSampleMeasure n m α₀).withDensity fun x : Fin n → ℝ ↦ ∏ i : Fin n, f (x i) := by
    have h0 : (fun _ : Fin n ↦ paretoMeasure m α₁) =
        fun _ : Fin n ↦ (paretoMeasure m α₀).withDensity f :=
      funext fun _ ↦ paretoMeasure_eq_withDensity_ratio hm hα₁ hα₀
    have : ∀ _ : Fin n, SigmaFinite ((paretoMeasure m α₀).withDensity f) := by
      intro _; rw [← paretoMeasure_eq_withDensity_ratio hm hα₁ hα₀]; infer_instance
    rw [paretoSampleMeasure_def, paretoSampleMeasure_def, h0,
      TauCeti.pi_withDensity (fun _ : Fin n ↦ paretoMeasure m α₀) (fun _ ↦ hf_meas)]
  have hprod_meas : Measurable fun x : Fin n → ℝ ↦ ∏ i : Fin n, f (x i) :=
    Finset.measurable_prod _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hac : paretoSampleMeasure n m α₁ ≪ paretoSampleMeasure n m α₀ :=
    hpi ▸ withDensity_absolutelyContinuous _ _
  have hrn : (paretoSampleMeasure n m α₁).rnDeriv (paretoSampleMeasure n m α₀) =ᵐ[
      paretoSampleMeasure n m α₁] fun x : Fin n → ℝ ↦ ∏ i : Fin n, f (x i) :=
    hac.ae_le (hpi ▸ Measure.rnDeriv_withDensity (paretoSampleMeasure n m α₀) hprod_meas)
  have hae_ge : ∀ᵐ x : Fin n → ℝ ∂paretoSampleMeasure n m α₁, ∀ i : Fin n, m ≤ x i := by
    rw [paretoSampleMeasure_def]
    exact ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure m α₁) i).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_paretoMeasure_mem_Ici m α₁)
  have hllr_ae : llr (paretoSampleMeasure n m α₁) (paretoSampleMeasure n m α₀) =ᵐ[
      paretoSampleMeasure n m α₁] fun x : Fin n → ℝ ↦
      (n : ℝ) * Real.log (α₁ / α₀) - (α₁ - α₀) * ∑ i : Fin n, Real.log (x i / m) := by
    filter_upwards [hrn, hae_ge] with x hrx hx
    have hprod_eq : (∏ i : Fin n, f (x i)) =
        ENNReal.ofReal (∏ i : Fin n, (α₁ / α₀) * (x i / m) ^ (-(α₁ - α₀))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
        have := lt_of_lt_of_le hm (hx i)
        positivity]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [f]
      rw [ite_eq_left (hx i)]
    have hpos_prod : 0 < ∏ i : Fin n, (α₁ / α₀) * (x i / m) ^ (-(α₁ - α₀)) :=
      Finset.prod_pos fun i _ ↦ by
        have := lt_of_lt_of_le hm (hx i)
        positivity
    rw [llr_def]
    dsimp only
    rw [hrx, hprod_eq, ENNReal.toReal_ofReal hpos_prod.le, Real.log_prod fun i _ ↦ by
      have := lt_of_lt_of_le hm (hx i)
      positivity]
    have hterm : ∀ i : Fin n,
        Real.log ((α₁ / α₀) * (x i / m) ^ (-(α₁ - α₀))) =
          Real.log (α₁ / α₀) - (α₁ - α₀) * Real.log (x i / m) := fun i ↦ by
      have hxi : 0 < x i := lt_of_lt_of_le hm (hx i)
      rw [Real.log_mul (div_pos hα₁ hα₀).ne' (Real.rpow_pos_of_pos (div_pos hxi hm) _).ne',
        Real.log_rpow (div_pos hxi hm)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hint_coord : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ Real.log (x i / m)) (paretoSampleMeasure n m α₁) := by
    intro i
    have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x i)
        (paretoSampleMeasure n m α₁) (paretoMeasure m α₁) := by
      rw [paretoSampleMeasure_def]
      exact measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure m α₁) i
    have h1 : Integrable (fun y : ℝ ↦ Real.log (y / m))
        ((paretoSampleMeasure n m α₁).map fun x : Fin n → ℝ ↦ x i) := by
      rw [hmp.map_eq]
      exact integrable_log_div_paretoMeasure hm hα₁
    exact h1.comp_measurable (measurable_pi_apply i)
  have hint_fn : Integrable (fun x : Fin n → ℝ ↦
      (n : ℝ) * Real.log (α₁ / α₀) - (α₁ - α₀) * ∑ i : Fin n, Real.log (x i / m))
      (paretoSampleMeasure n m α₁) :=
    (integrable_const _).sub ((integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul _)
  have hint : Integrable (llr (paretoSampleMeasure n m α₁) (paretoSampleMeasure n m α₀))
      (paretoSampleMeasure n m α₁) :=
    (integrable_congr hllr_ae).mpr hint_fn
  exact lt_top_iff_ne_top.mpr (klDiv_ne_top_iff.mpr ⟨hac, hint⟩)

/-- Every null e-variable for `paretoShapeHyp α₀` has well-defined log-utility expectation strictly
below `⊤` under every alternative `paretoSampleMeasure n m α₁` (`main.tex:381`). -/
theorem hasWellDefinedExpectation_extendLogUtility_paretoSample {n : ℕ} {m α₀ α₁ : ℝ}
    (hm : 0 < m) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) {E : (Fin n → ℝ) → ℝ≥0∞}
    (hE : IsNullEVariable (fun p : ParetoParam ↦ paretoSampleMeasure n p.1.1 p.1.2)
      (paretoShapeHyp α₀) E) :
    HasWellDefinedExpectation (paretoSampleMeasure n m α₁) (fun x ↦ extendLogUtility (E x)) ∧
      erealExpectation (paretoSampleMeasure n m α₁) (fun x ↦ extendLogUtility (E x)) < ⊤ := by
  let P : ParetoParam → Measure (Fin n → ℝ) := fun p ↦ paretoSampleMeasure n p.1.1 p.1.2
  let p₀ : ParetoParam := ⟨(m, α₀), hm, hα₀⟩
  let p₁ : ParetoParam := ⟨(m, α₁), hm, hα₁⟩
  have hp₀ : p₀ ∈ paretoShapeHyp α₀ := rfl
  have hprob₀ : ∀ p ∈ paretoShapeHyp α₀, IsProbabilityMeasure (P p) := fun p _ ↦
    isProbabilityMeasure_paretoSampleMeasure p.2.1 p.2.2
  have : IsProbabilityMeasure (P p₁) := isProbabilityMeasure_paretoSampleMeasure hm hα₁
  have hkl : klDiv (P p₁) (P p₀) < ⊤ := klDiv_paretoSampleMeasure_lt_top hm hα₀ hα₁
  exact hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top
    (measure_mem_effectiveNull P hp₀) hprob₀ hkl
    hE (hE.isExtendedEVariable hp₀).measurable

end ParameterAndWellDefinedness

/-! ### Candidate GROW e-variable `E*` -/

section CandidateEVariable

/-- Candidate GROW e-variable `E* = (α₁ / α₀)^{n - 1} exp(-(α₁ - α₀) ∑ᵢ log(Xᵢ / X_{(1)}))`
(`main.tex:395-397`). -/
@[nolint defsWithUnderscore]
noncomputable def paretoGROWEVar (n : ℕ) (α₀ α₁ : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((α₁ / α₀) ^ (n - 1 : ℕ) * Real.exp (-(α₁ - α₀) * paretoLogSpacing x))

lemma paretoGROWEVar_def (n : ℕ) (α₀ α₁ : ℝ) (x : Fin n → ℝ) :
    paretoGROWEVar n α₀ α₁ x =
      ENNReal.ofReal ((α₁ / α₀) ^ (n - 1 : ℕ) * Real.exp (-(α₁ - α₀) * paretoLogSpacing x)) := by
  unfold paretoGROWEVar; rfl

@[fun_prop]
lemma measurable_paretoGROWEVar (n : ℕ) (α₀ α₁ : ℝ) :
    Measurable (paretoGROWEVar n α₀ α₁) := by
  rw [show paretoGROWEVar n α₀ α₁ = fun x ↦ ENNReal.ofReal ((α₁ / α₀) ^ (n - 1 : ℕ) *
      Real.exp (-(α₁ - α₀) * paretoLogSpacing x)) from funext (paretoGROWEVar_def n α₀ α₁)]
  fun_prop

/-- Marginal law of the log-spacing sum `∑ᵢ log(Xᵢ / X_{(1)})` under `paretoSampleMeasure n m α`
when `n ≥ 2` (`main.tex:385-387`). -/
theorem map_paretoLogSpacing {n : ℕ} (hn : 2 ≤ n) {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (paretoSampleMeasure n m α).map paretoLogSpacing = gammaMeasure ((n : ℝ) - 1) α := by
  have hnα : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega)) hα
  have : IsProbabilityMeasure (paretoMeasure m ((n : ℝ) * α)) :=
    isProbabilityMeasure_paretoMeasure hm hnα
  have hcomp : paretoLogSpacing (n := n) =
      Prod.snd ∘ fun x : Fin n → ℝ ↦ (sampleMin x, paretoLogSpacing x) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd
      (measurable_sampleMin.prodMk measurable_paretoLogSpacing),
    map_paretoSufficientStat hn hm hα, Measure.map_snd_prod, measure_univ, one_smul]

/-- The candidate `paretoGROWEVar n α₀ α₁` is a valid null e-variable under `paretoShapeHyp α₀`
for `n ≥ 2` (`main.tex:394-398`). -/
theorem isNullEVariable_paretoGROWEVar {n : ℕ} (hn : 2 ≤ n) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) :
    IsNullEVariable (fun p : ParetoParam ↦ paretoSampleMeasure n p.1.1 p.1.2)
      (paretoShapeHyp α₀) (paretoGROWEVar n α₀ α₁) := by
  have hshape : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : (α₁ / α₀) ^ ((n : ℝ) - 1) = (α₁ / α₀) ^ (n - 1 : ℕ) := by
    rw [hcast, Real.rpow_natCast]
  let q : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((α₁ / α₀) ^ ((n : ℝ) - 1) * Real.exp (-(α₁ - α₀) * y))
  have hq_meas : Measurable q := by fun_prop
  rw [isNullEVariable_iff]
  intro p hp
  rw [mem_paretoShapeHyp_iff] at hp
  rw [isExtendedEVariable_iff]
  refine ⟨measurable_paretoGROWEVar n α₀ α₁, ?_⟩
  have hE_eq : paretoGROWEVar n α₀ α₁ = fun x ↦ q (paretoLogSpacing x) := by
    ext x
    rw [paretoGROWEVar_def]
    dsimp only [q]
    rw [hpow]
  rw [hp, hE_eq,
    ← lintegral_map hq_meas measurable_paretoLogSpacing,
    map_paretoLogSpacing hn p.2.1 hα₀, ← setLIntegral_univ,
    ← withDensity_apply q MeasurableSet.univ,
    ← gammaMeasure_eq_withDensity_ratio hshape hα₁ hα₀]
  have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α₁) :=
    isProbabilityMeasure_gammaMeasure hshape hα₁
  rw [measure_univ]

/-- Expected log-utility of `paretoGROWEVar n α₀ α₁` under any alternative
`paretoSampleMeasure n m α₁` (`main.tex:406`). -/
theorem erealExpectation_extendLogUtility_paretoGROWEVar {n : ℕ} (hn : 2 ≤ n) {m α₀ α₁ : ℝ}
    (hm : 0 < m) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    erealExpectation (paretoSampleMeasure n m α₁)
        (fun x ↦ extendLogUtility (paretoGROWEVar n α₀ α₁ x)) =
      ((klDiv (gammaMeasure ((n : ℝ) - 1) α₁) (gammaMeasure ((n : ℝ) - 1) α₀)).toReal : EReal) := by
  have hshape : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    ((n : ℝ) - 1) * Real.log (α₁ / α₀) - (α₁ - α₀) * paretoLogSpacing x
  have hlog_eq : ∀ x : Fin n → ℝ,
      extendLogUtility (paretoGROWEVar n α₀ α₁ x) = (f x : EReal) := fun x ↦ by
    have hpos : 0 < (α₁ / α₀) ^ (n - 1 : ℕ) * Real.exp (-(α₁ - α₀) * paretoLogSpacing x) := by
      positivity
    rw [paretoGROWEVar_def, extendLogUtility_ofReal hpos,
      Real.log_mul (pow_ne_zero _ (div_pos hα₁ hα₀).ne') (Real.exp_pos _).ne',
      Real.log_pow, hcast, Real.log_exp]
    dsimp only [f]
    congr 1
    ring
  have : IsProbabilityMeasure (paretoSampleMeasure n m α₁) :=
    isProbabilityMeasure_paretoSampleMeasure hm hα₁
  have hsp_int : Integrable (paretoLogSpacing (n := n)) (paretoSampleMeasure n m α₁) := by
    have h1 : Integrable (fun y : ℝ ↦ y) ((paretoSampleMeasure n m α₁).map paretoLogSpacing) := by
      rw [map_paretoLogSpacing hn hm hα₁]
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hshape hα₁ 1
    exact h1.comp_measurable measurable_paretoLogSpacing
  have hf_int : Integrable f (paretoSampleMeasure n m α₁) :=
    (integrable_const _).sub (hsp_int.const_mul _)
  have hsp_integral : ∫ x : Fin n → ℝ, paretoLogSpacing x ∂(paretoSampleMeasure n m α₁) =
      ((n : ℝ) - 1) / α₁ := by
    calc
      ∫ x : Fin n → ℝ, paretoLogSpacing x ∂(paretoSampleMeasure n m α₁)
        = ∫ y : ℝ, y ∂((paretoSampleMeasure n m α₁).map paretoLogSpacing) :=
            (integral_map measurable_paretoLogSpacing.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y : ℝ, y ∂gammaMeasure ((n : ℝ) - 1) α₁ := by
            rw [map_paretoLogSpacing hn hm hα₁]
      _ = ((n : ℝ) - 1) / α₁ := TauCeti.Probability.integral_id_gammaMeasure hshape hα₁
  have hkl_nonneg :
      0 ≤ ((n : ℝ) - 1) * Real.log (α₁ / α₀) - (α₁ - α₀) * (((n : ℝ) - 1) / α₁) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hα₀ hα₁)
    rw [Real.log_div hα₀.ne' hα₁.ne', show Real.log α₀ - Real.log α₁ = -Real.log (α₁ / α₀) by
      rw [Real.log_div hα₁.ne' hα₀.ne']; ring] at hlog
    have hsub : (α₁ - α₀) / α₁ ≤ Real.log (α₁ / α₀) := by
      have : -(Real.log (α₁ / α₀)) ≤ α₀ / α₁ - 1 := hlog
      have hdiv : α₀ / α₁ - 1 = -((α₁ - α₀) / α₁) := by field_simp [hα₁.ne']; ring
      linarith
    have hfac : 0 ≤ Real.log (α₁ / α₀) - (α₁ - α₀) / α₁ := sub_nonneg.mpr hsub
    calc
      0 ≤ ((n : ℝ) - 1) * (Real.log (α₁ / α₀) - (α₁ - α₀) / α₁) :=
            mul_nonneg hshape.le hfac
      _ = ((n : ℝ) - 1) * Real.log (α₁ / α₀) - (α₁ - α₀) * (((n : ℝ) - 1) / α₁) := by
            ring
  rw [erealExpectation_eq_coe_integral hf_int (Eventually.of_forall hlog_eq),
    integral_sub (integrable_const _) (hsp_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hsp_integral,
    klDiv_gammaMeasure hshape hα₁ hα₀, ENNReal.toReal_ofReal hkl_nonneg]

end CandidateEVariable

/-! ### Sufficient-statistic lifting and GROW optimality -/

section GROWOptimality

/-- Lifting map from `(sampleMin, paretoLogSpacing)` coordinates `s : ℝ × ℝ` back to `Fin n → ℝ`.
When `n ≥ 2`, `0 < s.1`, and `0 ≤ s.2`, `(sampleMin, paretoLogSpacing) (liftParetoStat n s) = s`
(`main.tex:387-392`). -/
@[nolint defsWithUnderscore]
noncomputable def liftParetoStat (n : ℕ) (s : ℝ × ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then s.1 * Real.exp (max s.2 0) else s.1

lemma liftParetoStat_def (n : ℕ) (s : ℝ × ℝ) :
    liftParetoStat n s = fun i ↦ if i.1 = 0 then s.1 * Real.exp (max s.2 0) else s.1 := by
  unfold liftParetoStat; rfl

@[fun_prop]
lemma measurable_liftParetoStat (n : ℕ) : Measurable (liftParetoStat n) := by
  rw [show liftParetoStat n = fun s i ↦ if i.1 = 0 then s.1 * Real.exp (max s.2 0) else s.1 from
    funext (liftParetoStat_def n)]
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]; fun_prop
  · simp only [hi, ↓reduceIte]; exact measurable_fst

/-- The sample minimum of `liftParetoStat n s` recovers `s.1` for `n ≥ 2`, `0 < s.1`, `0 ≤ s.2`. -/
lemma sampleMin_liftParetoStat {n : ℕ} (hn : 2 ≤ n) {s : ℝ × ℝ} (hs1 : 0 < s.1)
    (hs2 : 0 ≤ s.2) :
    sampleMin (liftParetoStat n s) = s.1 := by
  have hn0 : 0 < n := by omega
  refine le_antisymm ?_ ?_
  · have h1 : liftParetoStat n s ⟨1, by omega⟩ = s.1 := by
      rw [liftParetoStat_def]
      simp
    exact (sampleMin_le (liftParetoStat n s) ⟨1, by omega⟩).trans_eq h1
  · refine (le_sampleMin_iff hn0).mpr fun i ↦ ?_
    rw [liftParetoStat_def]
    dsimp only
    split_ifs with hi
    · exact le_mul_of_one_le_right hs1.le (Real.one_le_exp (le_max_of_le_left hs2))
    · exact le_rfl

/-- The log-spacing sum of `liftParetoStat n s` recovers `s.2` for `n ≥ 2`, `0 < s.1`, `0 ≤ s.2`. -/
lemma paretoLogSpacing_liftParetoStat {n : ℕ} (hn : 2 ≤ n) {s : ℝ × ℝ} (hs1 : 0 < s.1)
    (hs2 : 0 ≤ s.2) :
    paretoLogSpacing (liftParetoStat n s) = s.2 := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  rw [paretoLogSpacing_def, sampleMin_liftParetoStat hn hs1 hs2,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀ : Real.log (liftParetoStat n s i₀ / s.1) = s.2 := by
    rw [liftParetoStat_def]
    simp only [i₀, ↓reduceIte, max_eq_left hs2, mul_div_cancel_left₀ _ hs1.ne', Real.log_exp]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, Real.log (liftParetoStat n s i / s.1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
    rw [liftParetoStat_def]
    simp only [hne, ↓reduceIte, div_self hs1.ne', Real.log_one]
  rw [hi₀, hrest, add_zero]

private lemma measurable_prod_paretoMeasure {Γ : Type*} [MeasurableSpace Γ] (β : ℝ)
    (ν : Measure Γ) [SFinite ν] :
    Measurable fun m : ℝ ↦ (paretoMeasure m β).prod ν := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [Measure.prod_apply hs]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hs)).comp
    (measurable_paretoMeasure β)

private lemma paretoBayesMarginal_prod_eq_bind {u β : ℝ} {Γ : Type*} [MeasurableSpace Γ]
    (ν : Measure Γ) [SFinite ν] :
    (paretoBayesMarginal u β).prod ν =
      (gammaMeasure u u).bind fun m ↦ (paretoMeasure m β).prod ν := by
  have hprod_meas : Measurable fun m : ℝ ↦ (paretoMeasure m β).prod ν :=
    measurable_prod_paretoMeasure β ν
  ext s hs
  rw [Measure.prod_apply hs, Measure.bind_apply hs hprod_meas.aemeasurable,
    paretoBayesMarginal_def,
    Measure.lintegral_bind (measurable_paretoMeasure β).aemeasurable
      (measurable_measure_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun m ↦ ?_
  rw [Measure.prod_apply hs]

private lemma lintegral_ofReal_add_le_of_ereal_le_sub {r : ℝ} {a b : ℝ≥0∞} (ha : a < ⊤)
    (h : (r : EReal) ≤ (a : EReal) - (b : EReal)) :
    ENNReal.ofReal r + b ≤ a + ENNReal.ofReal (-r) := by
  have hb_ne : b ≠ ⊤ := by
    intro hb
    rw [hb, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact (EReal.bot_lt_coe r).not_ge h
  have ha_eq : (a : EReal) = (a.toReal : EReal) := (EReal.coe_ennreal_toReal ha.ne).symm
  have hb_eq : (b : EReal) = (b.toReal : EReal) := (EReal.coe_ennreal_toReal hb_ne).symm
  rw [ha_eq, hb_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  have hr_decomp : r = max r 0 - max (-r) 0 := by
    rcases le_total 0 r with hr | hr <;> simp [hr]
  have hreal : max r 0 + b.toReal ≤ a.toReal + max (-r) 0 := by linarith
  have hnn_l1 : 0 ≤ max r 0 := le_max_right _ _
  have hnn_r2 : 0 ≤ max (-r) 0 := le_max_right _ _
  calc
    ENNReal.ofReal r + b
      = ENNReal.ofReal (max r 0) + ENNReal.ofReal b.toReal := by
          rw [ENNReal.ofReal_toReal hb_ne]
          rcases le_total 0 r with hr | hr
          · simp [hr]
          · simp [hr, ENNReal.ofReal_of_nonpos hr]
    _ = ENNReal.ofReal (max r 0 + b.toReal) :=
          (ENNReal.ofReal_add hnn_l1 ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal (a.toReal + max (-r) 0) := ENNReal.ofReal_le_ofReal hreal
    _ = a + ENNReal.ofReal (-r) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hnn_r2, ENNReal.ofReal_toReal ha.ne]
          rcases le_total 0 r with hr | hr
          · simp [hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr)]
          · simp [hr]

private lemma ereal_le_sub_of_lintegral_ineq {r : ℝ} {a b : ℝ≥0∞} (ha : a < ⊤)
    (h : ENNReal.ofReal r + b ≤ a + ENNReal.ofReal (-r)) :
    (r : EReal) ≤ (a : EReal) - (b : EReal) := by
  have hb : b < ⊤ := by
    have h1 : b ≤ a + ENNReal.ofReal (-r) := le_add_self.trans h
    exact h1.trans_lt (ENNReal.add_lt_top.mpr ⟨ha, ENNReal.ofReal_lt_top⟩)
  have hreal : (ENNReal.ofReal r + b).toReal ≤ (a + ENNReal.ofReal (-r)).toReal :=
    ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ha, ENNReal.ofReal_lt_top⟩).ne h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hb.ne,
    ENNReal.toReal_add ha.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal' (r := r), ENNReal.toReal_ofReal' (r := -r)] at hreal
  have hr_decomp : r = max r 0 - max (-r) 0 := by
    rcases le_total 0 r with hr | hr <;> simp [hr]
  have ha_eq : (a : EReal) = (a.toReal : EReal) := (EReal.coe_ennreal_toReal ha.ne).symm
  have hb_eq : (b : EReal) = (b.toReal : EReal) := (EReal.coe_ennreal_toReal hb.ne).symm
  rw [ha_eq, hb_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- **GROW optimality** (Appendix B.3 `sec:pareto-grow`, `main.tex:370-440`):
for `n ≥ 2` i.i.d. `Pareto(m, α)` observations with unknown scale `m > 0`, when `n * α₁ > 1`, the
candidate e-variable `paretoGROWEVar n α₀ α₁` is growth-rate optimal in worst case (GROW) for
testing `α = α₀` against `α = α₁`. -/
theorem paretoGROWEVar_isGROWEVariable {n : ℕ} (hn : 2 ≤ n) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hnα₁ : 1 < (n : ℝ) * α₁) :
    IsGROWEVariable (fun p : ParetoParam ↦ paretoSampleMeasure n p.1.1 p.1.2)
      (paretoShapeHyp α₀) (paretoShapeHyp α₁) (paretoGROWEVar n α₀ α₁) := by
  have hn0 : 0 < n := by omega
  have hshape : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hβ₀ : 0 < (n : ℝ) * α₀ := mul_pos (Nat.cast_pos.mpr hn0) hα₀
  have hβ₁ : 0 < (n : ℝ) * α₁ := mul_pos (Nat.cast_pos.mpr hn0) hα₁
  let P : ParetoParam → Measure (Fin n → ℝ) := fun p ↦ paretoSampleMeasure n p.1.1 p.1.2
  rw [isGROWEVariable_iff]
  refine ⟨isNullEVariable_paretoGROWEVar hn hα₀ hα₁, fun E hE ↦ ?_⟩
  let p₀ : ParetoParam := ⟨(1, α₀), zero_lt_one, hα₀⟩
  have hp₀ : p₀ ∈ paretoShapeHyp α₀ := rfl
  have hE_meas : Measurable E := (hE.isExtendedEVariable hp₀).measurable
  let S : (Fin n → ℝ) → ℝ × ℝ := fun x ↦ (sampleMin x, paretoLogSpacing x)
  have hS := isSufficientStatistic_pareto (n := n) (by omega)
  let G : (Fin n → ℝ) → ℝ≥0∞ := universalCondExp hS.sufficientSigmaField E hE_meas
  let H : ℝ × ℝ → ℝ≥0∞ := G ∘ liftParetoStat n
  have hG_null : IsNullEVariable P (paretoShapeHyp α₀) G :=
    isNullEVariable_universalCondExp hS (subset_univ _)
      (fun p _ ↦
        have : IsProbabilityMeasure (paretoSampleMeasure n p.1.1 p.1.2) :=
          isProbabilityMeasure_paretoSampleMeasure (n := n) p.2.1 p.2.2
        inferInstance)
      hE hE_meas
  have hG_comap : Measurable[MeasurableSpace.comap S inferInstance] G :=
    measurable_universalCondExp hS.sufficientSigmaField hE_meas
  have hG_meas : Measurable G := hG_comap.mono hS.sufficientSigmaField.le le_rfl
  have hH_meas : Measurable H := hG_meas.comp (measurable_liftParetoStat n)
  have hHG_ae : ∀ {m α : ℝ}, 0 < m → 0 < α →
      ∀ᵐ x : Fin n → ℝ ∂paretoSampleMeasure n m α, H (S x) = G x := by
    intro m α hm hα
    have : IsProbabilityMeasure (paretoMeasure m α) := isProbabilityMeasure_paretoMeasure hm hα
    have hae_ge : ∀ᵐ x : Fin n → ℝ ∂paretoSampleMeasure n m α, ∀ i : Fin n, m ≤ x i := by
      rw [paretoSampleMeasure_def]
      exact ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ paretoMeasure m α) i).quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_paretoMeasure_mem_Ici m α)
    filter_upwards [hae_ge] with x hx
    have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ lt_of_lt_of_le hm (hx i)
    have hmin_pos : 0 < sampleMin x := (lt_sampleMin_iff hn0).mpr hx_pos
    have hsp_nn : 0 ≤ paretoLogSpacing x := paretoLogSpacing_nonneg hx_pos
    have hS_eq : S (liftParetoStat n (S x)) = S x := by
      ext
      · exact sampleMin_liftParetoStat hn hmin_pos hsp_nn
      · exact paretoLogSpacing_liftParetoStat hn hmin_pos hsp_nn
    exact hG_comap.factorsThrough hS_eq
  let Q₀ : ℝ → Measure (ℝ × ℝ) := fun m ↦
    (paretoMeasure m ((n : ℝ) * α₀)).prod (gammaMeasure ((n : ℝ) - 1) α₀)
  let Q₁ : ℝ → Measure (ℝ × ℝ) := fun m ↦
    (paretoMeasure m ((n : ℝ) * α₁)).prod (gammaMeasure ((n : ℝ) - 1) α₁)
  have hQ₀_le : ∀ {m : ℝ}, 0 < m → ∫⁻ z, H z ∂Q₀ m ≤ 1 := by
    intro m hm
    have hmap : (paretoSampleMeasure n m α₀).map S = Q₀ m :=
      map_paretoSufficientStat hn hm hα₀
    rw [← hmap, lintegral_map hH_meas hS.measurable, lintegral_congr_ae (hHG_ae hm hα₀)]
    let pm₀ : ParetoParam := ⟨(m, α₀), hm, hα₀⟩
    exact (hG_null.isExtendedEVariable (show pm₀ ∈ paretoShapeHyp α₀ from rfl)).lintegral_le_one
  let c : EReal := ⨅ p ∈ paretoShapeHyp α₁, erealExpectation (P p) (fun x ↦ extendLogUtility (E x))
  have hc_le_Q₁ : ∀ {m : ℝ}, 0 < m →
      c ≤ erealExpectation (Q₁ m) (fun z ↦ extendLogUtility (H z)) := by
    intro m hm
    let pm₁ : ParetoParam := ⟨(m, α₁), hm, hα₁⟩
    have hpm₁ : pm₁ ∈ paretoShapeHyp α₁ := rfl
    have : IsProbabilityMeasure (P pm₁) := isProbabilityMeasure_paretoSampleMeasure hm hα₁
    have hwell := (hasWellDefinedExpectation_extendLogUtility_paretoSample hm hα₀ hα₁ hE).1
    have hwell_G := (hasWellDefinedExpectation_extendLogUtility_paretoSample hm hα₀ hα₁ hG_null).1
    have hrb := erealExpectation_extendConcaveUtility_le_universalCondExp hS (mem_univ pm₁)
      hE_meas strictConcaveOn_log_Ioi.concaveOn
      (by simpa only [extendConcaveUtility_log] using hwell)
      (by simpa only [extendConcaveUtility_log] using hwell_G)
    simp_rw [extendConcaveUtility_log] at hrb
    have hmap : (paretoSampleMeasure n m α₁).map S = Q₁ m :=
      map_paretoSufficientStat hn hm hα₁
    have hS_meas : Measurable S := hS.measurable
    have hpos_eq : ∫⁻ x, erealPosPart (extendLogUtility (G x)) ∂P pm₁ =
        ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂Q₁ m := by
      have hae : (fun x ↦ erealPosPart (extendLogUtility (G x))) =ᵐ[P pm₁]
          fun x ↦ erealPosPart (extendLogUtility (H (S x))) :=
        (hHG_ae hm hα₁).mono fun x hx ↦ by dsimp only; rw [hx]
      calc
        ∫⁻ x, erealPosPart (extendLogUtility (G x)) ∂P pm₁
          = ∫⁻ x, erealPosPart (extendLogUtility (H (S x))) ∂paretoSampleMeasure n m α₁ :=
              lintegral_congr_ae hae
        _ = ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂((paretoSampleMeasure n m α₁).map S) :=
              (lintegral_map (measurable_erealPosPart.comp
                (measurable_extendLogUtility.comp hH_meas)) hS_meas).symm
        _ = ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂Q₁ m := by rw [hmap]
    have hneg_eq : ∫⁻ x, erealNegPart (extendLogUtility (G x)) ∂P pm₁ =
        ∫⁻ z, erealNegPart (extendLogUtility (H z)) ∂Q₁ m := by
      have hae : (fun x ↦ erealNegPart (extendLogUtility (G x))) =ᵐ[P pm₁]
          fun x ↦ erealNegPart (extendLogUtility (H (S x))) :=
        (hHG_ae hm hα₁).mono fun x hx ↦ by dsimp only; rw [hx]
      calc
        ∫⁻ x, erealNegPart (extendLogUtility (G x)) ∂P pm₁
          = ∫⁻ x, erealNegPart (extendLogUtility (H (S x))) ∂paretoSampleMeasure n m α₁ :=
              lintegral_congr_ae hae
        _ = ∫⁻ z, erealNegPart (extendLogUtility (H z)) ∂((paretoSampleMeasure n m α₁).map S) :=
              (lintegral_map (measurable_erealNegPart.comp
                (measurable_extendLogUtility.comp hH_meas)) hS_meas).symm
        _ = ∫⁻ z, erealNegPart (extendLogUtility (H z)) ∂Q₁ m := by rw [hmap]
    have hHG_exp : erealExpectation (P pm₁) (fun x ↦ extendLogUtility (G x)) =
        erealExpectation (Q₁ m) (fun z ↦ extendLogUtility (H z)) := by
      rw [erealExpectation_def, erealExpectation_def, hpos_eq, hneg_eq]
    exact (iInf₂_le pm₁ hpm₁).trans (hrb.trans_eq hHG_exp)
  have hQ₁_meas : Measurable Q₁ :=
    have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α₁) :=
      isProbabilityMeasure_gammaMeasure hshape hα₁
    measurable_prod_paretoMeasure ((n : ℝ) * α₁) (gammaMeasure ((n : ℝ) - 1) α₁)
  have hQ₀_meas : Measurable Q₀ :=
    have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α₀) :=
      isProbabilityMeasure_gammaMeasure hshape hα₀
    measurable_prod_paretoMeasure ((n : ℝ) * α₀) (gammaMeasure ((n : ℝ) - 1) α₀)
  let K : ℝ≥0∞ := klDiv (gammaMeasure ((n : ℝ) - 1) α₁) (gammaMeasure ((n : ℝ) - 1) α₀)
  have hK_lt : K < ⊤ := by
    rw [show K = ENNReal.ofReal (((n : ℝ) - 1) * Real.log (α₁ / α₀) -
        (α₁ - α₀) * (((n : ℝ) - 1) / α₁)) from klDiv_gammaMeasure hshape hα₁ hα₀]
    exact ENNReal.ofReal_lt_top
  have hc_le_u : ∀ {u : ℝ}, 0 < u →
      c ≤ ((klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
        (paretoBayesMarginal u ((n : ℝ) * α₀)) + K).toReal : EReal) := by
    intro u hu
    have : IsProbabilityMeasure (gammaMeasure u u) := isProbabilityMeasure_gammaMeasure hu hu
    have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α₀) :=
      isProbabilityMeasure_gammaMeasure hshape hα₀
    have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α₁) :=
      isProbabilityMeasure_gammaMeasure hshape hα₁
    have : IsProbabilityMeasure (paretoBayesMarginal u ((n : ℝ) * α₀)) :=
      isProbabilityMeasure_paretoBayesMarginal hu hβ₀
    have : IsProbabilityMeasure (paretoBayesMarginal u ((n : ℝ) * α₁)) :=
      isProbabilityMeasure_paretoBayesMarginal hu hβ₁
    let P₀u := (paretoBayesMarginal u ((n : ℝ) * α₀)).prod (gammaMeasure ((n : ℝ) - 1) α₀)
    let P₁u := (paretoBayesMarginal u ((n : ℝ) * α₁)).prod (gammaMeasure ((n : ℝ) - 1) α₁)
    have hP₀_bind : P₀u = (gammaMeasure u u).bind Q₀ :=
      paretoBayesMarginal_prod_eq_bind (gammaMeasure ((n : ℝ) - 1) α₀)
    have hP₁_bind : P₁u = (gammaMeasure u u).bind Q₁ :=
      paretoBayesMarginal_prod_eq_bind (gammaMeasure ((n : ℝ) - 1) α₁)
    have hH_P₀ : ∫⁻ z, H z ∂P₀u ≤ 1 := by
      rw [hP₀_bind, Measure.lintegral_bind hQ₀_meas.aemeasurable hH_meas.aemeasurable]
      calc
        ∫⁻ m, ∫⁻ z, H z ∂Q₀ m ∂gammaMeasure u u
          ≤ ∫⁻ _ : ℝ, 1 ∂gammaMeasure u u := lintegral_mono_ae (by
              filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u] with m hm
              exact hQ₀_le hm)
        _ = 1 := by simp
    have hKL_marg : klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
        (paretoBayesMarginal u ((n : ℝ) * α₀)) < ⊤ :=
      (klDiv_paretoBayesMarginal_le hn hα₀ hα₁ hnα₁ hu).trans_lt ENNReal.ofReal_lt_top
    have hKL_eq : klDiv P₁u P₀u =
        klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
          (paretoBayesMarginal u ((n : ℝ) * α₀)) + K :=
      TauCeti.klDiv_prod_prod
    have hKL_ne : klDiv P₁u P₀u ≠ ⊤ := by
      rw [hKL_eq]
      exact (ENNReal.add_lt_top.mpr ⟨hKL_marg, hK_lt⟩).ne
    have hpos_P₁ : ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂P₁u < ⊤ :=
      lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv hKL_ne hH_meas hH_P₀
    have hexp_KL : erealExpectation P₁u (fun z ↦ extendLogUtility (H z)) ≤
        ((klDiv P₁u P₀u).toReal : EReal) :=
      erealExpectation_extendLogUtility_le_klDiv hKL_ne hH_meas hH_P₀
    have hc_le_P₁ : c ≤ erealExpectation P₁u (fun z ↦ extendLogUtility (H z)) := by
      by_cases hc_bot : c = ⊥
      · rw [hc_bot]; exact bot_le
      have hc_top : c ≠ ⊤ := by
        let p₁ : ParetoParam := ⟨(1, α₁), zero_lt_one, hα₁⟩
        have hp₁ : p₁ ∈ paretoShapeHyp α₁ := rfl
        have hlt := (hasWellDefinedExpectation_extendLogUtility_paretoSample
          zero_lt_one hα₀ hα₁ hE).2
        exact ((iInf₂_le p₁ hp₁).trans_lt hlt).ne
      set r : ℝ := c.toReal
      have hc_eq : c = (r : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
      let A : ℝ → ℝ≥0∞ := fun m ↦ ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂Q₁ m
      let B : ℝ → ℝ≥0∞ := fun m ↦ ∫⁻ z, erealNegPart (extendLogUtility (H z)) ∂Q₁ m
      have hpos_meas : Measurable fun z ↦ erealPosPart (extendLogUtility (H z)) :=
        measurable_erealPosPart.comp (measurable_extendLogUtility.comp hH_meas)
      have hneg_meas : Measurable fun z ↦ erealNegPart (extendLogUtility (H z)) :=
        measurable_erealNegPart.comp (measurable_extendLogUtility.comp hH_meas)
      have hA_meas : Measurable A := (Measure.measurable_lintegral hpos_meas).comp hQ₁_meas
      have hB_meas : Measurable B := (Measure.measurable_lintegral hneg_meas).comp hQ₁_meas
      have hA_bind : ∫⁻ z, erealPosPart (extendLogUtility (H z)) ∂P₁u =
          ∫⁻ m, A m ∂gammaMeasure u u := by
        rw [hP₁_bind, Measure.lintegral_bind hQ₁_meas.aemeasurable hpos_meas.aemeasurable]
      have hB_bind : ∫⁻ z, erealNegPart (extendLogUtility (H z)) ∂P₁u =
          ∫⁻ m, B m ∂gammaMeasure u u := by
        rw [hP₁_bind, Measure.lintegral_bind hQ₁_meas.aemeasurable hneg_meas.aemeasurable]
      have hA_int_lt : ∫⁻ m, A m ∂gammaMeasure u u < ⊤ := hA_bind ▸ hpos_P₁
      have hA_ae_lt : ∀ᵐ m ∂gammaMeasure u u, A m < ⊤ :=
        ae_lt_top hA_meas hA_int_lt.ne
      have hineq_ae : ∀ᵐ m ∂gammaMeasure u u,
          ENNReal.ofReal r + B m ≤ A m + ENNReal.ofReal (-r) := by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u, hA_ae_lt] with m hm hAm
        have hsub : (r : EReal) ≤ (A m : EReal) - (B m : EReal) := by
          rw [← hc_eq, ← erealExpectation_def]
          exact hc_le_Q₁ hm
        exact lintegral_ofReal_add_le_of_ereal_le_sub hAm hsub
      have hineq_int :
          ENNReal.ofReal r + ∫⁻ m, B m ∂gammaMeasure u u ≤
            (∫⁻ m, A m ∂gammaMeasure u u) + ENNReal.ofReal (-r) := by
        have hmono := lintegral_mono_ae hineq_ae
        rw [lintegral_add_left measurable_const, lintegral_add_right A measurable_const] at hmono
        simpa only [lintegral_const, measure_univ, mul_one] using hmono
      rw [hc_eq, erealExpectation_def, hA_bind, hB_bind]
      exact ereal_le_sub_of_lintegral_ineq hA_int_lt hineq_int
    exact hc_le_P₁.trans (hKL_eq ▸ hexp_KL)
  have htend_kl : Tendsto (fun u : ℝ ↦
      ((klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
        (paretoBayesMarginal u ((n : ℝ) * α₀)) + K).toReal : EReal))
      (𝓝[>] 0) (𝓝 (K.toReal : EReal)) := by
    have htend0 := tendsto_klDiv_paretoBayesMarginal hn hα₀ hα₁ hnα₁
    have htend_add : Tendsto (fun u : ℝ ↦
        klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
          (paretoBayesMarginal u ((n : ℝ) * α₀)) + K) (𝓝[>] 0) (𝓝 (0 + K)) :=
      htend0.add tendsto_const_nhds
    rw [zero_add] at htend_add
    have htend_toReal : Tendsto (fun u : ℝ ↦
        (klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
          (paretoBayesMarginal u ((n : ℝ) * α₀)) + K).toReal) (𝓝[>] 0) (𝓝 K.toReal) :=
      (ENNReal.continuousAt_toReal hK_lt.ne).tendsto.comp htend_add
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp htend_toReal
  have hc_le_K : c ≤ (K.toReal : EReal) :=
    ge_of_tendsto htend_kl (eventually_nhdsWithin_of_forall fun u hu ↦ hc_le_u hu)
  have hK_le_rhs : (K.toReal : EReal) ≤
      ⨅ p ∈ paretoShapeHyp α₁,
        erealExpectation (P p) (fun x ↦ extendLogUtility (paretoGROWEVar n α₀ α₁ x)) := by
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    rw [mem_paretoShapeHyp_iff] at hp
    change (K.toReal : EReal) ≤
      erealExpectation (paretoSampleMeasure n p.1.1 p.1.2)
        (fun x ↦ extendLogUtility (paretoGROWEVar n α₀ α₁ x))
    rw [hp, erealExpectation_extendLogUtility_paretoGROWEVar hn p.2.1 hα₀ hα₁]
  exact hc_le_K.trans hK_le_rhs

end GROWOptimality

end Papers.arxiv_2512_16759
