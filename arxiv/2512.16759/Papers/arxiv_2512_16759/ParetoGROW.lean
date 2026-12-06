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

public import Papers.arxiv_2512_16759.ParetoSufficiency
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ConditionalProbability
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF
import TauCeti.Probability.Moments.Determinacy

/-!
# GROW E-Variable for Pareto Data

This module formalizes Malik's (1970) joint distribution theorem for sufficient statistics in
the Pareto model from Appendix B.3 (`sec:pareto-grow`, `main.tex:383-392`) of `arXiv:2512.16759v2`:

- **Malik's (1970) joint distribution**: pushforward law `map_paretoSufficientStat` showing
  `(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)})) ~ Pareto(m, nα) ⊗ Gamma(n - 1, α)` for `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2512_16759.map_paretoSufficientStat`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):

- Appendix B.3 (`main.tex:383-392`): Malik's (1970) joint distribution for the Pareto order
  minimum and log-spacing sum.

## Formalization Notes

See `Papers/arxiv_2512_16759/ParetoSufficiency.lean` and `README.md#formalization-notes`
regarding the missing `x_{(1)}^{-n(α + 1)}` factor in `main.tex:373`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Malik's (1970) joint distribution -/

section MalikJointLaw

private lemma map_mul_exp_expMeasure {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    (expMeasure β).map (fun y ↦ m * Real.exp y) = paretoMeasure m β := by
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have : IsProbabilityMeasure (paretoMeasure m β) := isProbabilityMeasure_paretoMeasure hm hβ
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    TauCeti.Probability.cdf_paretoMeasure_eq hm hβ x]
  by_cases hx : x < m
  · rw [ite_eq_left hx]
    have hsub : (fun y ↦ m * Real.exp y) ⁻¹' Iic x ⊆ Iio 0 := by
      intro y hy
      by_contra h
      have h1 : 1 ≤ Real.exp y := Real.one_le_exp (not_lt.mp h)
      have h2 : m ≤ m * Real.exp y := le_mul_of_one_le_right hm.le h1
      linarith [show m * Real.exp y ≤ x from hy]
    refine measureReal_mono_null hsub ?_
    rw [measureReal_def, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iio, lintegral_exponentialPDF_of_nonpos le_rfl,
      ENNReal.toReal_zero]
  · rw [ite_eq_right hx]
    have hmle : m ≤ x := not_lt.mp hx
    have hxpos : 0 < x := lt_of_lt_of_le hm hmle
    have hpre : (fun y ↦ m * Real.exp y) ⁻¹' Iic x = Iic (Real.log (x / m)) := by
      ext y
      simp only [mem_preimage, mem_Iic]
      rw [Real.le_log_iff_exp_le (div_pos hxpos hm), le_div_iff₀' hm]
    have hlog_nn : 0 ≤ Real.log (x / m) := Real.log_nonneg ((one_le_div hm).mpr hmle)
    rw [hpre, ← cdf_eq_real, cdf_expMeasure_eq hβ, ite_eq_left hlog_nn]
    congr 1
    rw [show -(β * Real.log (x / m)) = Real.log (x / m) * (-β) by ring,
      ← Real.rpow_def_of_pos (div_pos hxpos hm), Real.rpow_neg (div_nonneg hxpos.le hm.le),
      ← Real.inv_rpow (div_nonneg hxpos.le hm.le) β, inv_div]

private lemma pi_expMeasure_eq_withDensity (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r) =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal r (y i)) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (expMeasure r) :=
    fun _ ↦ isProbabilityMeasure_expMeasure hr
  have hexp : (fun _ : Fin n ↦ expMeasure r) =
      fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl
  rw [hexp, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ ↦ (measurable_exponentialPDFReal r).ennreal_ofReal)]
  congr 1; ext y
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ exponentialPDFReal_nonneg hr _).symm

private lemma mgf_expSpacings {n : ℕ} (hn : 2 ≤ n) {α s t : ℝ} (hα : 0 < α)
    (hs : s < (n : ℝ) * α) (ht : t < α) :
    ∫ y : Fin n → ℝ, Real.exp (s * sampleMin y + t * ∑ i : Fin n, (y i - sampleMin y))
        ∂(Measure.pi fun _ : Fin n ↦ expMeasure α) =
      mgf id (expMeasure ((n : ℝ) * α)) s * mgf id (gammaMeasure ((n : ℝ) - 1) α) t := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set β := α - t
  have hβ : 0 < β := sub_pos.mpr ht
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  have hpi_α := pi_expMeasure_eq_withDensity n hα
  have hpi_β := pi_expMeasure_eq_withDensity n hβ
  have hpoint : ∀ y : Fin n → ℝ,
      (∏ i : Fin n, exponentialPDFReal α (y i)) *
          Real.exp (s * sampleMin y + t * ∑ i : Fin n, (y i - sampleMin y)) =
        (α / β) ^ n * (Real.exp ((s - (n : ℝ) * t) * sampleMin y) *
          ∏ i : Fin n, exponentialPDFReal β (y i)) := by
    intro y
    by_cases hy : ∀ i : Fin n, 0 ≤ y i
    · have hpdf : ∀ {r : ℝ}, ∏ i : Fin n, exponentialPDFReal r (y i) =
          r ^ n * Real.exp (-r * ∑ i : Fin n, y i) := fun {r} ↦ by
        have ht_eq : ∀ i : Fin n, exponentialPDFReal r (y i) = r * Real.exp (-(r * y i)) :=
          fun i ↦ by
            rw [exponentialPDFReal, gammaPDFReal, ite_eq_left (hy i), Real.rpow_one,
              Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
        simp_rw [ht_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]
      rw [hpdf (r := α), hpdf (r := β)]
      have hsum :
          ∑ i : Fin n, (y i - sampleMin y) = (∑ i : Fin n, y i) - (n : ℝ) * sampleMin y := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum, div_pow, div_mul_eq_mul_div,
        show α ^ n * (Real.exp ((s - (n : ℝ) * t) * sampleMin y) *
            (β ^ n * Real.exp (-β * ∑ i : Fin n, y i))) =
          (α ^ n * (Real.exp ((s - (n : ℝ) * t) * sampleMin y) *
            Real.exp (-β * ∑ i : Fin n, y i))) * β ^ n by ring,
        mul_div_cancel_right₀ _ (pow_ne_zero n hβ.ne')]
      calc
        α ^ n * Real.exp (-α * ∑ i : Fin n, y i) *
            Real.exp (s * sampleMin y + t * ((∑ i : Fin n, y i) - (n : ℝ) * sampleMin y))
          = α ^ n * (Real.exp (-α * ∑ i : Fin n, y i) *
              Real.exp (s * sampleMin y + t * ((∑ i : Fin n, y i) - (n : ℝ) * sampleMin y))) := by
            ring
        _ = α ^ n * Real.exp (-α * ∑ i : Fin n, y i +
              (s * sampleMin y + t * ((∑ i : Fin n, y i) - (n : ℝ) * sampleMin y))) := by
            rw [← Real.exp_add]
        _ = α ^ n * Real.exp ((s - (n : ℝ) * t) * sampleMin y + -β * ∑ i : Fin n, y i) := by
            congr 2; dsimp [β]; ring
        _ = α ^ n * (Real.exp ((s - (n : ℝ) * t) * sampleMin y) *
              Real.exp (-β * ∑ i : Fin n, y i)) := by
            rw [Real.exp_add]
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have h0 : ∀ {r : ℝ}, ∏ j : Fin n, exponentialPDFReal r (y j) = 0 := fun {r} ↦
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [exponentialPDFReal, gammaPDFReal, ite_eq_right (not_le.mpr hi)])
      simp [h0 (r := α), h0 (r := β)]
  have hlaw_min : HasLaw (sampleMin (n := n)) (expMeasure ((n : ℝ) * β))
      (Measure.pi fun _ : Fin n ↦ expMeasure β) := by
    have hindep : iIndepFun (fun i : Fin n ↦ fun y : Fin n → ℝ ↦ y i)
        (Measure.pi fun _ : Fin n ↦ expMeasure β) := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) (expMeasure β)
        (Measure.pi fun _ : Fin n ↦ expMeasure β) := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hmin := TauCeti.Probability.hasLaw_min_iid_expMeasure hβ hindep hlaw
    have hfun : (fun ω : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i) =
        sampleMin (n := n) := by
      ext ω; exact (sampleMin_eq_inf' hn0 ω).symm
    rw [hfun, Fintype.card_fin] at hmin
    exact hmin
  have hst : s - (n : ℝ) * t < (n : ℝ) * β := by dsimp [β]; linarith
  have hmgf_min : ∫ y : Fin n → ℝ, Real.exp ((s - (n : ℝ) * t) * sampleMin y)
      ∂(Measure.pi fun _ : Fin n ↦ expMeasure β) =
      ((n : ℝ) * β) / ((n : ℝ) * β - (s - (n : ℝ) * t)) := by
    have hcomp := hlaw_min.integral_comp
      (f := fun z : ℝ ↦ Real.exp ((s - (n : ℝ) * t) * z)) (by fun_prop)
    change ∫ y : Fin n → ℝ, Real.exp ((s - (n : ℝ) * t) * sampleMin y)
      ∂(Measure.pi fun _ : Fin n ↦ expMeasure β) =
      ∫ z : ℝ, Real.exp ((s - (n : ℝ) * t) * z) ∂expMeasure ((n : ℝ) * β) at hcomp
    rw [hcomp, ← TauCeti.Probability.mgf_id_expMeasure (mul_pos (Nat.cast_pos.mpr hn0) hβ) hst]
    rfl
  have hmeas_α : Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal α (y i))) := by fun_prop
  have hmeas_β : Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal β (y i))) := by fun_prop
  rw [hpi_α, integral_withDensity_eq_integral_toReal_smul hmeas_α
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal_α : ∀ y : Fin n → ℝ,
      (ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal α (y i))).toReal =
        ∏ i : Fin n, exponentialPDFReal α (y i) := fun y ↦
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ exponentialPDFReal_nonneg hα _)
  have htoReal_β : ∀ y : Fin n → ℝ,
      (ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal β (y i))).toReal =
        ∏ i : Fin n, exponentialPDFReal β (y i) := fun y ↦
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ exponentialPDFReal_nonneg hβ _)
  simp_rw [smul_eq_mul, htoReal_α, hpoint, integral_const_mul]
  have hback : ∫ y : Fin n → ℝ, Real.exp ((s - (n : ℝ) * t) * sampleMin y) *
      ∏ i : Fin n, exponentialPDFReal β (y i) =
      ∫ y : Fin n → ℝ, Real.exp ((s - (n : ℝ) * t) * sampleMin y)
        ∂(Measure.pi fun _ : Fin n ↦ expMeasure β) := by
    rw [hpi_β, integral_withDensity_eq_integral_toReal_smul hmeas_β
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext y
    rw [smul_eq_mul, htoReal_β, mul_comm]
  rw [hback, hmgf_min,
    TauCeti.Probability.mgf_id_expMeasure (mul_pos (Nat.cast_pos.mpr hn0) hα) hs,
    TauCeti.Probability.mgf_id_gammaMeasure (by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith) hα ht]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hsub_eq : (n : ℝ) * β - (s - (n : ℝ) * t) = (n : ℝ) * α - s := by dsimp [β]; ring
  rw [hsub_eq, div_pow, div_mul_div_comm, mul_comm (β ^ n), ← div_mul_div_comm]
  have h1 : α ^ n / ((n : ℝ) * α - s) * ((n : ℝ) * β / β ^ n) =
      (n : ℝ) * α / ((n : ℝ) * α - s) * (α / β) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ', div_pow]
      field_simp [hn_ne, hβ_ne, hα.ne']
  rw [h1]
  congr 1
  have hcast : (-((n : ℝ) - 1)) = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [show 1 - t / α = β / α by dsimp [β]; field_simp [hα.ne'], hcast,
    Real.rpow_neg (div_nonneg hβ.le hα.le), Real.rpow_natCast, ← inv_pow, inv_div]

private lemma map_expSpacings {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin n ↦ expMeasure α).map
        (fun y : Fin n → ℝ ↦ (sampleMin y, ∑ i : Fin n, (y i - sampleMin y))) =
      (expMeasure ((n : ℝ) * α)).prod (gammaMeasure ((n : ℝ) - 1) α) := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hshape : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have : IsProbabilityMeasure (expMeasure ((n : ℝ) * α)) :=
    isProbabilityMeasure_expMeasure (mul_pos (Nat.cast_pos.mpr hn0) hα)
  have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α) :=
    isProbabilityMeasure_gammaMeasure hshape hα
  set S : (Fin n → ℝ) → ℝ × ℝ := fun y ↦ (sampleMin y, ∑ i : Fin n, (y i - sampleMin y))
  have hS : Measurable S := measurable_sampleMin.prodMk
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).sub measurable_sampleMin)
  set μ := (Measure.pi fun _ : Fin n ↦ expMeasure α).map S
  set ν := (expMeasure ((n : ℝ) * α)).prod (gammaMeasure ((n : ℝ) - 1) α)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hS MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν := inferInstance
  have hμ_nonneg : ∀ᵐ z ∂μ, z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    change μ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))ᶜ = 0
    rw [Measure.map_apply hS (measurableSet_Ici.prod measurableSet_Ici).compl]
    have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ expMeasure α), ∀ i : Fin n, 0 < y i :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ expMeasure α) i).quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_pos_expMeasure α)
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
    intro hy_pos
    exact hy ⟨mem_Ici.mpr ((lt_sampleMin_iff hn0).mpr hy_pos).le,
      mem_Ici.mpr (by
        dsimp only [S]
        exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (sampleMin_le y i))⟩
  have hν_nonneg : ∀ᵐ z ∂ν, z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    have h1 := TauCeti.Probability.ae_pos_expMeasure ((n : ℝ) * α)
    have h2 := TauCeti.Probability.ae_pos_gammaMeasure ((n : ℝ) - 1) α
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.prod measurableSet_Ici)]
    filter_upwards [h1] with z1 hz1
    filter_upwards [h2] with z2 hz2
    exact ⟨hz1.le, hz2.le⟩
  have hlaw_fst : μ.map Prod.fst = expMeasure ((n : ℝ) * α) := by
    rw [Measure.map_map measurable_fst hS]
    have hindep : iIndepFun (fun i : Fin n ↦ fun y : Fin n → ℝ ↦ y i)
        (Measure.pi fun _ : Fin n ↦ expMeasure α) := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) (expMeasure α)
        (Measure.pi fun _ : Fin n ↦ expMeasure α) := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hmin := TauCeti.Probability.hasLaw_min_iid_expMeasure hα hindep hlaw
    have hfun : (fun ω : Fin n → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i) =
        sampleMin (n := n) := by
      ext ω; exact (sampleMin_eq_inf' hn0 ω).symm
    rw [hfun, Fintype.card_fin] at hmin
    exact hmin.map_eq
  have hint_both : ∀ {s t : ℝ}, s < (n : ℝ) * α → t ≤ 0 →
      Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * z.1 + t * z.2)) μ ∧
      Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * z.1 + t * z.2)) ν ∧
      ∫ z : ℝ × ℝ, Real.exp (s * z.1 + t * z.2) ∂μ =
        ∫ z : ℝ × ℝ, Real.exp (s * z.1 + t * z.2) ∂ν := by
    intro s t hs ht
    have ht_lt : t < α := lt_of_le_of_lt ht hα
    have hint_ν : Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * z.1 + t * z.2)) ν := by
      simp_rw [Real.exp_add]
      exact ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff
        (mul_pos (Nat.cast_pos.mpr hn0) hα)).mpr hs).mul_prod
        (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hshape hα ht_lt)
    have hint_fst : Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * z.1)) μ := by
      have h1 : Integrable (fun z1 : ℝ ↦ Real.exp (s * z1)) (expMeasure ((n : ℝ) * α)) :=
        (TauCeti.Probability.integrable_exp_mul_expMeasure_iff
          (mul_pos (Nat.cast_pos.mpr hn0) hα)).mpr hs
      rw [← hlaw_fst] at h1
      exact h1.comp_measurable measurable_fst
    have hint_μ : Integrable (fun z : ℝ × ℝ ↦ Real.exp (s * z.1 + t * z.2)) μ := by
      refine Integrable.mono' hint_fst (by fun_prop) ?_
      filter_upwards [hμ_nonneg] with z hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg ht (mem_Ici.mp hz.2)])
    refine ⟨hint_μ, hint_ν, ?_⟩
    rw [integral_map hS.aemeasurable (by fun_prop), mgf_expSpacings hn hα hs ht_lt]
    simp_rw [Real.exp_add]
    rw [integral_prod_mul (f := fun z1 : ℝ ↦ Real.exp (s * z1))
      (g := fun z2 : ℝ ↦ Real.exp (t * z2))]
    rfl
  set δ := min (1 : ℝ) ((n : ℝ) * α / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos (mul_pos (Nat.cast_pos.mpr hn0) hα))
  have h1d_fst : ∀ {t : ℝ}, t ≤ 0 →
      (μ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * z.2))).map Prod.fst =
        (ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * z.2))).map Prod.fst := by
    intro t ht
    set μt := (μ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * z.2))).map Prod.fst
    set νt := (ν.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * z.2))).map Prod.fst
    have hfin : ∀ {ρ : Measure (ℝ × ℝ)}, IsProbabilityMeasure ρ →
        (∀ᵐ z ∂ρ, z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) →
        IsFiniteMeasure (ρ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (t * z.2))) :=
      fun {ρ} _ hρ_nn ↦ ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          ∫⁻ z, ENNReal.ofReal (Real.exp (t * z.2)) ∂ρ
            ≤ ∫⁻ _ : ℝ × ℝ, 1 ∂ρ := lintegral_mono_ae (by
              filter_upwards [hρ_nn] with z hz
              exact ENNReal.ofReal_le_one.mpr
                (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (mem_Ici.mp hz.2))))
          _ = 1 := by simp
          _ < ⊤ := ENNReal.one_lt_top⟩
    have : IsFiniteMeasure μt := by have := hfin inferInstance hμ_nonneg; infer_instance
    have : IsFiniteMeasure νt := by have := hfin inferInstance hν_nonneg; infer_instance
    refine TauCeti.Measure.ext_of_mgf ?_ ?_
    · rw [mem_interior]
      refine ⟨Ioo (-δ) δ, fun s hs ↦ ?_, isOpen_Ioo, ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
      have hs_lt : s < (n : ℝ) * α := by
        have : s < δ := hs.2
        have : δ ≤ (n : ℝ) * α / 2 := min_le_right _ _
        linarith [mul_pos (Nat.cast_pos.mpr hn0) hα]
      obtain ⟨hint_μ, _, _⟩ := hint_both hs_lt ht
      rw [integrableExpSet, mem_ofPred_eq,
        integrable_map_measure (by fun_prop) measurable_fst.aemeasurable,
        integrable_withDensity_iff_integrable_smul' (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hint_μ.congr (ae_of_all _ fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]
    · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hs
      have hs_lt : s < (n : ℝ) * α := by
        have : s < δ := hs.2
        have : δ ≤ (n : ℝ) * α / 2 := min_le_right _ _
        linarith [mul_pos (Nat.cast_pos.mpr hn0) hα]
      obtain ⟨_, _, heq⟩ := hint_both hs_lt ht
      simp only [mgf, id_eq]
      rw [integral_map measurable_fst.aemeasurable (by fun_prop),
        integral_map measurable_fst.aemeasurable (by fun_prop),
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : ∀ z : ℝ × ℝ,
          (ENNReal.ofReal (Real.exp (t * z.2))).toReal • Real.exp (s * z.1) =
            Real.exp (s * z.1 + t * z.2) := fun z ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]
      simp_rw [hrew]
      exact heq
  set w : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * z.2))
  have hw_meas : Measurable w := by fun_prop
  have hfin_w : ∀ {ρ : Measure (ℝ × ℝ)}, IsProbabilityMeasure ρ →
      (∀ᵐ z ∂ρ, z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) → IsFiniteMeasure (ρ.withDensity w) :=
    fun {ρ} _ hρ_nn ↦ ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ z, w z ∂ρ
          ≤ ∫⁻ _ : ℝ × ℝ, 1 ∂ρ := lintegral_mono_ae (by
            filter_upwards [hρ_nn] with z hz
            exact ENNReal.ofReal_le_one.mpr
              (Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hz.2])))
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top⟩
  have hw_eq : μ.withDensity w = ν.withDensity w := by
    have : IsFiniteMeasure (μ.withDensity w) := hfin_w inferInstance hμ_nonneg
    have : IsFiniteMeasure (ν.withDensity w) := hfin_w inferInstance hν_nonneg
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    set μA := (μ.restrict (A ×ˢ univ)).withDensity w
    set νA := (ν.restrict (A ×ˢ univ)).withDensity w
    have hfinA : ∀ {ρ : Measure (ℝ × ℝ)}, IsProbabilityMeasure ρ →
        (∀ᵐ z ∂ρ, z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) →
        IsFiniteMeasure ((ρ.restrict (A ×ˢ univ)).withDensity w) := fun {ρ} _ hρ_nn ↦ ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ z, w z ∂ρ.restrict (A ×ˢ univ)
          ≤ ∫⁻ z, w z ∂ρ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ∫⁻ _ : ℝ × ℝ, 1 ∂ρ := lintegral_mono_ae (by
            filter_upwards [hρ_nn] with z hz
            exact ENNReal.ofReal_le_one.mpr
              (Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hz.2])))
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top⟩
    have h1d_snd : μA.map Prod.snd = νA.map Prod.snd := by
      have : IsFiniteMeasure (μA.map Prod.snd) := by
        have := hfinA inferInstance hμ_nonneg; infer_instance
      have : IsFiniteMeasure (νA.map Prod.snd) := by
        have := hfinA inferInstance hν_nonneg; infer_instance
      refine TauCeti.Measure.ext_of_mgf ?_ ?_
      · rw [mem_interior]
        refine ⟨Ioo (-(1 / 2 : ℝ)) (1 / 2), fun u hu ↦ ?_, isOpen_Ioo,
          ⟨by norm_num, by norm_num⟩⟩
        rw [integrableExpSet, mem_ofPred_eq,
          integrable_map_measure (by fun_prop) measurable_snd.aemeasurable,
          integrable_withDensity_iff_integrable_smul' hw_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine (Integrable.of_bound (by fun_prop) 1 ?_).mono_measure Measure.restrict_le_self
        filter_upwards [hμ_nonneg] with z hz
        dsimp only [Function.comp_def, id_eq]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hu2 : u ≤ 1 / 2 := hu.2.le
        have hz2 : 0 ≤ z.2 := mem_Ici.mp hz.2
        nlinarith
      · filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
        have ht_nonpos : u - 1 / 2 ≤ 0 := by linarith [hu.2]
        have hmeas_eq := congrArg (fun m : Measure ℝ ↦ m A) (h1d_fst ht_nonpos)
        simp only [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA)]
          at hmeas_eq
        simp only [mgf, id_eq]
        rw [integral_map measurable_snd.aemeasurable (by fun_prop),
          integral_map measurable_snd.aemeasurable (by fun_prop),
          integral_withDensity_eq_integral_toReal_smul hw_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul hw_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hrew : ∀ z : ℝ × ℝ,
            (w z).toReal • Real.exp (u * z.2) = Real.exp ((u - 1 / 2) * z.2) := fun z ↦ by
          rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
          congr 1; ring
        simp_rw [hrew]
        have hpre : (Prod.fst ⁻¹' A : Set (ℝ × ℝ)) = A ×ˢ univ := by ext z; simp
        have hint_toReal : ∀ {ρ : Measure (ℝ × ℝ)},
            ∫ z in A ×ˢ univ, Real.exp ((u - 1 / 2) * z.2) ∂ρ =
              (∫⁻ z in Prod.fst ⁻¹' A,
                ENNReal.ofReal (Real.exp ((u - 1 / 2) * z.2)) ∂ρ).toReal :=
          fun {ρ} ↦ by
            rw [hpre, integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop)]
        rw [hint_toReal, hint_toReal]
        exact congrArg ENNReal.toReal hmeas_eq
    have hbox : ∀ {ρ : Measure (ℝ × ℝ)},
        (ρ.withDensity w) (A ×ˢ B) = (((ρ.restrict (A ×ˢ univ)).withDensity w).map Prod.snd) B :=
      fun {ρ} ↦ by
        have hset : (Prod.snd ⁻¹' B ∩ (A ×ˢ univ) : Set (ℝ × ℝ)) = A ×ˢ B := by
          ext z; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, and_comm]
        rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB),
          withDensity_apply _ (hA.prod hB), Measure.restrict_restrict (measurable_snd hB), hset]
    rw [hbox, hbox, h1d_snd]
  have hcancel : ∀ {ρ : Measure (ℝ × ℝ)}, (ρ.withDensity w).withDensity w⁻¹ = ρ := fun {ρ} ↦ by
    rw [← withDensity_mul _ hw_meas hw_meas.inv]
    have h1 : w * w⁻¹ = 1 := by
      ext z
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top
    rw [h1, withDensity_one]
  calc
    μ = (μ.withDensity w).withDensity w⁻¹ := hcancel.symm
    _ = (ν.withDensity w).withDensity w⁻¹ := by rw [hw_eq]
    _ = ν := hcancel

/-- Malik's (1970) joint distribution theorem: for `n ≥ 2` i.i.d. `Pareto(m, α)` observations,
`(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)})) ~ Pareto(m, nα) ⊗ Gamma(n - 1, α)` (`main.tex:383-386`). -/
theorem map_paretoSufficientStat {n : ℕ} (hn : 2 ≤ n) {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (paretoSampleMeasure n m α).map (fun x : Fin n → ℝ ↦ (sampleMin x, paretoLogSpacing x)) =
      (paretoMeasure m ((n : ℝ) * α)).prod (gammaMeasure ((n : ℝ) - 1) α) := by
  have hn0 : 0 < n := by omega
  have hshape : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnα : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn0) hα
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have : IsProbabilityMeasure (paretoMeasure m α) := isProbabilityMeasure_paretoMeasure hm hα
  have : IsProbabilityMeasure (expMeasure ((n : ℝ) * α)) := isProbabilityMeasure_expMeasure hnα
  have : IsProbabilityMeasure (paretoMeasure m ((n : ℝ) * α)) :=
    isProbabilityMeasure_paretoMeasure hm hnα
  have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) - 1) α) :=
    isProbabilityMeasure_gammaMeasure hshape hα
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ m * Real.exp (y i)
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun i ↦
    measurable_const.mul (measurable_pi_apply i).exp
  have hpi : (Measure.pi fun _ : Fin n ↦ expMeasure α).map T = paretoSampleMeasure n m α := by
    rw [paretoSampleMeasure_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hT_meas (MeasurableSet.univ_pi hs)]
    have hpre : T ⁻¹' Set.pi univ s = Set.pi univ fun i ↦ (fun u ↦ m * Real.exp u) ⁻¹' s i := by
      ext y; simp [T]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (by fun_prop) (hs i), map_mul_exp_expMeasure hm hα]
  have hmin_T : ∀ y : Fin n → ℝ, sampleMin (T y) = m * Real.exp (sampleMin y) := by
    intro y
    rw [sampleMin_eq_inf' hn0, sampleMin_eq_inf' hn0]
    refine le_antisymm ?_ ?_
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ y
      calc
        Finset.univ.inf' _ (T y) ≤ T y i := Finset.inf'_le (T y) (Finset.mem_univ i)
        _ = m * Real.exp (Finset.univ.inf' _ y) := by dsimp only [T]; rw [hi]
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.inf'_le y (Finset.mem_univ i)))
        hm.le
  have hsp_T : ∀ y : Fin n → ℝ, paretoLogSpacing (T y) = ∑ i : Fin n, (y i - sampleMin y) := by
    intro y
    rw [paretoLogSpacing_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmin_T y, mul_div_mul_left _ _ hm.ne', ← Real.exp_sub, Real.log_exp]
  set S : (Fin n → ℝ) → ℝ × ℝ := fun x ↦ (sampleMin x, paretoLogSpacing x)
  have hS_meas : Measurable S := measurable_sampleMin.prodMk measurable_paretoLogSpacing
  set φ : ℝ × ℝ → ℝ × ℝ := Prod.map (fun u ↦ m * Real.exp u) id
  have hφ_meas : Measurable φ := (measurable_const.mul Real.measurable_exp).prodMap measurable_id
  have hcomp :
      S ∘ T = φ ∘ fun y : Fin n → ℝ ↦ (sampleMin y, ∑ i : Fin n, (y i - sampleMin y)) := by
    ext y <;> simp [S, φ, hmin_T y, hsp_T y]
  rw [← hpi, Measure.map_map hS_meas hT_meas, hcomp, ← Measure.map_map hφ_meas (by fun_prop),
    map_expSpacings hn hα]
  refine (Measure.prod_eq fun {A B} hA hB ↦ ?_).symm
  rw [Measure.map_apply hφ_meas (hA.prod hB)]
  have hpre : φ ⁻¹' (A ×ˢ B) = ((fun u ↦ m * Real.exp u) ⁻¹' A) ×ˢ B := by
    ext z; simp [φ]
  rw [hpre, Measure.prod_prod, ← Measure.map_apply (by fun_prop) hA, map_mul_exp_expMeasure hm hnα]

end MalikJointLaw

end Papers.arxiv_2512_16759
