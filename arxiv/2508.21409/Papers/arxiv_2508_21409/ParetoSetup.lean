module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pareto Integral Representations and Derivative Identities

Formalization of Sections 2–3 of A. J. E. M. Janssen, *Analysis of quantities determining the
critical inverse temperature in the annealed Potts model with Pareto vertex weights*
(`arXiv:2508.21409v3`).

## Main declarations

* `integral_id_paretoWeightMeasure`: first moment $\mathbb{E}[W] = (\tau - 1) / (\tau - 2)$.
* `integrable_sq_paretoWeightMeasure`: finite second moment $\mathbb{E}[W^2] < \infty$ for
  $\tau > 3$.
* `paretoF0_eq`: master-integral formula $\mathcal{F}_0(t) = 1 - q(\tau - 2) D(t)$ (`\ref{e35}`).
* `paretoK_eq`: master-integral representation of $\mathcal{K}(t)$ (`\ref{e16}`).
* `hasDerivAt_paretoD`: derivative formula for $D(t)$ (`\ref{e36}`).
* `hasDerivAt_paretoK`, `hasDerivAt_deriv_paretoK`: first and second derivative representations
  (`\ref{e17}`, `\ref{e18}`).

## Source correspondence

* `2026juliArxiv.tex` (`arXiv:2508.21409v3`), Section 2
  (`\ref{e16}`–`\ref{e19}`) and Section 3 (`\ref{e34}`–`\ref{e36}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Moments of the Pareto Vertex Weight Distribution -/

/-- Integrability of power functions $w \mapsto w^p$ against `paretoWeightMeasure τ` whenever
$p < \tau - 1$. -/
theorem integrable_rpow_paretoWeightMeasure {τ p : ℝ} (hτ : 1 < τ) (hp : p < τ - 1) :
    Integrable (fun w ↦ w ^ p) (paretoWeightMeasure τ) := by
  have hmeas : Measurable (ProbabilityTheory.paretoPDF 1 (τ - 1)) :=
    (ProbabilityTheory.measurable_paretoPDFReal 1 (τ - 1)).ennreal_ofReal
  rw [paretoWeightMeasure_def, ProbabilityTheory.paretoMeasure,
    integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integrableOn_univ, ← union_compl_self (Ici (1 : ℝ)), compl_Ici, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcongr : EqOn (fun x ↦ (τ - 1) * x ^ (p - τ))
        (fun x ↦ x ^ p * (ProbabilityTheory.paretoPDF 1 (τ - 1) x).toReal) (Ici (1 : ℝ)) := by
      intro x hx
      dsimp only
      have h1x : (1 : ℝ) ≤ x := mem_Ici.mp hx
      have hx0 : 0 < x := by linarith
      have hnonneg : 0 ≤ (τ - 1) * (1 : ℝ) ^ (τ - 1) * x ^ (-((τ - 1) + 1)) := by
        positivity [sub_pos.mpr hτ]
      rw [ProbabilityTheory.paretoPDF_of_le h1x, ENNReal.toReal_ofReal hnonneg]
      have hpow : -((τ - 1) + 1) = -τ := by ring
      rw [one_rpow, mul_one, hpow, ← mul_assoc, mul_comm (x ^ p), mul_assoc,
        ← Real.rpow_add hx0]
      congr 2
    have hdom : IntegrableOn (fun x : ℝ ↦ (τ - 1) * x ^ (p - τ)) (Ici (1 : ℝ)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (a := p - τ) (by linarith) zero_lt_one).const_mul (τ - 1)
    exact IntegrableOn.congr_fun hdom hcongr measurableSet_Ici
  · refine IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ ?_) measurableSet_Iio
    simp [ProbabilityTheory.paretoPDF_of_lt (mem_Iio.mp hx)]

/-- First moment of the Pareto vertex weight distribution (`\ref{e15}`, `\ref{e35}`):
$\mathbb{E}[W] = \frac{\tau - 1}{\tau - 2}$ for $\tau > 2$. -/
theorem integral_id_paretoWeightMeasure {τ : ℝ} (hτ : 2 < τ) :
    ∫ w, w ∂(paretoWeightMeasure τ) = (τ - 1) / (τ - 2) := by
  have hint : Integrable (fun w : ℝ ↦ w) (paretoWeightMeasure τ) := by
    simpa using integrable_rpow_paretoWeightMeasure (by linarith) (p := 1) (by linarith)
  rw [pareto_weight_integral_eq (by linarith) hint]
  have hcongr : EqOn (fun w ↦ ((τ - 1) * w ^ (-τ)) * w)
      (fun w ↦ (τ - 1) * w ^ (-(τ - 1))) (Ioi (1 : ℝ)) := by
    intro w hw
    dsimp only
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    calc
      ((τ - 1) * w ^ (-τ)) * w = (τ - 1) * (w ^ (-τ) * w ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = (τ - 1) * w ^ (-(τ - 1)) := by
        rw [← Real.rpow_add hw0]
        congr 1
        ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one, one_rpow]
  have hden : -(τ - 1) + 1 ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Second moment integrability $\mathbb{E}[W^2] < \infty$ for $\tau > 3$ (`\ref{sec1}`). -/
theorem integrable_sq_paretoWeightMeasure {τ : ℝ} (hτ : 3 < τ) :
    Integrable (fun w ↦ w ^ 2) (paretoWeightMeasure τ) := by
  simpa using integrable_rpow_paretoWeightMeasure (by linarith) (p := 2) (by linarith)

/-! ### Properties of the Master Integral $D(t)$ (`\ref{e19}`, `\ref{e36}`) -/

/-- Integrability of the $D(t)$ integrand on $(1, \infty)$ for $\tau > 2$, $q > 2$, $t \ge 0$. -/
theorem integrableOn_paretoD {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 ≤ t) :
    IntegrableOn (fun w ↦ w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)) (Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun w : ℝ ↦ (1 / (q - 1)) * w ^ (-(τ - 1))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).const_mul (1 / (q - 1))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with w hw
  have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
  have htw : 0 ≤ t * w := mul_nonneg ht hw0.le
  have hexp : 1 ≤ Real.exp (t * w) := Real.one_le_exp htw
  have hden : q - 1 ≤ Real.exp (t * w) + q - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hw0.le _) (by linarith))]
  have hpow : w ^ (-τ + 1) = w ^ (-(τ - 1)) := by
    congr 1
    ring
  rw [hpow, div_eq_mul_inv, mul_comm (1 / (q - 1))]
  gcongr
  simpa [one_div] using inv_anti₀ hq1 hden

/-- Positivity of $D(t)$ for $\tau > 2$, $q > 2$, $t \ge 0$. -/
theorem paretoD_pos {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 ≤ t) :
    0 < paretoD τ q t := by
  rw [paretoD_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) ⊆ Function.support
        (fun w ↦ w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)) := by
      intro w hw
      have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
      have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
      have hden : 0 < Real.exp (t * w) + q - 1 := by linarith
      have hpos : 0 < w ^ (-τ + 1) / (Real.exp (t * w) + q - 1) :=
        div_pos (Real.rpow_pos_of_pos hw0 _) hden
      exact hpos.ne'
    calc
      (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
      _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) :=
          measure_mono (subset_inter hsub Subset.rfl)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with w hw
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
    have hden : 0 < Real.exp (t * w) + q - 1 := by linarith
    exact div_nonneg (Real.rpow_nonneg hw0.le _) hden.le
  · exact integrableOn_paretoD hτ hq ht

/-- Evaluation at $t = 0$: $D(0) = \frac{1}{q (\tau - 2)}$. -/
theorem paretoD_zero {τ q : ℝ} (hτ : 2 < τ) (hq : 2 < q) :
    paretoD τ q 0 = 1 / (q * (τ - 2)) := by
  rw [paretoD_def]
  have hcongr : EqOn (fun w ↦ w ^ (-τ + 1) / (Real.exp (0 * w) + q - 1))
      (fun w ↦ (1 / q) * w ^ (-(τ - 1))) (Ioi (1 : ℝ)) := by
    intro w _
    dsimp only
    simp only [zero_mul, Real.exp_zero]
    have h1 : (1 : ℝ) + q - 1 = q := by ring
    have h2 : -τ + 1 = -(τ - 1) := by ring
    rw [h1, h2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one, one_rpow]
  have hq0 : q ≠ 0 := by linarith
  have hden : -(τ - 1) + 1 ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Upper bound $D(t) < \frac{1}{(e^t + q - 1)(\tau - 2)}$ for $t > 0$ (`\ref{e88}`). -/
theorem paretoD_lt_inv {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 < t) :
    paretoD τ q t < 1 / ((Real.exp t + q - 1) * (τ - 2)) := by
  have hden0 : 0 < Real.exp t + q - 1 := by
    have := Real.exp_pos t
    linarith
  have hrhs : 1 / ((Real.exp t + q - 1) * (τ - 2)) =
      ∫ w in Ioi (1 : ℝ), w ^ (-(τ - 1)) / (Real.exp t + q - 1) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,
      integral_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one, one_rpow]
    have hden : -(τ - 1) + 1 ≠ 0 := by linarith
    have hτ2 : τ - 2 ≠ 0 := by linarith
    have hden_ne : Real.exp t + q - 1 ≠ 0 := hden0.ne'
    field_simp
    ring
  rw [paretoD_def, hrhs, ← sub_pos, ← integral_sub
    ((integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).div_const _)
    (integrableOn_paretoD hτ hq ht.le)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) ⊆ Function.support
        (fun w ↦ w ^ (-(τ - 1)) / (Real.exp t + q - 1) -
          w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)) := by
      intro w hw
      have hw1 : 1 < w := mem_Ioi.mp hw
      have hw0 : 0 < w := by linarith
      have hpow : -τ + 1 = -(τ - 1) := by ring
      rw [Function.mem_support, hpow, ne_eq, sub_eq_zero]
      intro heq
      have htw : t < t * w := by nlinarith
      have hlt : w ^ (-(τ - 1)) / (Real.exp (t * w) + q - 1) <
          w ^ (-(τ - 1)) / (Real.exp t + q - 1) := by
        gcongr
      linarith
    calc
      (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
      _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) :=
          measure_mono (subset_inter hsub Subset.rfl)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with w hw
    have hw1 : 1 < w := mem_Ioi.mp hw
    have hw0 : 0 < w := by linarith
    have hpow : -τ + 1 = -(τ - 1) := by ring
    have htw : t < t * w := by nlinarith
    dsimp only [Pi.zero_apply]
    rw [hpow, sub_nonneg]
    gcongr
  · exact ((integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).div_const _).sub
      (integrableOn_paretoD hτ hq ht.le)

/-- Derivative formula for $D(t)$ (`\ref{e36}`):
$$D'(t) = \frac{\tau - 2}{t} D(t) - \frac{1}{t (e^t + q - 1)}, \qquad t > 0.$$ -/
theorem hasDerivAt_paretoD {τ q t : ℝ} (hτ : 3 < τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (paretoD τ q)
      (((τ - 2) / t) * paretoD τ q t - 1 / (t * (Real.exp t + q - 1))) t := by
  let I1 : ℝ :=
    ∫ w in Ioi (1 : ℝ), w ^ (-τ + 2) * Real.exp (t * w) / (Real.exp (t * w) + q - 1) ^ 2
  have hint_I1 : IntegrableOn
      (fun w ↦ w ^ (-τ + 2) * Real.exp (t * w) / (Real.exp (t * w) + q - 1) ^ 2)
      (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun w : ℝ ↦ (1 / (q - 1)) * w ^ (-(τ - 2))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(τ - 2)) (by linarith) zero_lt_one).const_mul
        (1 / (q - 1))
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with w hw
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
    have hq1 : 0 < q - 1 := by linarith
    have hden1 : q - 1 ≤ Real.exp (t * w) + q - 1 := by linarith
    have hden2 : Real.exp (t * w) ≤ Real.exp (t * w) + q - 1 := by linarith
    rw [Real.norm_of_nonneg (by positivity [Real.rpow_pos_of_pos hw0 (-τ + 2)])]
    have hpow : w ^ (-τ + 2) = w ^ (-(τ - 2)) := by
      congr 1
      ring
    rw [hpow]
    calc
      w ^ (-(τ - 2)) * Real.exp (t * w) / (Real.exp (t * w) + q - 1) ^ 2
        ≤ w ^ (-(τ - 2)) * (Real.exp (t * w) + q - 1) / (Real.exp (t * w) + q - 1) ^ 2 := by
          gcongr
      _ = w ^ (-(τ - 2)) / (Real.exp (t * w) + q - 1) := by
          have hne : Real.exp (t * w) + q - 1 ≠ 0 := by linarith
          field_simp
      _ ≤ (1 / (q - 1)) * w ^ (-(τ - 2)) := by
          rw [div_eq_mul_inv, mul_comm (1 / (q - 1))]
          gcongr
          simpa [one_div] using inv_anti₀ hq1 hden1
  have hderiv_D : HasDerivAt (paretoD τ q) (-I1) t := by
    let bound : ℝ → ℝ := fun w ↦ (1 / (q - 1)) * w ^ (-(τ - 2))
    have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(τ - 2)) (by linarith) zero_lt_one).const_mul
        (1 / (q - 1))
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun s w ↦ w ^ (-τ + 1) / (Real.exp (s * w) + q - 1))
      (F' := fun s w ↦ -(w ^ (-τ + 2) * Real.exp (s * w) / (Real.exp (s * w) + q - 1) ^ 2))
      (x₀ := t) (s := Ioi (t / 2)) (bound := bound)
      (Ioi_mem_nhds (by linarith))
      (Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (integrableOn_paretoD (by linarith) hq ht.le)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with w hw s hs
        have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
        have hs0 : 0 < s := by linarith [mem_Ioi.mp hs]
        have hexp : 0 < Real.exp (s * w) := Real.exp_pos (s * w)
        have hq1 : 0 < q - 1 := by linarith
        have hden1 : q - 1 ≤ Real.exp (s * w) + q - 1 := by linarith
        have hden2 : Real.exp (s * w) ≤ Real.exp (s * w) + q - 1 := by linarith
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg
          (by positivity [Real.rpow_pos_of_pos hw0 (-τ + 2)])]
        have hpow : w ^ (-τ + 2) = w ^ (-(τ - 2)) := by
          congr 1
          ring
        rw [hpow]
        calc
          w ^ (-(τ - 2)) * Real.exp (s * w) / (Real.exp (s * w) + q - 1) ^ 2
            ≤ w ^ (-(τ - 2)) * (Real.exp (s * w) + q - 1) / (Real.exp (s * w) + q - 1) ^ 2 := by
              gcongr
          _ = w ^ (-(τ - 2)) / (Real.exp (s * w) + q - 1) := by
              have hne : Real.exp (s * w) + q - 1 ≠ 0 := by linarith
              field_simp
          _ ≤ bound w := by
              dsimp [bound]
              rw [div_eq_mul_inv, mul_comm (1 / (q - 1))]
              gcongr
              simpa [one_div] using inv_anti₀ hq1 hden1)
      hbound_int
      (by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with w hw s _
        have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
        have hexp : 0 < Real.exp (s * w) := Real.exp_pos (s * w)
        have hden : Real.exp (s * w) + q - 1 ≠ 0 := by linarith
        have h1 : HasDerivAt (fun u ↦ Real.exp (u * w) + q - 1) (Real.exp (s * w) * w) s := by
          have := ((hasDerivAt_id s).mul_const w).exp.add_const (q - 1)
          simpa [add_sub_assoc] using this
        have h2 := (h1.inv hden).const_mul (w ^ (-τ + 1))
        convert h2 using 1
        · ext u
          simp [div_eq_mul_inv]
        · have hpow : w ^ (-τ + 1) * w = w ^ (-τ + 2) := by
            calc
              w ^ (-τ + 1) * w = w ^ (-τ + 1) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = w ^ (-τ + 2) := by
                rw [← Real.rpow_add hw0]
                congr 1
                ring
          field_simp
          nlinarith [hpow])
    have hd' : HasDerivAt (paretoD τ q)
        (∫ w in Ioi (1 : ℝ), -(w ^ (-τ + 2) * Real.exp (t * w) / (Real.exp (t * w) + q - 1) ^ 2))
        t := hd.2
    rwa [integral_neg] at hd'
  let g : ℝ → ℝ := fun w ↦ -(w ^ (-τ + 2) / ((τ - 2) * (Real.exp (t * w) + q - 1)))
  let g' : ℝ → ℝ := fun w ↦ w ^ (-τ + 1) / (Real.exp (t * w) + q - 1) +
    (t / (τ - 2)) * (w ^ (-τ + 2) * Real.exp (t * w) / (Real.exp (t * w) + q - 1) ^ 2)
  have hg_deriv : ∀ w ∈ Ici (1 : ℝ), HasDerivAt g (g' w) w := by
    intro w hw
    have hw0 : 0 < w := by linarith [mem_Ici.mp hw]
    have hτ2 : τ - 2 ≠ 0 := by linarith
    have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
    have hden : Real.exp (t * w) + q - 1 ≠ 0 := by linarith
    have hp : HasDerivAt (fun x ↦ x ^ (-τ + 2)) ((-τ + 2) * w ^ (-τ + 2 - 1)) w :=
      Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
    have hd_den : HasDerivAt (fun x ↦ (τ - 2) * (Real.exp (t * x) + q - 1))
        ((τ - 2) * (Real.exp (t * w) * t)) w := by
      have := (((hasDerivAt_id w).const_mul t).exp.add_const (q - 1)).const_mul (τ - 2)
      simpa [add_sub_assoc] using this
    have hquot := (hp.div hd_den (mul_ne_zero hτ2 hden)).neg
    convert hquot using 1
    have hpow1 : -τ + 2 - 1 = -τ + 1 := by ring
    have hpow2 : w ^ (-τ + 2) = w ^ (-τ + 1) * w := by
      calc
        w ^ (-τ + 2) = w ^ (-τ + 1 + 1) := by
          congr 1
          ring
        _ = w ^ (-τ + 1) * w ^ (1 : ℝ) := Real.rpow_add hw0 _ _
        _ = w ^ (-τ + 1) * w := by rw [Real.rpow_one]
    dsimp [g']
    rw [hpow1, hpow2]
    field_simp
    ring
  have hg'_int : IntegrableOn g' (Ioi (1 : ℝ)) :=
    (integrableOn_paretoD (by linarith) hq ht.le).add (hint_I1.const_mul (t / (τ - 2)))
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun w : ℝ ↦ -(w ^ (-(τ - 2)) / ((τ - 2) * (q - 1)))) atTop (𝓝 0) := by
      have hp : Tendsto (fun w : ℝ ↦ w ^ (-(τ - 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < τ - 2)
      simpa using (hp.div_const ((τ - 2) * (q - 1))).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
      have hw1 : 1 < w := mem_Ioi.mp hw
      have hw0 : 0 < w := by linarith
      have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
      have hτ2 : 0 < τ - 2 := by linarith
      have hq1 : 0 < q - 1 := by linarith
      have hpow : w ^ (-τ + 2) = w ^ (-(τ - 2)) := by
        congr 1
        ring
      dsimp [g]
      rw [neg_le_neg_iff, hpow]
      gcongr
      linarith
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
      have hw0 : 0 < w := by linarith
      have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
      have hτ2 : 0 < τ - 2 := by linarith
      have hden : 0 < Real.exp (t * w) + q - 1 := by linarith
      dsimp [g]
      exact neg_nonpos.mpr (by positivity [Real.rpow_pos_of_pos hw0 (-τ + 2)])
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
    (fun w hw ↦ hg_deriv w hw) hg'_int hg_tendsto
  dsimp [g'] at hibp
  rw [integral_add (integrableOn_paretoD (by linarith) hq ht.le)
    (hint_I1.const_mul (t / (τ - 2))), integral_const_mul] at hibp
  have hg1 : g 1 = -(1 / ((τ - 2) * (Real.exp t + q - 1))) := by simp [g]
  rw [hg1, zero_sub, neg_neg] at hibp
  have hI1_eq : -I1 = ((τ - 2) / t) * paretoD τ q t - 1 / (t * (Real.exp t + q - 1)) := by
    have hτ2 : τ - 2 ≠ 0 := by linarith
    have ht0 : t ≠ 0 := ht.ne'
    have hden : Real.exp t + q - 1 ≠ 0 := by
      have := Real.exp_pos t
      linarith
    rw [paretoD_def]
    dsimp only [I1] at hibp ⊢
    have hmul : (τ - 2) * (paretoD τ q t + (t / (τ - 2)) * I1) =
        (τ - 2) * (1 / ((τ - 2) * (Real.exp t + q - 1))) := congr_arg ((τ - 2) * ·) hibp
    rw [paretoD_def] at hmul
    dsimp only [I1] at hmul
    field_simp at hmul ⊢
    linarith
  rwa [hI1_eq] at hderiv_D

/-! ### Representations of $\mathcal{F}_0, \mathcal{K}, \mathcal{K}', \mathcal{K}''$
(`\ref{e16}`–`\ref{e18}`, `\ref{e35}`) -/

/-- Master-integral formula for $\mathcal{F}_0(t)$ in the Pareto case (`\ref{e35}`):
$$\mathcal{F}_0(t) = 1 - q(\tau - 2) D(t), \qquad t \ge 0.$$ -/
theorem paretoF0_eq {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 ≤ t) :
    annealedF0 (paretoWeightMeasure τ) q t = 1 - q * (τ - 2) * paretoD τ q t := by
  have hint_id : Integrable (fun w : ℝ ↦ w) (paretoWeightMeasure τ) := by
    simpa using integrable_rpow_paretoWeightMeasure (by linarith) (p := 1) (by linarith)
  have hW : ∫ w, w ∂(paretoWeightMeasure τ) = (τ - 1) / (τ - 2) :=
    integral_id_paretoWeightMeasure hτ
  have hW_pos : 0 < (τ - 1) / (τ - 2) := by
    have : 0 < τ - 1 := by linarith
    have : 0 < τ - 2 := by linarith
    positivity
  have hsub_eq : ∀ w : ℝ,
      (w / ∫ u, u ∂(paretoWeightMeasure τ)) *
        ((Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1)) =
      (w / ∫ u, u ∂(paretoWeightMeasure τ)) -
        q * ((w / ∫ u, u ∂(paretoWeightMeasure τ)) / (Real.exp (t * w) + q - 1)) := by
    intro w
    have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
    have hden : Real.exp (t * w) + q - 1 ≠ 0 := by linarith
    have hfrac : (Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1) =
        1 - q / (Real.exp (t * w) + q - 1) := by
      field_simp
      ring
    rw [hfrac]
    ring
  have hint_term2 : Integrable
      (fun w ↦ (w / ∫ u, u ∂(paretoWeightMeasure τ)) / (Real.exp (t * w) + q - 1))
      (paretoWeightMeasure τ) := by
    refine ((hint_id.div_const (∫ u, u ∂(paretoWeightMeasure τ))).norm).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    have hae : ∀ᵐ w ∂(paretoWeightMeasure τ), (1 : ℝ) ≤ w := by
      rw [paretoWeightMeasure_def, ProbabilityTheory.paretoMeasure]
      unfold ProbabilityTheory.paretoPDF
      rw [ae_withDensity_iff
        (ProbabilityTheory.measurable_paretoPDFReal 1 (τ - 1)).ennreal_ofReal]
      filter_upwards with w hw
      by_contra hlt
      push Not at hlt
      simp [ProbabilityTheory.paretoPDFReal, not_le.mpr hlt] at hw
    filter_upwards [hae] with w hw
    have hexp1 : 1 ≤ Real.exp (t * w) := Real.one_le_exp (mul_nonneg ht (by linarith))
    have hden : 1 ≤ Real.exp (t * w) + q - 1 := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : 0 < Real.exp (t * w) + q - 1)]
    exact div_le_self (abs_nonneg _) hden
  rw [annealedF0_def]
  simp_rw [hsub_eq]
  rw [integral_sub (hint_id.div_const _) (hint_term2.const_mul q), integral_div,
    div_self (hW ▸ hW_pos.ne'), integral_const_mul,
    pareto_weight_integral_eq (by linarith) hint_term2]
  have hcongr : EqOn (fun w ↦ ((τ - 1) * w ^ (-τ)) *
      ((w / ∫ u, u ∂(paretoWeightMeasure τ)) / (Real.exp (t * w) + q - 1)))
      (fun w ↦ (τ - 2) * (w ^ (-τ + 1) / (Real.exp (t * w) + q - 1))) (Ioi (1 : ℝ)) := by
    intro w hw
    dsimp only
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    rw [hW]
    have hpow : w ^ (-τ) * w = w ^ (-τ + 1) := by
      calc
        w ^ (-τ) * w = w ^ (-τ) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = w ^ (-τ + 1) := by rw [← Real.rpow_add hw0]
    have hτ1 : τ - 1 ≠ 0 := by linarith
    have hτ2 : τ - 2 ≠ 0 := by linarith
    calc
      ((τ - 1) * w ^ (-τ)) * ((w / ((τ - 1) / (τ - 2))) / (Real.exp (t * w) + q - 1))
        = (τ - 2) * ((w ^ (-τ) * w) / (Real.exp (t * w) + q - 1)) := by
          field_simp
      _ = (τ - 2) * (w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, paretoD_def]
  ring

private lemma integrableOn_log_pareto {τ q t : ℝ} (hτ : 3 < τ) (hq : 2 < q) (ht : 0 ≤ t) :
    IntegrableOn (fun w ↦ ((τ - 1) * w ^ (-τ)) * Real.log (Real.exp (t * w) + q - 1))
      (Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun w : ℝ ↦ ((τ - 1) * (t + Real.log q)) * w ^ (-(τ - 1)))
      (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with w hw
  have hw1 : 1 < w := mem_Ioi.mp hw
  have hw0 : 0 < w := by linarith
  have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
  have hexp1 : 1 ≤ Real.exp (t * w) := Real.one_le_exp (mul_nonneg ht hw0.le)
  have hτ1 : 0 < τ - 1 := by linarith
  have hden1 : 1 ≤ Real.exp (t * w) + q - 1 := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hτ1.le (Real.rpow_nonneg hw0.le _))
    (Real.log_nonneg hden1))]
  have hlog_le : Real.log (Real.exp (t * w) + q - 1) ≤ (t + Real.log q) * w := by
    have h1 : Real.exp (t * w) + q - 1 ≤ Real.exp (t * w) * q := by nlinarith
    calc
      Real.log (Real.exp (t * w) + q - 1) ≤ Real.log (Real.exp (t * w) * q) :=
        Real.log_le_log (by linarith) h1
      _ = t * w + Real.log q := by
        rw [Real.log_mul hexp.ne' (by linarith), Real.log_exp]
      _ ≤ (t + Real.log q) * w := by
        have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
        nlinarith
  calc
    ((τ - 1) * w ^ (-τ)) * Real.log (Real.exp (t * w) + q - 1)
      ≤ ((τ - 1) * w ^ (-τ)) * ((t + Real.log q) * w) := by gcongr
    _ = ((τ - 1) * (t + Real.log q)) * w ^ (-(τ - 1)) := by
      have hpow : w ^ (-τ) * w = w ^ (-(τ - 1)) := by
        calc
          w ^ (-τ) * w = w ^ (-τ) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = w ^ (-(τ - 1)) := by
            rw [← Real.rpow_add hw0]
            congr 1
            ring
      calc
        ((τ - 1) * w ^ (-τ)) * ((t + Real.log q) * w)
          = ((τ - 1) * (t + Real.log q)) * (w ^ (-τ) * w) := by ring
        _ = ((τ - 1) * (t + Real.log q)) * w ^ (-(τ - 1)) := by rw [hpow]

/-- Master-integral representation of $\mathcal{K}(t)$ (`\ref{e16}`) for $\tau \ge 4$, $q > 2$,
$t \ge 0$:
$$\mathcal{K}(t) = \frac{\tau-2}{\tau-1}\ln\left(\frac{e^t+q-1}{q}\right) +
\left(\frac{1}{\tau-1} - \frac{q+1}{2q}\right) t +
\frac{(\tau-2)(\tau-3)}{2(\tau-1)} t (q - 1) D(t).$$ -/
theorem paretoK_eq {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 ≤ t) :
    annealedK (paretoWeightMeasure τ) q t =
      ((τ - 2) / (τ - 1)) * Real.log ((Real.exp t + q - 1) / q) +
        (1 / (τ - 1) - (q + 1) / (2 * q)) * t +
        ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * t * (q - 1) * paretoD τ q t := by
  have hlog_ibp : ∫ w in Ioi (1 : ℝ), ((τ - 1) * w ^ (-τ)) * Real.log (Real.exp (t * w) + q - 1) =
      Real.log (Real.exp t + q - 1) + t / (τ - 2) - (q - 1) * t * paretoD τ q t := by
    let g : ℝ → ℝ := fun w ↦ -(w ^ (-τ + 1) * Real.log (Real.exp (t * w) + q - 1))
    let g' : ℝ → ℝ := fun w ↦ ((τ - 1) * w ^ (-τ)) * Real.log (Real.exp (t * w) + q - 1) -
      t * (w ^ (-τ + 1) - (q - 1) * (w ^ (-τ + 1) / (Real.exp (t * w) + q - 1)))
    have hg_deriv : ∀ w ∈ Ici (1 : ℝ), HasDerivAt g (g' w) w := by
      intro w hw
      have hw0 : 0 < w := by linarith [mem_Ici.mp hw]
      have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
      have hden : Real.exp (t * w) + q - 1 ≠ 0 := by linarith
      have hp : HasDerivAt (fun x ↦ x ^ (-τ + 1)) ((-τ + 1) * w ^ (-τ + 1 - 1)) w :=
        Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
      have hl : HasDerivAt (fun x ↦ Real.log (Real.exp (t * x) + q - 1))
          ((Real.exp (t * w) * t) / (Real.exp (t * w) + q - 1)) w := by
        have h_in := ((hasDerivAt_id w).const_mul t).exp.add_const (q - 1)
        have h_in' : HasDerivAt (fun x ↦ Real.exp (t * x) + q - 1) (Real.exp (t * w) * t) w := by
          simpa [add_sub_assoc] using h_in
        simpa using h_in'.log hden
      have hmul := (hp.mul hl).neg
      convert hmul using 1
      have hpow1 : -τ + 1 - 1 = -τ := by ring
      have hpow2 : w ^ (-τ + 1) = w ^ (-τ) * w := by
        calc
          w ^ (-τ + 1) = w ^ (-τ) * w ^ (1 : ℝ) := Real.rpow_add hw0 (-τ) 1
          _ = w ^ (-τ) * w := by rw [Real.rpow_one]
      dsimp [g']
      rw [hpow1, hpow2]
      field_simp
      ring
    have hint1 := integrableOn_log_pareto (by linarith : 3 < τ) hq ht
    have hint2 : IntegrableOn
        (fun w ↦ t * (w ^ (-τ + 1) - (q - 1) * (w ^ (-τ + 1) / (Real.exp (t * w) + q - 1))))
        (Ioi (1 : ℝ)) := by
      have hp : IntegrableOn (fun w : ℝ ↦ w ^ (-τ + 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one
      exact (hp.sub ((integrableOn_paretoD (by linarith) hq ht).const_mul (q - 1))).const_mul t
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      have h0 : Tendsto (fun w : ℝ ↦ -((t + Real.log q) * w ^ (-(τ - 2)))) atTop (𝓝 0) := by
        have hp : Tendsto (fun w : ℝ ↦ w ^ (-(τ - 2))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < τ - 2)
        simpa using (hp.const_mul (t + Real.log q)).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
        have hw1 : 1 < w := mem_Ioi.mp hw
        have hw0 : 0 < w := by linarith
        have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
        have h1 : Real.exp (t * w) + q - 1 ≤ Real.exp (t * w) * q := by
          have hexp1 : 1 ≤ Real.exp (t * w) := Real.one_le_exp (mul_nonneg ht hw0.le)
          nlinarith
        have hlog_le : Real.log (Real.exp (t * w) + q - 1) ≤ (t + Real.log q) * w := by
          calc
            Real.log (Real.exp (t * w) + q - 1) ≤ Real.log (Real.exp (t * w) * q) :=
              Real.log_le_log (by linarith) h1
            _ = t * w + Real.log q := by
              rw [Real.log_mul hexp.ne' (by linarith), Real.log_exp]
            _ ≤ (t + Real.log q) * w := by
              have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
              nlinarith
        dsimp [g]
        rw [neg_le_neg_iff]
        have hpow : w ^ (-τ + 1) * w = w ^ (-(τ - 2)) := by
          calc
            w ^ (-τ + 1) * w = w ^ (-τ + 1) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = w ^ (-(τ - 2)) := by
              rw [← Real.rpow_add hw0]
              congr 1
              ring
        calc
          w ^ (-τ + 1) * Real.log (Real.exp (t * w) + q - 1)
            ≤ w ^ (-τ + 1) * ((t + Real.log q) * w) := by gcongr
          _ = (t + Real.log q) * (w ^ (-τ + 1) * w) := by ring
          _ = (t + Real.log q) * w ^ (-(τ - 2)) := by rw [hpow]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
        have hw0 : 0 < w := by linarith
        have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
        have hlog_nonneg : 0 ≤ Real.log (Real.exp (t * w) + q - 1) :=
          Real.log_nonneg (by linarith [Real.one_le_exp (mul_nonneg ht hw0.le)])
        dsimp [g]
        exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hw0.le _) hlog_nonneg)
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
      (fun w hw ↦ hg_deriv w hw) (hint1.sub hint2) hg_tendsto
    dsimp [g'] at hibp
    rw [integral_sub hint1 hint2] at hibp
    have hg1 : g 1 = -Real.log (Real.exp t + q - 1) := by simp [g]
    rw [hg1, zero_sub, neg_neg] at hibp
    have hp_int : ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) = 1 / (τ - 2) := by
      have hpow : (-τ + 1 : ℝ) = -(τ - 1) := by ring
      simp_rw [hpow]
      rw [integral_Ioi_rpow_of_lt (a := -(τ - 1)) (by linarith) zero_lt_one, one_rpow]
      have hden : -(τ - 1) + 1 ≠ 0 := by linarith
      have hτ2 : τ - 2 ≠ 0 := by linarith
      field_simp
      ring
    have hint2_val : ∫ w in Ioi (1 : ℝ),
        t * (w ^ (-τ + 1) - (q - 1) * (w ^ (-τ + 1) / (Real.exp (t * w) + q - 1))) =
        t / (τ - 2) - (q - 1) * t * paretoD τ q t := by
      have hp : IntegrableOn (fun w : ℝ ↦ w ^ (-τ + 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one
      rw [integral_const_mul,
        integral_sub hp ((integrableOn_paretoD (by linarith) hq ht).const_mul (q - 1)),
        integral_const_mul, hp_int, paretoD_def]
      ring
    linarith
  have hlog_div_eq : ∫ w, Real.log ((Real.exp (t * w) + q - 1) / q) ∂(paretoWeightMeasure τ) =
      Real.log ((Real.exp t + q - 1) / q) + t / (τ - 2) - (q - 1) * t * paretoD τ q t := by
    have hmeas : Measurable (ProbabilityTheory.paretoPDF 1 (τ - 1)) :=
      (ProbabilityTheory.measurable_paretoPDFReal 1 (τ - 1)).ennreal_ofReal
    have hint_q : IntegrableOn (fun x ↦ ((τ - 1) * Real.log q) * x ^ (-τ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -τ) (by linarith) zero_lt_one).const_mul _
    have hint_log_div : Integrable (fun w ↦ Real.log ((Real.exp (t * w) + q - 1) / q))
        (paretoWeightMeasure τ) := by
      rw [paretoWeightMeasure_def, ProbabilityTheory.paretoMeasure,
        integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      rw [← integrableOn_univ, ← union_compl_self (Ici (1 : ℝ)), compl_Ici, integrableOn_union]
      refine ⟨?_, ?_⟩
      · have hcongr : EqOn
            (fun x ↦ ((τ - 1) * x ^ (-τ)) * Real.log (Real.exp (t * x) + q - 1) -
              ((τ - 1) * Real.log q) * x ^ (-τ))
            (fun x ↦ Real.log ((Real.exp (t * x) + q - 1) / q) *
              (ProbabilityTheory.paretoPDF 1 (τ - 1) x).toReal) (Ici (1 : ℝ)) := by
          intro x hx
          dsimp only
          have h1x : (1 : ℝ) ≤ x := mem_Ici.mp hx
          have hx0 : 0 < x := by linarith
          have hexp : 0 < Real.exp (t * x) := Real.exp_pos (t * x)
          have hnonneg : 0 ≤ (τ - 1) * (1 : ℝ) ^ (τ - 1) * x ^ (-((τ - 1) + 1)) := by
            positivity [sub_pos.mpr (by linarith : 1 < τ)]
          rw [ProbabilityTheory.paretoPDF_of_le h1x, ENNReal.toReal_ofReal hnonneg,
            Real.log_div (by linarith) (by linarith)]
          have hpow : -((τ - 1) + 1) = -τ := by ring
          rw [one_rpow, mul_one, hpow]
          ring
        have hint_ici : IntegrableOn
            (fun x ↦ ((τ - 1) * x ^ (-τ)) * Real.log (Real.exp (t * x) + q - 1) -
              ((τ - 1) * Real.log q) * x ^ (-τ)) (Ici (1 : ℝ)) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact (integrableOn_log_pareto (by linarith : 3 < τ) hq ht).sub hint_q
        exact IntegrableOn.congr_fun hint_ici hcongr measurableSet_Ici
      · refine IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ ?_) measurableSet_Iio
        simp [ProbabilityTheory.paretoPDF_of_lt (mem_Iio.mp hx)]
    rw [pareto_weight_integral_eq (by linarith) hint_log_div]
    have hcongr : EqOn (fun w ↦ ((τ - 1) * w ^ (-τ)) *
        Real.log ((Real.exp (t * w) + q - 1) / q))
        (fun w ↦ ((τ - 1) * w ^ (-τ)) * Real.log (Real.exp (t * w) + q - 1) -
          ((τ - 1) * Real.log q) * w ^ (-τ)) (Ioi (1 : ℝ)) := by
      intro w hw
      dsimp only
      have hexp : 0 < Real.exp (t * w) := Real.exp_pos (t * w)
      rw [Real.log_div (by linarith) (by linarith)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_log_pareto (by linarith : 3 < τ) hq ht) hint_q,
      integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -τ) (by linarith) zero_lt_one, one_rpow, hlog_ibp,
      Real.log_div (by linarith [Real.exp_pos t]) (by linarith)]
    have hden : -τ + 1 ≠ 0 := by linarith
    have hτ1 : τ - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [annealedK_def, hlog_div_eq, integral_id_paretoWeightMeasure (by linarith),
    paretoF0_eq (by linarith) hq ht]
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  field_simp
  ring

/-- Derivative of $\mathcal{K}(t)$ in the Pareto case (`\ref{e17}`):
$$\mathcal{K}'(t) = \frac{1}{2}(q - 1)\left(\frac{1}{q} - \frac{\tau - 2}{e^t + q - 1} +
(\tau - 2)(\tau - 3) D(t)\right), \qquad t > 0.$$ -/
theorem hasDerivAt_paretoK {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (annealedK (paretoWeightMeasure τ) q)
      ((1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp t + q - 1) +
        (τ - 2) * (τ - 3) * paretoD τ q t)) t := by
  let R : ℝ → ℝ := fun s ↦ ((τ - 2) / (τ - 1)) * Real.log ((Real.exp s + q - 1) / q) +
    (1 / (τ - 1) - (q + 1) / (2 * q)) * s +
    ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * s * (q - 1) * paretoD τ q s
  have heq : annealedK (paretoWeightMeasure τ) q =ᶠ[𝓝 t] R := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact paretoK_eq hτ hq (le_of_lt hs)
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s ↦ ((τ - 2) / (τ - 1)) * Real.log ((Real.exp s + q - 1) / q))
      (((τ - 2) / (τ - 1)) * (Real.exp t / (Real.exp t + q - 1))) t := by
    have h_in : HasDerivAt (fun s ↦ (Real.exp s + (q - 1)) / q) (Real.exp t / q) t :=
      ((Real.hasDerivAt_exp t).add_const (q - 1)).div_const q
    have h_in' : HasDerivAt (fun s ↦ (Real.exp s + q - 1) / q) (Real.exp t / q) t := by
      convert h_in using 1
      ext s
      ring
    have hlog : HasDerivAt (fun s ↦ Real.log ((Real.exp s + q - 1) / q))
        ((Real.exp t / q) / ((Real.exp t + q - 1) / q)) t :=
      h_in'.log (div_ne_zero hden hq0)
    convert hlog.const_mul ((τ - 2) / (τ - 1)) using 1
    field_simp
  have h2 : HasDerivAt (fun s ↦ (1 / (τ - 1) - (q + 1) / (2 * q)) * s)
      (1 / (τ - 1) - (q + 1) / (2 * q)) t := by
    simpa using (hasDerivAt_id t).const_mul (1 / (τ - 1) - (q + 1) / (2 * q))
  have h3 : HasDerivAt (fun s ↦ ((τ - 2) * (τ - 3) / (2 * (τ - 1))) * s * (q - 1) * paretoD τ q s)
      (((τ - 2) * (τ - 3) / (2 * (τ - 1))) * (q - 1) *
        (paretoD τ q t + t * (((τ - 2) / t) * paretoD τ q t -
          1 / (t * (Real.exp t + q - 1))))) t := by
    have hd := ((hasDerivAt_id t).const_mul (((τ - 2) * (τ - 3) / (2 * (τ - 1))) * (q - 1))).mul
      (hasDerivAt_paretoD (by linarith : 3 < τ) hq ht)
    convert hd using 1
    · ext s
      dsimp
      ring
    · dsimp
      ring
  have htot := ((h1.add h2).add h3).congr_of_eventuallyEq heq
  convert htot using 1
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- Second derivative of $\mathcal{K}(t)$ in the Pareto case (`\ref{e18}`):
$$\mathcal{K}''(t) = \frac{(q - 1)(\tau - 2)}{2 t} \left(\frac{t e^t}{(e^t + q - 1)^2} -
\frac{\tau - 3}{e^t + q - 1} + (\tau - 2)(\tau - 3) D(t)\right), \qquad t > 0.$$ -/
theorem hasDerivAt_deriv_paretoK {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    HasDerivAt (deriv (annealedK (paretoWeightMeasure τ) q))
      (((q - 1) * (τ - 2) / (2 * t)) *
        (t * Real.exp t / (Real.exp t + q - 1) ^ 2 - (τ - 3) / (Real.exp t + q - 1) +
          (τ - 2) * (τ - 3) * paretoD τ q t)) t := by
  have heq : deriv (annealedK (paretoWeightMeasure τ) q) =ᶠ[𝓝 t]
      fun s ↦ (1 / 2) * (q - 1) * (1 / q - (τ - 2) / (Real.exp s + q - 1) +
        (τ - 2) * (τ - 3) * paretoD τ q s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_paretoK hτ hq hs).deriv
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hden : Real.exp t + q - 1 ≠ 0 := by linarith
  have hinv : HasDerivAt (fun s ↦ (τ - 2) / (Real.exp s + q - 1))
      (-((τ - 2) * Real.exp t / (Real.exp t + q - 1) ^ 2)) t := by
    have h_in : HasDerivAt (fun s ↦ Real.exp s + q - 1) (Real.exp t) t := by
      convert (Real.hasDerivAt_exp t).add_const (q - 1) using 1
      ext s
      ring
    have hd := (h_in.inv hden).const_mul (τ - 2)
    convert hd using 1
    · ext s
      simp [div_eq_mul_inv]
    · ring
  have hd_inner : HasDerivAt
      (fun s ↦ 1 / q - (τ - 2) / (Real.exp s + q - 1) + (τ - 2) * (τ - 3) * paretoD τ q s)
      (0 - -((τ - 2) * Real.exp t / (Real.exp t + q - 1) ^ 2) +
        (τ - 2) * (τ - 3) * (((τ - 2) / t) * paretoD τ q t -
          1 / (t * (Real.exp t + q - 1)))) t :=
    ((hasDerivAt_const t (1 / q)).sub hinv).add
      ((hasDerivAt_paretoD (by linarith) hq ht).const_mul ((τ - 2) * (τ - 3)))
  have htot := (hd_inner.const_mul ((1 / 2) * (q - 1))).congr_of_eventuallyEq heq
  convert htot using 1
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

end Papers.arxiv_2508_21409
