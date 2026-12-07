module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Chi Radius Expectation and Robbins Stirling Bounds for Speckle Segments

This module formalizes the chi-radius expectation identity and Robbins' non-asymptotic Stirling
bounds used in Section 4 (Eq. (18)–Eq. (22) and lines 410–418)
of *Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.speckleSegmentMSE`,
  `speckleSegmentMSE_one`, `speckleSegmentMSE_two`, `speckleSegmentMSE_nonneg`,
  `speckleSegmentMSE_le_two_mul`: closed-form normalized per-segment MSE
  `2 m - 2 √(2 m) Γ((m + 1) / 2) / Γ(m / 2)` for a constant segment of length `m` under i.i.d.
  `N(0, 1)` speckle noise.
* `Papers.arxiv_2501_11860.integral_norm_pi_stdGaussian`,
  `speckleSegmentMSE_eq`: exact chi expectation
  `E[‖W^m‖_2] = √2 Γ((m + 1) / 2) / Γ(m / 2)` and segment MSE identity for i.i.d. `N(0, 1)`.
* `Papers.arxiv_2501_11860.robbins_gamma_bounds`,
  `gamma_ratio_le_robbins`, `speckleSegmentMSE_ge_robbins`: Robbins' two-sided Stirling bounds on
  `Γ(x + 1)` for all `x > 0` and resulting lower bound on `speckleSegmentMSE m` for `m ≥ 3`.
* `Papers.arxiv_2501_11860.robbins_asymptotic_quarter`: explicit `O(1 / T)` rate
  and limit `1 / 4` for the Robbins ratio function as `T → ∞`.

## Source correspondence

* Section 4 (Eq. (18)–Eq. (22), lines 621–658):
  `integral_norm_pi_stdGaussian`, `speckleSegmentMSE_eq`, `speckleSegmentMSE_one`,
  `speckleSegmentMSE_two`, `robbins_gamma_bounds`, `gamma_ratio_le_robbins`,
  `speckleSegmentMSE_ge_robbins`.
* Section 4 (lines 410–418): `robbins_asymptotic_quarter`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2501_11860

/-! ### Chi radius expectation and per-segment speckle MSE -/

/-- Closed-form normalized per-segment speckle MSE for a constant segment of length `m`:
`2 m - 2 √(2 m) Γ((m + 1) / 2) / Γ(m / 2)`. -/
@[expose] noncomputable def speckleSegmentMSE (m : ℕ) : ℝ :=
  2 * (m : ℝ) - 2 * √(2 * (m : ℝ)) * (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2))

/-- Definitional unfolding of `speckleSegmentMSE`. -/
theorem speckleSegmentMSE_def (m : ℕ) :
    speckleSegmentMSE m =
      2 * (m : ℝ) -
        2 * √(2 * (m : ℝ)) * (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) :=
  rfl

@[simp, grind =]
theorem speckleSegmentMSE_zero : speckleSegmentMSE 0 = 0 := by
  simp [speckleSegmentMSE_def]

/-- Exact segment MSE for length `m = 1`: `2 (1 - √(2 / π))`. -/
@[simp, grind =]
theorem speckleSegmentMSE_one : speckleSegmentMSE 1 = 2 * (1 - √(2 / π)) := by
  rw [speckleSegmentMSE_def]
  have h2 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [Nat.cast_one, mul_one, h2, Real.Gamma_one, Real.Gamma_one_half_eq]
  have hsqrt : √2 * (1 / √π) = √(2 / π) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), one_div, div_eq_mul_inv]
  linarith

/-- Exact segment MSE for length `m = 2`: `2 (2 - √π)`. -/
@[simp, grind =]
theorem speckleSegmentMSE_two : speckleSegmentMSE 2 = 2 * (2 - √π) := by
  rw [speckleSegmentMSE_def]
  push_cast
  have hg32 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * √π := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hg1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  have h4 : √(2 * (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * (2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hg32, hg1, h4]
  ring

/-- Upper bound `speckleSegmentMSE m ≤ 2 m` for all `m : ℕ`. -/
theorem speckleSegmentMSE_le_two_mul (m : ℕ) : speckleSegmentMSE m ≤ 2 * (m : ℝ) := by
  rw [speckleSegmentMSE_def]
  have h1 : 0 ≤ Real.Gamma (((m : ℝ) + 1) / 2) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  have h2 : 0 ≤ Real.Gamma ((m : ℝ) / 2) :=
    Real.Gamma_nonneg_of_nonneg (by positivity)
  have hprod : 0 ≤ 2 * √(2 * (m : ℝ)) *
      (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) := by
    positivity
  linarith

private theorem hasLaw_sqrt_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {W : Fin m → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ j, HasLaw (W j) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ √(∑ j : Fin m, W j ω ^ 2)) (TauCeti.Probability.chiMeasure (m : ℝ) 1) P := by
  have hsq : HasLaw (fun ω ↦ ∑ j : Fin m, W j ω ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (m : ℝ)) P := by
    simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
  refine ⟨(by fun_prop : Measurable Real.sqrt).aemeasurable.comp_aemeasurable hsq.aemeasurable, ?_⟩
  rw [TauCeti.Probability.chiMeasure_of_scale_pos zero_lt_one, ← hsq.map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsq.aemeasurable]
  simp [Function.comp_def]

/-- Expectation of the Euclidean norm `√(∑_{j=1}^m W_j^2)` of `m` i.i.d. `N(0, 1)` random
variables equals `√2 Γ((m + 1) / 2) / Γ(m / 2)`. -/
theorem integral_norm_pi_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (_hm : 1 ≤ m) {W : Fin m → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ j, HasLaw (W j) (gaussianReal 0 1) P) :
    ∫ ω, √(∑ j : Fin m, W j ω ^ 2) ∂P =
      √2 * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) := by
  have hchi := hasLaw_sqrt_sum_sq hindep hlaw
  have hid := TauCeti.Probability.integral_id_chiMeasure (Nat.cast_nonneg m) zero_lt_one
  rw [hchi.integral_eq]
  change (∫ x : ℝ, x ∂TauCeti.Probability.chiMeasure (m : ℝ) 1) = _
  rw [hid]
  ring

/-- Normalized segment MSE identity under i.i.d. `N(0, 1)` speckle noise:
`E[m (1 - √((1/m) ∑_{j=1}^m W_j^2))^2] = 2 m - 2 √(2 m) Γ((m + 1) / 2) / Γ(m / 2)`. -/
theorem speckleSegmentMSE_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {W : Fin m → Ω → ℝ} (hindep : iIndepFun W P)
    (hlaw : ∀ j, HasLaw (W j) (gaussianReal 0 1) P) :
    ∫ ω, (m : ℝ) * (1 - √((∑ j : Fin m, W j ω ^ 2) / (m : ℝ))) ^ 2 ∂P =
      speckleSegmentMSE m := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hchi := hasLaw_sqrt_sum_sq hindep hlaw
  have hint1 : Integrable (fun _ : Ω ↦ (m : ℝ)) P := integrable_const (m : ℝ)
  have hint2 : Integrable (fun ω ↦ ∑ j : Fin m, W j ω ^ 2) P := by
    have hpow2 : Integrable (fun ω ↦ (√(∑ j : Fin m, W j ω ^ 2)) ^ 2) P :=
      hchi.integrable_comp (TauCeti.Probability.integrable_pow_chiMeasure (m : ℝ) 1 2)
    refine hpow2.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (W j ω))
  have hint3 : Integrable (fun ω ↦ 2 * √(m : ℝ) * √(∑ j : Fin m, W j ω ^ 2)) P := by
    have hpow1 : Integrable (fun ω ↦ √(∑ j : Fin m, W j ω ^ 2)) P := by
      simpa [Function.comp_def] using
        hchi.integrable_comp (TauCeti.Probability.integrable_pow_chiMeasure (m : ℝ) 1 1)
    exact hpow1.const_mul (2 * √(m : ℝ))
  have hexp : ∀ ω : Ω, (m : ℝ) * (1 - √((∑ j : Fin m, W j ω ^ 2) / (m : ℝ))) ^ 2 =
      ((m : ℝ) + ∑ j : Fin m, W j ω ^ 2) -
        2 * √(m : ℝ) * √(∑ j : Fin m, W j ω ^ 2) := by
    intro ω
    set S : ℝ := ∑ j : Fin m, W j ω ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg (W j ω)
    rw [Real.sqrt_div hS]
    have hsq_S : (√S / √(m : ℝ)) ^ 2 = S / (m : ℝ) := by
      rw [div_pow, Real.sq_sqrt hS, Real.sq_sqrt hm_pos.le]
    have hm_sqrt : (m : ℝ) * (√S / √(m : ℝ)) = √(m : ℝ) * √S := by
      have hne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      calc (m : ℝ) * (√S / √(m : ℝ))
          = (√(m : ℝ) * √(m : ℝ)) * (√S / √(m : ℝ)) := by rw [Real.mul_self_sqrt hm_pos.le]
        _ = √(m : ℝ) * √S := by field_simp [hne]
    calc (m : ℝ) * (1 - √S / √(m : ℝ)) ^ 2
        = (m : ℝ) + (m : ℝ) * (√S / √(m : ℝ)) ^ 2 - 2 * ((m : ℝ) * (√S / √(m : ℝ))) := by ring
      _ = (m : ℝ) + (m : ℝ) * (S / (m : ℝ)) - 2 * (√(m : ℝ) * √S) := by rw [hsq_S, hm_sqrt]
      _ = ((m : ℝ) + S) - 2 * √(m : ℝ) * √S := by
          rw [mul_div_cancel₀ S hm_pos.ne']
          ring
  simp_rw [hexp]
  rw [integral_sub (f := fun ω ↦ (m : ℝ) + ∑ j : Fin m, W j ω ^ 2)
      (hint1.add hint2) hint3,
    integral_add (f := fun _ : Ω ↦ (m : ℝ)) (g := fun ω ↦ ∑ j : Fin m, W j ω ^ 2)
      hint1 hint2,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_norm_pi_stdGaussian hm hindep hlaw]
  have hE2 : ∫ ω, ∑ j : Fin m, W j ω ^ 2 ∂P = (m : ℝ) := by
    have hpow2 : ∫ ω, (√(∑ j : Fin m, W j ω ^ 2)) ^ 2 ∂P = (m : ℝ) := by
      rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hchi.aemeasurable (by fun_prop), hchi.map_eq,
        TauCeti.Probability.integral_sq_chiMeasure (Nat.cast_nonneg m) zero_lt_one]
      ring
    rw [← hpow2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (W j ω))).symm
  rw [hE2]
  have hsqrt_prod : √(m : ℝ) * √2 = √(2 * (m : ℝ)) := by
    rw [← Real.sqrt_mul hm_pos.le, mul_comm]
  rw [speckleSegmentMSE_def]
  calc (m : ℝ) + (m : ℝ) -
        2 * √(m : ℝ) * (√2 * Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2))
      = 2 * (m : ℝ) - 2 * (√(m : ℝ) * √2) *
          (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) := by ring
    _ = 2 * (m : ℝ) - 2 * √(2 * (m : ℝ)) *
          (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) := by rw [hsqrt_prod]

/-- Nonnegativity `0 ≤ speckleSegmentMSE m` for all `m : ℕ`. -/
theorem speckleSegmentMSE_nonneg (m : ℕ) : 0 ≤ speckleSegmentMSE m := by
  cases m with
  | zero => simp
  | succ k =>
    let Ω := Fin (k + 1) → ℝ
    let P : Measure Ω := Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1
    let W : Fin (k + 1) → Ω → ℝ := fun j ω ↦ ω j
    have hindep : iIndepFun W P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw : ∀ j, HasLaw (W j) (gaussianReal 0 1) P :=
      fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    rw [← speckleSegmentMSE_eq (Nat.succ_pos k) hindep hlaw]
    exact integral_nonneg fun ω ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-! ### Robbins' two-sided Stirling bounds on Gamma -/

private theorem log_one_add_div_one_sub_ub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + (2 * t ^ 3) / (3 * (1 - t ^ 2)) := by
  let φ : ℝ → ℝ := fun u ↦
    2 * u + (2 * u ^ 3) / (3 * (1 - u ^ 2)) - (Real.log (1 + u) - Real.log (1 - u))
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt φ ((4 * u ^ 4) / (3 * (1 - u ^ 2) ^ 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have hden1 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hden3 : 3 * (1 - u ^ 2) ≠ 0 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * u ^ 2) u := by
      have hp := (hasDerivAt_pow 3 u).const_mul 2
      refine hp.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun x : ℝ ↦ 3 * (1 - x ^ 2)) (-6 * u) u := by
      have hp := ((hasDerivAt_const u 1).sub (hasDerivAt_pow 2 u)).const_mul 3
      refine hp.congr_deriv ?_
      ring
    have hrat := h2.div h3 hden3
    have hl1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      have h := ((hasDerivAt_const u 1).add (hasDerivAt_id u)).log
        (add_pos_of_pos_of_nonneg one_pos hu0).ne'
      refine h.congr_deriv ?_
      simp
    have hl2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have h := ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log (sub_pos.mpr hu1).ne'
      refine h.congr_deriv ?_
      simp [neg_div]
    have htot := (h1.add hrat).sub (hl1.sub hl2)
    refine htot.congr_deriv ?_
    have hpu : 1 + u ≠ 0 := by linarith
    have hmu : 1 - u ≠ 0 := by linarith
    have hfac : 3 * (1 - u ^ 2) = 3 * (1 + u) * (1 - u) := by ring
    rw [hfac]
    field_simp
    ring
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hderiv u hu').deriv]
      positivity
  have h0_le : φ 0 ≤ φ t := hmono (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0.le
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0_le
  have hlog_eq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [φ] at h0_le
  linarith [hlog_eq]

private theorem log_one_add_div_one_sub_lb {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t + (24 * t ^ 3) / (36 + 12 * t - 35 * t ^ 2) ≤ Real.log ((1 + t) / (1 - t)) := by
  let D : ℝ → ℝ := fun u ↦ 36 + 12 * u - 35 * u ^ 2
  let φ : ℝ → ℝ := fun u ↦
    2 * u + (24 * u ^ 3) / D u - (Real.log (1 + u) - Real.log (1 - u))
  have hD_pos : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 < D u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
    dsimp only [D]
    nlinarith
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt φ
        (-(u ^ 3 * (1152 * (1 - u) ^ 4 + 3288 * u * (1 - u) ^ 3 +
          1848 * u ^ 2 * (1 - u) ^ 2 + 50 * u ^ 3 * (1 - u) + 338 * u ^ 4)) /
          ((1 - u ^ 2) * D u ^ 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have hDu : D u ≠ 0 := (hD_pos u hu).ne'
    have hden1 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 24 * x ^ 3) (72 * u ^ 2) u := by
      have hp := (hasDerivAt_pow 3 u).const_mul 24
      refine hp.congr_deriv ?_
      ring
    have h3 : HasDerivAt D (12 - 70 * u) u := by
      have h := ((hasDerivAt_const u 36).add ((hasDerivAt_id u).const_mul 12)).sub
        ((hasDerivAt_pow 2 u).const_mul 35)
      refine h.congr_deriv ?_
      ring
    have hrat := h2.div h3 hDu
    have hl1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
      have h := ((hasDerivAt_const u 1).add (hasDerivAt_id u)).log
        (add_pos_of_pos_of_nonneg one_pos hu0).ne'
      refine h.congr_deriv ?_
      simp
    have hl2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have h := ((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log (sub_pos.mpr hu1).ne'
      refine h.congr_deriv ?_
      simp [neg_div]
    have htot := (h1.add hrat).sub (hl1.sub hl2)
    refine htot.congr_deriv ?_
    have hpu : 1 + u ≠ 0 := by linarith
    have hmu : 1 - u ≠ 0 := by linarith
    have hden_prod : (1 - u ^ 2) * D u ^ 2 ≠ 0 := mul_ne_zero hden1 (pow_ne_zero 2 hDu)
    rw [eq_div_iff hden_prod]
    have h1u2_eq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [h1u2_eq, sub_mul, add_mul, sub_mul]
    have ht1' : (72 * u ^ 2 * D u - 24 * u ^ 3 * (12 - 70 * u)) / D u ^ 2 *
        ((1 + u) * (1 - u) * D u ^ 2) =
        (72 * u ^ 2 * D u - 24 * u ^ 3 * (12 - 70 * u)) * ((1 + u) * (1 - u)) := by
      calc (72 * u ^ 2 * D u - 24 * u ^ 3 * (12 - 70 * u)) / D u ^ 2 *
            ((1 + u) * (1 - u) * D u ^ 2)
          = (72 * u ^ 2 * D u - 24 * u ^ 3 * (12 - 70 * u)) *
              (D u ^ 2 * ((1 + u) * (1 - u)) / D u ^ 2) := by ring
        _ = (72 * u ^ 2 * D u - 24 * u ^ 3 * (12 - 70 * u)) * ((1 + u) * (1 - u)) := by
            rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hDu)]
    have ht2' : (1 + u)⁻¹ * ((1 + u) * (1 - u) * D u ^ 2) = (1 - u) * D u ^ 2 := by
      calc (1 + u)⁻¹ * ((1 + u) * (1 - u) * D u ^ 2)
          = ((1 + u)⁻¹ * (1 + u)) * ((1 - u) * D u ^ 2) := by ring
        _ = (1 - u) * D u ^ 2 := by rw [inv_mul_cancel₀ hpu, one_mul]
    have ht3' : (-(1 - u)⁻¹) * ((1 + u) * (1 - u) * D u ^ 2) = -((1 + u) * D u ^ 2) := by
      calc (-(1 - u)⁻¹) * ((1 + u) * (1 - u) * D u ^ 2)
          = -(((1 - u)⁻¹ * (1 - u)) * ((1 + u) * D u ^ 2)) := by ring
        _ = -((1 + u) * D u ^ 2) := by rw [inv_mul_cancel₀ hmu, one_mul]
    rw [ht1', ht2', ht3']
    dsimp only [D]
    ring
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      have hu0 : 0 ≤ u := hu'.1
      have hu1 : u < 1 := lt_of_le_of_lt hu'.2 ht1
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
      have hDu : 0 < D u := hD_pos u hu'
      rw [(hderiv u hu').deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg h1u2.le (sq_nonneg _))
      have hpoly : 0 ≤ 1152 * (1 - u) ^ 4 + 3288 * u * (1 - u) ^ 3 +
          1848 * u ^ 2 * (1 - u) ^ 2 + 50 * u ^ 3 * (1 - u) + 338 * u ^ 4 := by positivity
      linarith [mul_nonneg (pow_nonneg hu0 3) hpoly]
  have hle_0 : φ t ≤ φ 0 := hanti (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0.le
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle_0
  have hlog_eq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [φ, D] at hle_0
  linarith [hlog_eq]

private theorem robbins_step_le {x : ℝ} (hx : 0 < x) :
    (x + 1 / 2) * Real.log ((x + 1) / x) - 1 ≤ 1 / (12 * x) - 1 / (12 * (x + 1)) := by
  let t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hub := log_one_add_div_one_sub_ub ht0 ht1
  have hrat1 : (1 + t) / (1 - t) = (x + 1) / x := by
    dsimp only [t]
    field_simp
    ring
  have h2x1 : 2 * x + 1 ≠ 0 := by positivity
  have hrat2 : x + 1 / 2 = 1 / (2 * t) := by
    dsimp only [t]
    field_simp
  have h1t2 : 1 - t ^ 2 = (4 * x * (x + 1)) / (2 * x + 1) ^ 2 := by
    dsimp only [t]
    field_simp
    ring
  have hrat3 : (1 / (2 * t)) * ((2 * t ^ 3) / (3 * (1 - t ^ 2))) =
      1 / (12 * x) - 1 / (12 * (x + 1)) := by
    rw [← hrat2, h1t2]
    dsimp only [t]
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hrat1] at hub
  have hmul := mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ x + 1 / 2)
  have h2t : 2 * t ≠ 0 := by positivity
  have hleft : (x + 1 / 2) * (2 * t + (2 * t ^ 3) / (3 * (1 - t ^ 2))) =
      1 + (1 / (12 * x) - 1 / (12 * (x + 1))) := by
    calc (x + 1 / 2) * (2 * t + (2 * t ^ 3) / (3 * (1 - t ^ 2)))
        = (1 / (2 * t)) * (2 * t) + (1 / (2 * t)) * ((2 * t ^ 3) / (3 * (1 - t ^ 2))) := by
          rw [hrat2]; ring
      _ = 1 + (1 / (12 * x) - 1 / (12 * (x + 1))) := by
          rw [one_div_mul_cancel h2t, hrat3]
  linarith

private theorem robbins_step_ge {x : ℝ} (hx : 0 < x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤ (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
  let t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlb := log_one_add_div_one_sub_lb ht0 ht1
  have hrat1 : (1 + t) / (1 - t) = (x + 1) / x := by
    dsimp only [t]
    field_simp
    ring
  have h2x1 : 2 * x + 1 ≠ 0 := by positivity
  have hrat2 : x + 1 / 2 = 1 / (2 * t) := by
    dsimp only [t]
    field_simp
  have hD_eq : 36 + 12 * t - 35 * t ^ 2 =
      ((12 * x + 1) * (12 * (x + 1) + 1)) / (2 * x + 1) ^ 2 := by
    dsimp only [t]
    field_simp
    ring
  have hrat3 : (1 / (2 * t)) * ((24 * t ^ 3) / (36 + 12 * t - 35 * t ^ 2)) =
      1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) := by
    rw [← hrat2, hD_eq]
    dsimp only [t]
    have h12x : 12 * x + 1 ≠ 0 := by positivity
    have h12x1 : 12 * (x + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrat1] at hlb
  have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ x + 1 / 2)
  have h2t : 2 * t ≠ 0 := by positivity
  have hleft : (x + 1 / 2) * (2 * t + (24 * t ^ 3) / (36 + 12 * t - 35 * t ^ 2)) =
      1 + (1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1)) := by
    calc (x + 1 / 2) * (2 * t + (24 * t ^ 3) / (36 + 12 * t - 35 * t ^ 2))
        = (1 / (2 * t)) * (2 * t) +
            (1 / (2 * t)) * ((24 * t ^ 3) / (36 + 12 * t - 35 * t ^ 2)) := by
          rw [hrat2]; ring
      _ = 1 + (1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1)) := by
          rw [one_div_mul_cancel h2t, hrat3]
  linarith

private theorem tendsto_stirling_tail (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.Gamma (x + (n : ℝ) + 1)) -
      ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ)) + Real.log (2 * π) / 2))
      atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦
    Real.log (Real.Gamma (x + (n : ℝ) + 1)) -
      ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ) + 1) - (x + (n : ℝ) + 1) +
        Real.log (2 * π) / 2)
  let R : ℕ → ℝ := fun n ↦
    (x + (n : ℝ) + 1 / 2) * Real.log ((x + (n : ℝ) + 1) / (x + (n : ℝ))) - 1
  have hdecomp : (fun n : ℕ ↦ Real.log (Real.Gamma (x + (n : ℝ) + 1)) -
      ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ)) + Real.log (2 * π) / 2)) =
      fun n ↦ S n + R n := by
    ext n
    have hxn : 0 < x + (n : ℝ) := by positivity
    have hxn1 : 0 < x + (n : ℝ) + 1 := by positivity
    dsimp only [S, R]
    rw [Real.log_div hxn1.ne' hxn.ne']
    ring
  have hx_atTop : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hx1_atTop : Tendsto (fun n : ℕ ↦ x + (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hx_atTop
  rw [hdecomp, ← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ 3 * (x + (n : ℝ) + 1)) atTop atTop := by
      simpa using hx1_atTop
    refine squeeze_zero (g := fun n : ℕ ↦ (2 : ℝ) / ((1 : ℝ) ^ 3 * (x + (n : ℝ) + 1)))
        (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (tendsto_const_nhds.div_atTop hden)
    have hxn1 : 0 < x + (n : ℝ) + 1 := by positivity
    let z : ℂ := ((x + (n : ℝ) + 1 : ℝ) : ℂ)
    have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hxn1.ne'
    have hz_arg : |z.arg| ≤ π - (π / 2) := by
      rw [Complex.arg_ofReal_of_nonneg hxn1.le, abs_zero]
      linarith [pi_pos]
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := π / 2)
      (by positivity) (by linarith [pi_pos]) hz_arg hz_ne
    have hnorm : ‖z‖ = x + (n : ℝ) + 1 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn1]
    have hgamma : ‖Complex.Gamma z‖ = Real.Gamma (x + (n : ℝ) + 1) := by
      dsimp only [z]
      rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.Gamma_pos_of_pos hxn1)]
    have hcos : 1 - Real.cos (π / 2) = 1 := by simp
    have hre : z.re - 1 / 2 = x + (n : ℝ) + 1 / 2 := by simp [z]; ring
    have him : z.im = 0 := by simp [z]
    rw [hnorm, hgamma, hcos, hre, him, zero_mul, sub_zero] at hst
    exact hst
  · refine squeeze_zero
        (g := fun n : ℕ ↦ (12 * (x + (n : ℝ)))⁻¹ - (12 * (x + (n : ℝ) + 1))⁻¹)
        (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · have hxn : 0 < x + (n : ℝ) := by positivity
      have h1 := robbins_step_ge hxn
      have hpos : (0 : ℝ) < 1 / (12 * (x + (n : ℝ)) + 1) - 1 / (12 * (x + (n : ℝ) + 1) + 1) := by
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      dsimp only [R]
      linarith
    · have hxn : 0 < x + (n : ℝ) := by positivity
      simpa only [R, one_div] using robbins_step_le hxn
    · have hinv : Tendsto (fun n : ℕ ↦ (12 * (x + (n : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hx_atTop.const_mul_atTop (by norm_num))
      have hinv1 : Tendsto (fun n : ℕ ↦ (12 * (x + (n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hx1_atTop.const_mul_atTop (by norm_num))
      simpa only [sub_zero] using hinv.sub hinv1

/-- **Robbins' Stirling bounds** (`main.tex:637`): for every `x > 0`,
`√(2 π) x^{x + 1/2} exp(-x + 1 / (12 x + 1)) ≤ Γ(x + 1)` and
`Γ(x + 1) ≤ √(2 π) x^{x + 1/2} exp(-x + 1 / (12 x))`. -/
theorem robbins_gamma_bounds {x : ℝ} (hx : 0 < x) :
    √(2 * π) * x ^ (x + 1 / 2) * Real.exp (-x + 1 / (12 * x + 1)) ≤ Real.Gamma (x + 1) ∧
      Real.Gamma (x + 1) ≤ √(2 * π) * x ^ (x + 1 / 2) * Real.exp (-x + 1 / (12 * x)) := by
  let L : ℝ → ℝ := fun y ↦
    Real.log (Real.Gamma (y + 1)) -
      ((y + 1 / 2) * Real.log y - y + Real.log (2 * π) / 2 + 1 / (12 * y + 1))
  let U : ℝ → ℝ := fun y ↦
    Real.log (Real.Gamma (y + 1)) -
      ((y + 1 / 2) * Real.log y - y + Real.log (2 * π) / 2 + 1 / (12 * y))
  have hlog_step : ∀ y : ℝ, 0 < y →
      Real.log (Real.Gamma (y + 2)) - Real.log (Real.Gamma (y + 1)) = Real.log (y + 1) := by
    intro y hy
    have hgy : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [show y + 2 = (y + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.log_mul (by positivity) hgy.ne']
    ring
  have hU_mono : ∀ n : ℕ, U x ≤ U (x + (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have hy : 0 < x + (n : ℝ) := by positivity
      have h1 : 0 < x + (n : ℝ) + 1 := by positivity
      have hs := robbins_step_le hy
      have hgl := hlog_step (x + (n : ℝ)) hy
      have hldiv : Real.log ((x + (n : ℝ) + 1) / (x + (n : ℝ))) =
          Real.log (x + (n : ℝ) + 1) - Real.log (x + (n : ℝ)) :=
        Real.log_div h1.ne' hy.ne'
      have hmul_eq :
          (x + (n : ℝ) + 1 / 2) * (Real.log (x + (n : ℝ) + 1) - Real.log (x + (n : ℝ))) =
            (x + (n : ℝ) + 1 + 1 / 2) * Real.log (x + (n : ℝ) + 1) -
              (x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) -
              Real.log (x + (n : ℝ) + 1) := by
        ring
      rw [hldiv, hmul_eq] at hs
      dsimp only [U]
      rw [Nat.cast_add, Nat.cast_one]
      simp_rw [show x + ((n : ℝ) + 1) = (x + (n : ℝ)) + 1 from (add_assoc x (n : ℝ) 1).symm]
      rw [show (x + (n : ℝ)) + 1 + 1 = (x + (n : ℝ)) + 2 by ring]
      linarith
  have hL_anti : ∀ n : ℕ, L (x + (n : ℝ)) ≤ L x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      have hy : 0 < x + (n : ℝ) := by positivity
      have h1 : 0 < x + (n : ℝ) + 1 := by positivity
      have hs := robbins_step_ge hy
      have hgl := hlog_step (x + (n : ℝ)) hy
      have hldiv : Real.log ((x + (n : ℝ) + 1) / (x + (n : ℝ))) =
          Real.log (x + (n : ℝ) + 1) - Real.log (x + (n : ℝ)) :=
        Real.log_div h1.ne' hy.ne'
      have hmul_eq :
          (x + (n : ℝ) + 1 / 2) * (Real.log (x + (n : ℝ) + 1) - Real.log (x + (n : ℝ))) =
            (x + (n : ℝ) + 1 + 1 / 2) * Real.log (x + (n : ℝ) + 1) -
              (x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) -
              Real.log (x + (n : ℝ) + 1) := by
        ring
      rw [hldiv, hmul_eq] at hs
      dsimp only [L]
      rw [Nat.cast_add, Nat.cast_one]
      simp_rw [show x + ((n : ℝ) + 1) = (x + (n : ℝ)) + 1 from (add_assoc x (n : ℝ) 1).symm]
      rw [show (x + (n : ℝ)) + 1 + 1 = (x + (n : ℝ)) + 2 by ring]
      linarith
  have hx_atTop : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have hlim_U : Tendsto (fun n : ℕ ↦ U (x + (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (12 * (x + (n : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hx_atTop.const_mul_atTop (by norm_num))
    simpa only [U, one_div, sub_zero,
        show ∀ a b c : ℝ, a - (b + c) = (a - b) - c from fun _ _ _ ↦ by ring]
      using (tendsto_stirling_tail x hx).sub hinv
  have hlim_L : Tendsto (fun n : ℕ ↦ L (x + (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (12 * (x + (n : ℝ)) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 (hx_atTop.const_mul_atTop (by norm_num)))
    simpa only [L, one_div, sub_zero,
        show ∀ a b c : ℝ, a - (b + c) = (a - b) - c from fun _ _ _ ↦ by ring]
      using (tendsto_stirling_tail x hx).sub hinv
  have hU_le : U x ≤ 0 := ge_of_tendsto' hlim_U hU_mono
  have hL_ge : 0 ≤ L x := le_of_tendsto' hlim_L hL_anti
  have hlog_expr : ∀ corr : ℝ,
      Real.log (√(2 * π) * x ^ (x + 1 / 2) * Real.exp (-x + corr)) =
      (x + 1 / 2) * Real.log x - x + Real.log (2 * π) / 2 + corr := by
    intro corr
    rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hx _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos hx _).ne',
      Real.log_sqrt (by positivity), Real.log_rpow hx, Real.log_exp]
    ring
  have hgx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hgx1, hlog_expr (1 / (12 * x + 1))]
    dsimp only [L] at hL_ge
    linarith
  · rw [← Real.log_le_log_iff hgx1 (by positivity), hlog_expr (1 / (12 * x))]
    dsimp only [U] at hU_le
    linarith

/-- Robbins ratio upper bound (`main.tex:637` consequence, lines 639–649) for `m ≥ 3`:
`Γ((m + 1) / 2) / Γ(m / 2) ≤ (1 / √e) √(m / 2) (1 - 1 / m)^{m / 2} / (1 - 2 / m)^{(m - 1) / 2}`. -/
theorem gamma_ratio_le_robbins {m : ℕ} (hm : 3 ≤ m) :
    Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) ≤
      (1 / √(Real.exp 1)) * √((m : ℝ) / 2) *
        (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  let x₁ : ℝ := ((m : ℝ) - 1) / 2
  let x₂ : ℝ := (m : ℝ) / 2 - 1
  have hx₁ : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₂ : 0 < x₂ := by dsimp only [x₂]; linarith
  have hnum_eq : ((m : ℝ) + 1) / 2 = x₁ + 1 := by dsimp only [x₁]; ring
  have hden_eq : (m : ℝ) / 2 = x₂ + 1 := by dsimp only [x₂]; ring
  have hub := (robbins_gamma_bounds hx₁).2
  have hlb := (robbins_gamma_bounds hx₂).1
  rw [← hnum_eq] at hub
  rw [← hden_eq] at hlb
  have hden_pos : 0 < √(2 * π) * x₂ ^ (x₂ + 1 / 2) * Real.exp (-x₂ + 1 / (12 * x₂ + 1)) := by
    positivity
  have hdiv := div_le_div₀ (by positivity) hub hden_pos hlb
  have hcorr : 1 / (12 * x₁) ≤ 1 / (12 * x₂ + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    dsimp only [x₁, x₂]
    linarith
  have hexp_le : Real.exp (-x₁ + 1 / (12 * x₁)) / Real.exp (-x₂ + 1 / (12 * x₂ + 1)) ≤
      1 / √(Real.exp 1) := by
    have hsqrt_e : (1 : ℝ) / √(Real.exp 1) = Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (Real.exp_pos 1).le, ← Real.exp_mul]
      simp
    rw [← Real.exp_sub, hsqrt_e, Real.exp_le_exp]
    dsimp only [x₁, x₂] at hcorr ⊢
    linarith
  have hpow_eq : x₁ ^ (x₁ + 1 / 2) / x₂ ^ (x₂ + 1 / 2) =
      √((m : ℝ) / 2) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
        (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hx₁_eq : x₁ = ((m : ℝ) / 2) * (1 - 1 / (m : ℝ)) := by
      dsimp only [x₁]; field_simp
    have hx₂_eq : x₂ = ((m : ℝ) / 2) * (1 - 2 / (m : ℝ)) := by
      dsimp only [x₂]; field_simp
    have hx₁_exp : x₁ + 1 / 2 = (m : ℝ) / 2 := by dsimp only [x₁]; ring
    have hx₂_exp : x₂ + 1 / 2 = ((m : ℝ) - 1) / 2 := by dsimp only [x₂]; ring
    rw [hx₁_exp, hx₂_exp, hx₁_eq, hx₂_eq,
      Real.mul_rpow (by positivity) (by rw [sub_nonneg, div_le_one (by positivity)]; linarith),
      Real.mul_rpow (by positivity) (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
    have hm_rpow : ((m : ℝ) / 2) ^ ((m : ℝ) / 2) / ((m : ℝ) / 2) ^ (((m : ℝ) - 1) / 2) =
        √((m : ℝ) / 2) := by
      rw [← Real.rpow_sub (by positivity),
        show (m : ℝ) / 2 - ((m : ℝ) - 1) / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
    rw [← div_mul_div_comm, hm_rpow]
    ring
  have hcancel : (√(2 * π) * x₁ ^ (x₁ + 1 / 2) * Real.exp (-x₁ + 1 / (12 * x₁))) /
      (√(2 * π) * x₂ ^ (x₂ + 1 / 2) * Real.exp (-x₂ + 1 / (12 * x₂ + 1))) =
      (x₁ ^ (x₁ + 1 / 2) / x₂ ^ (x₂ + 1 / 2)) *
        (Real.exp (-x₁ + 1 / (12 * x₁)) / Real.exp (-x₂ + 1 / (12 * x₂ + 1))) := by
    have hpi : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [hcancel, hpow_eq] at hdiv
  refine hdiv.trans ?_
  have hnonneg : 0 ≤ √((m : ℝ) / 2) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
      (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
    have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ 1 - 2 / (m : ℝ) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    positivity
  calc (√((m : ℝ) / 2) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
          (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) *
        (Real.exp (-x₁ + 1 / (12 * x₁)) / Real.exp (-x₂ + 1 / (12 * x₂ + 1)))
      ≤ (√((m : ℝ) / 2) * (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) /
          (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) * (1 / √(Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hexp_le hnonneg
    _ = (1 / √(Real.exp 1)) * √((m : ℝ) / 2) *
          (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by ring

/-- Lower bound on `speckleSegmentMSE m` for `m ≥ 3` (Eq. (22)):
`2 m (1 - (1 / √e) (1 - 1 / m)^{m / 2} / (1 - 2 / m)^{(m - 1) / 2}) ≤ speckleSegmentMSE m`. -/
theorem speckleSegmentMSE_ge_robbins {m : ℕ} (hm : 3 ≤ m) :
    2 * (m : ℝ) * (1 - (1 / √(Real.exp 1)) *
      (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) ≤
      speckleSegmentMSE m := by
  rw [speckleSegmentMSE_def]
  have hrat := gamma_ratio_le_robbins hm
  have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 2 * √(2 * (m : ℝ)))
  have hsqrt : √(2 * (m : ℝ)) * √((m : ℝ) / 2) = (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * (m : ℝ) * ((m : ℝ) / 2) = (m : ℝ) ^ 2 := by ring
    rw [this, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hrhs : 2 * √(2 * (m : ℝ)) *
      ((1 / √(Real.exp 1)) * √((m : ℝ) / 2) *
        (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) =
      2 * (m : ℝ) * ((1 / √(Real.exp 1)) *
        (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) := by
    calc 2 * √(2 * (m : ℝ)) *
          ((1 / √(Real.exp 1)) * √((m : ℝ) / 2) *
            (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2))
        = 2 * (√(2 * (m : ℝ)) * √((m : ℝ) / 2)) * ((1 / √(Real.exp 1)) *
            (1 - 1 / (m : ℝ)) ^ ((m : ℝ) / 2) / (1 - 2 / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)) := by
          ring
      _ = _ := by rw [hsqrt]
  linarith

private theorem abs_log_one_sub_add_quad_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 * u ^ 3 := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (-(t ^ 2 / (1 - t))) t := by
    intro t ht
    have ht1 : t < 1 := by linarith [ht.2, hu1]
    have hl : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      have hd := ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log (sub_ne_zero.mpr ht1.ne')
      refine hd.congr_deriv ?_
      simp [neg_div]
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      have hd := (hasDerivAt_pow 2 t).div_const 2
      refine hd.congr_deriv ?_
      ring
    have htot := (hl.add (hasDerivAt_id t)).add hp
    refine htot.congr_deriv ?_
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp
    ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) (fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1
      have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, hu1]
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg t) (by linarith))]
      calc t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1t
        _ = 2 * t ^ 2 := by ring
        _ ≤ 2 * u ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht.2) (by norm_num))
    (convex_Icc 0 u) (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0)
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, Real.norm_eq_abs] at hmv
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hmv
  exact hmv.trans_eq (by ring)

/-- Explicit asymptotic convergence of the Robbins ratio term (lines 410–418): for all `T ≥ 6`,
`|T (1 - (1 / √e) (1 - 1 / T)^{T / 2} / (1 - 2 / T)^{(T - 1) / 2}) - 1 / 4| ≤ 14 / T`,
with limit `1 / 4` and rate `O(T⁻¹)` as `T → ∞`. -/
theorem robbins_asymptotic_quarter :
    let f : ℝ → ℝ := fun T ↦
      T * (1 - (1 / √(Real.exp 1)) * (1 - 1 / T) ^ (T / 2) / (1 - 2 / T) ^ ((T - 1) / 2))
    (∀ T : ℝ, 6 ≤ T → |f T - 1 / 4| ≤ 14 / T) ∧
      Tendsto f atTop (𝓝 (1 / 4)) ∧
      (fun T ↦ f T - 1 / 4) =O[atTop] (fun T : ℝ ↦ T⁻¹) := by
  intro f
  have hbound : ∀ T : ℝ, 6 ≤ T → |f T - 1 / 4| ≤ 14 / T := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have h1T : 0 < 1 - 1 / T := by rw [sub_pos, div_lt_one hT0]; linarith
    have h2T : 0 < 1 - 2 / T := by rw [sub_pos, div_lt_one hT0]; linarith
    let g : ℝ := -1 / 2 + (T / 2) * Real.log (1 - 1 / T) - ((T - 1) / 2) * Real.log (1 - 2 / T)
    have hf_eq : f T = T * (1 - Real.exp g) := by
      dsimp only [f]
      congr 1
      have hhexp : Real.exp g =
          (1 / √(Real.exp 1)) * (1 - 1 / T) ^ (T / 2) / (1 - 2 / T) ^ ((T - 1) / 2) := by
        dsimp only [g]
        rw [Real.exp_sub, Real.exp_add, mul_comm (T / 2) _, mul_comm ((T - 1) / 2) _,
          Real.exp_mul, Real.exp_mul, Real.exp_log h1T, Real.exp_log h2T,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg,
          ← Real.exp_one_rpow (1 / 2), ← Real.sqrt_eq_rpow]
        simp_rw [← one_div]
      rw [hhexp]
    have hr1 := abs_log_one_sub_add_quad_le (u := 1 / T) (by positivity)
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hr2 := abs_log_one_sub_add_quad_le (u := 2 / T) (by positivity)
      (by rw [div_le_div_iff₀ hT0 (by norm_num)]; linarith)
    set r₁ : ℝ := Real.log (1 - 1 / T) + 1 / T + (1 / T) ^ 2 / 2
    set r₂ : ℝ := Real.log (1 - 2 / T) + 2 / T + (2 / T) ^ 2 / 2
    have hg_eq : g + 1 / (4 * T) =
        -1 / T ^ 2 + (T / 2) * r₁ - ((T - 1) / 2) * r₂ := by
      have hl1 : Real.log (1 - 1 / T) = -1 / T - 1 / (2 * T ^ 2) + r₁ := by
        dsimp only [r₁]; ring
      have hl2 : Real.log (1 - 2 / T) = -2 / T - 2 / T ^ 2 + r₂ := by
        dsimp only [r₂]; ring
      dsimp only [g]
      rw [hl1, hl2]
      field_simp
      ring
    have hg_err : |g + 1 / (4 * T)| ≤ 10 / T ^ 2 := by
      rw [hg_eq]
      have htri := abs_add_le (-1 / T ^ 2 + (T / 2) * r₁) (-(((T - 1) / 2) * r₂))
      have htri2 := abs_add_le (-1 / T ^ 2) ((T / 2) * r₁)
      rw [abs_neg] at htri
      have ha1 : |-1 / T ^ 2| = 1 / T ^ 2 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_pos hT0)]
      have ha2 : |(T / 2) * r₁| ≤ 1 / T ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < T / 2)]
        calc (T / 2) * |r₁| ≤ (T / 2) * (2 * (1 / T) ^ 3) :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ = 1 / T ^ 2 := by field_simp
      have ha3 : |((T - 1) / 2) * r₂| ≤ 8 / T ^ 2 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < (T - 1) / 2)]
        calc ((T - 1) / 2) * |r₂| ≤ ((T - 1) / 2) * (2 * (2 / T) ^ 3) :=
              mul_le_mul_of_nonneg_left hr2 (by linarith)
          _ ≤ (T / 2) * (2 * (2 / T) ^ 3) := by gcongr; linarith
          _ = 8 / T ^ 2 := by field_simp; ring
      calc |-1 / T ^ 2 + (T / 2) * r₁ - ((T - 1) / 2) * r₂|
          ≤ |-1 / T ^ 2 + (T / 2) * r₁| + |((T - 1) / 2) * r₂| := htri
        _ ≤ (|-1 / T ^ 2| + |(T / 2) * r₁|) + |((T - 1) / 2) * r₂| := by gcongr
        _ ≤ (1 / T ^ 2 + 1 / T ^ 2) + 8 / T ^ 2 := by rw [ha1]; gcongr
        _ = 10 / T ^ 2 := by ring
    have hg_abs : |g| ≤ 2 / T := by
      have h1 : |g| ≤ |g + 1 / (4 * T)| + |1 / (4 * T)| := by
        simpa using abs_add_le (g + 1 / (4 * T)) (-(1 / (4 * T)))
      have ha4 : |1 / (4 * T)| = 1 / (4 * T) := abs_of_pos (by positivity)
      have h10 : 10 / T ^ 2 ≤ (5 / 3) / T := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hT0) hT0]
        nlinarith
      calc |g| ≤ 10 / T ^ 2 + 1 / (4 * T) := by linarith
        _ ≤ (5 / 3) / T + 1 / (4 * T) := by linarith
        _ = (23 / 12) / T := by ring
        _ ≤ 2 / T := div_le_div_of_nonneg_right (by norm_num) hT0.le
    have hg_le1 : |g| ≤ 1 := hg_abs.trans ((div_le_one hT0).mpr (by linarith))
    have hexp_bound : |Real.exp g - (1 + g)| ≤ g ^ 2 := by
      have hb := Real.exp_bound hg_le1 (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_succ] at hb
      ring_nf at hb ⊢
      nlinarith [sq_nonneg g, sq_abs g]
    have h1exp : |(1 - Real.exp g) - 1 / (4 * T)| ≤ 14 / T ^ 2 := by
      have hid : (1 - Real.exp g) - 1 / (4 * T) =
          -(Real.exp g - (1 + g)) - (g + 1 / (4 * T)) := by ring
      rw [hid]
      have htri := abs_add_le (-(Real.exp g - (1 + g))) (-(g + 1 / (4 * T)))
      rw [abs_neg, abs_neg] at htri
      have hg2 : g ^ 2 ≤ 4 / T ^ 2 := by
        rw [← sq_abs]
        calc |g| ^ 2 ≤ (2 / T) ^ 2 := sq_le_sq' (by linarith [abs_nonneg g]) hg_abs
          _ = 4 / T ^ 2 := by ring
      calc |-(Real.exp g - (1 + g)) + -(g + 1 / (4 * T))|
          ≤ |Real.exp g - (1 + g)| + |g + 1 / (4 * T)| := htri
        _ ≤ 4 / T ^ 2 + 10 / T ^ 2 := by linarith
        _ = 14 / T ^ 2 := by ring
    rw [hf_eq]
    have hmul_id : T * (1 - Real.exp g) - 1 / 4 = T * ((1 - Real.exp g) - 1 / (4 * T)) := by
      field_simp
    rw [hmul_id, abs_mul, abs_of_pos hT0]
    calc T * |(1 - Real.exp g) - 1 / (4 * T)| ≤ T * (14 / T ^ 2) :=
          mul_le_mul_of_nonneg_left h1exp hT0.le
      _ = 14 / T := by field_simp
  refine ⟨hbound, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (g := fun T : ℝ ↦ 14 / T)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (6 : ℝ)] with T hT
      exact hbound T hT
    · simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 14
  · refine IsBigO.of_bound 14 ?_
    filter_upwards [eventually_ge_atTop (6 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
    exact (hbound T hT).trans_eq (div_eq_mul_inv 14 T)

end Papers.arxiv_2501_11860
