/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Papers.arxiv_2508_07206.BlockActions
public import Papers.arxiv_2508_07206.ShiftBlocks
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Signal Spectral Characteristics, Delay Norms, and Monte Carlo Estimators (`arXiv:2508.07206v2`)

Formalization of the signal-model formulas, Gaussian white noise spectral characterization, phase
and group delay formulas, truncated $L_2(\mathbb{T}^*)$ error norms, proportional-block quadratic
forms, finite cosine projections, Monte Carlo estimators, and compiled-source discrepancy
counterexamples
from Sections 3 and 5 of Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method
for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters*
(`arXiv:2508.07206v2`), proved under standard Lean axioms.

## Main declarations

* `sinSpectralFormula`, `spectralTransform_sin`: exact closed-form cosine-basis spectral
  characteristic of $f(t) = \sin(\omega t)$ across $i = 0$, resonant $i\pi = T\omega$, and
  non-resonant $i\pi \neq T\omega$.
* `cosSpectralFormula`, `spectralTransform_cos`: exact closed-form cosine-basis spectral
  characteristic of $f(t) = \cos(\omega t)$ across $i = 0$, resonant $i\pi = T\omega$, and
  non-resonant $i\pi \neq T\omega$.
* `whiteNoiseSpectralCoeff`, `hasLaw_whiteNoiseSpectralCoeff`,
  `iIndepFun_whiteNoiseSpectralCoeff`, `integral_sum_sq_whiteNoiseSpectralCoeff`,
  `tendsto_expected_aPrioriErrorBoundSq_atTop`: i.i.d. $\mathcal{N}(0, 1)$ characterization of the
  spectral transform of standard Gaussian white noise via `ProbabilityTheory.IsIsonormalProcess`
  and divergence of $\mathbb{E}[(\mathcal{E}_0^+)^2] = \sigma^2 L$ as $L \to \infty$.
* `usefulSignal`, `detNoiseSignal`, `detNoiseSpectralFormula`,
  `spectralTransform_detNoiseSignal`, `spectralTransform_useful_plus_detNoise`: Section 5 test
  signals and composite input spectra.
* `phaseDelay`, `groupDelay`, `phaseDelay_exp_neg_mul_I`, `groupDelay_arg_exp_neg_mul_I`:
  phase delay $\tau_\varphi$ and group delay $\tau_g$ with exact evaluation on pure time delays.
* `intervalErrorSq`, `intervalError`, `truncIndicatorLp`,
  `hasSum_propBlockIndicator_mul_spectralTransform`,
  `tsum_spectralTransform_mul_truncIndicatorLp`,
  `tsum_truncIndicatorLp_mul_propBlock_eq_intervalErrorSq`,
  `tsum_spectralTransform_mul_propBlock_eq_intervalErrorSq`,
  `tsum_sub_mul_propBlock_eq_intervalErrorSq`, `intervalErrorSq_zero_le_integral_sq`,
  `finiteProjection_L2Signal_eq`, `tendsto_finiteProjection_L2Signal`:
  truncated $L_2([0, T - \tau])$ error norms, orthogonal projection identity for
  $\chi_{[0, T - \tau]}$, Parseval and $A$-matrix quadratic expansions, finite cosine truncation
  convergence, and the a priori bound $\mathcal{E}_0 \le \mathcal{E}_0^+$.
* `sampleMean`, `sampleMean_eq_mcSampleMean`, `sampleStdDev`: empirical mean and biased sample
  standard deviation estimators for Monte Carlo error analysis.
* `erratum_propBlockIndicator_counterexample`, `erratum_deltaSpectrum_counterexample`: concrete
  counterexamples for the $\chi_{[0, \tau]}$ vs. $\chi_{[0, T-\tau]}$ formula on lines 239--240
  and $\Delta = X^* - G$ vs. $\Delta = X^* - U$ on line 603.

## Source correspondence

* `Article_arXiv_v2.tex`, `\label{secSpectral}` (lines 249--263)
  and `\label{secNumerical}` (lines 536--765).
-/

public section

namespace Papers.arxiv_2508_07206

open Complex MeasureTheory Set
open scoped Real ENNReal NNReal Topology

/-! ### 1. Spectral characteristics of sine and cosine signals (Section 3, lines 251--260) -/

/-- Closed-form non-stationary cosine-basis spectral characteristic of $f(t) = \sin(\omega t)$ on
$[0, T]$ for $\omega > 0$ (Section 3, line 253). -/
noncomputable def sinSpectralFormula (T ω : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then
    (1 - Real.cos (T * ω)) / (Real.sqrt T * ω)
  else if (i : ℝ) * Real.pi = T * ω then
    0
  else
    T * Real.sqrt (2 * T) * ω * ((-1 : ℝ) ^ i * Real.cos (T * ω) - 1) /
      (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2)

theorem sinSpectralFormula_def (T ω : ℝ) (i : ℕ) :
    sinSpectralFormula T ω i =
      if i = 0 then
        (1 - Real.cos (T * ω)) / (Real.sqrt T * ω)
      else if (i : ℝ) * Real.pi = T * ω then
        0
      else
        T * Real.sqrt (2 * T) * ω * ((-1 : ℝ) ^ i * Real.cos (T * ω) - 1) /
          (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2) := by
  rw [sinSpectralFormula]

@[simp]
theorem sinSpectralFormula_zero (T ω : ℝ) :
    sinSpectralFormula T ω 0 = (1 - Real.cos (T * ω)) / (Real.sqrt T * ω) := by
  simp [sinSpectralFormula]

theorem sinSpectralFormula_of_resonant {T ω : ℝ} {i : ℕ} (hi : i ≠ 0)
    (hres : (i : ℝ) * Real.pi = T * ω) :
    sinSpectralFormula T ω i = 0 := by
  simp [sinSpectralFormula, hi, hres]

theorem sinSpectralFormula_of_nonresonant {T ω : ℝ} {i : ℕ} (hi : i ≠ 0)
    (hres : (i : ℝ) * Real.pi ≠ T * ω) :
    sinSpectralFormula T ω i =
      T * Real.sqrt (2 * T) * ω * ((-1 : ℝ) ^ i * Real.cos (T * ω) - 1) /
        (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2) := by
  simp [sinSpectralFormula, hi, hres]

private lemma integral_cos_mul_sin_of_eq {T ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..T, Real.cos (ω * t) * Real.sin (ω * t) =
      (Real.sin (T * ω)) ^ 2 / (2 * ω) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sin u * Real.cos u) hω.ne' (a := 0) (b := T)
  rw [mul_zero, integral_sin_mul_cos₁, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
    smul_eq_mul, mul_comm ω T] at hsub
  have hcomm : (∫ t in (0 : ℝ)..T, Real.cos (ω * t) * Real.sin (ω * t)) =
      ∫ t in (0 : ℝ)..T, Real.sin (ω * t) * Real.cos (ω * t) :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomm, hsub]
  field_simp [hω.ne']

private lemma integral_cos_mul_sin_of_ne {α β T : ℝ} (hsum : α + β ≠ 0) (hdiff : β - α ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (α * t) * Real.sin (β * t) =
      ((1 - Real.cos ((β + α) * T)) / (β + α) +
        (1 - Real.cos ((β - α) * T)) / (β - α)) / 2 := by
  have hsum' : β + α ≠ 0 := by rwa [add_comm]
  have hpt : (fun t : ℝ ↦ Real.cos (α * t) * Real.sin (β * t)) =
      fun t : ℝ ↦ (Real.sin ((β + α) * t) + Real.sin ((β - α) * t)) / 2 := by
    ext t
    have h1 := Real.sin_add (β * t) (α * t)
    have h2 := Real.sin_sub (β * t) (α * t)
    have ha : (β + α) * t = β * t + α * t := by ring
    have hs : (β - α) * t = β * t - α * t := by ring
    rw [ha, hs, h1, h2]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.sin ((β + α) * t)) volume 0 T :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.sin ((β - α) * t)) volume 0 T :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hint1 := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sin u) hsum' (a := 0) (b := T)
  rw [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul] at hint1
  have hint2 := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sin u) hdiff (a := 0) (b := T)
  rw [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul] at hint2
  rw [hpt, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hint1, hint2]
  field_simp [hsum', hdiff]

private lemma cos_add_nat_mul_pi (x : ℝ) (i : ℕ) :
    Real.cos (x + (i : ℝ) * Real.pi) = (-1 : ℝ) ^ i * Real.cos x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have harg : x + ((i + 1 : ℕ) : ℝ) * Real.pi = (x + (i : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, ih, pow_succ]
    ring

private lemma cos_sub_nat_mul_pi (x : ℝ) (i : ℕ) :
    Real.cos (x - (i : ℝ) * Real.pi) = (-1 : ℝ) ^ i * Real.cos x := by
  have h1 := cos_add_nat_mul_pi (x - (i : ℝ) * Real.pi) i
  have harg : x - (i : ℝ) * Real.pi + (i : ℝ) * Real.pi = x := sub_add_cancel _ _
  rw [harg] at h1
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    Real.cos (x - (i : ℝ) * Real.pi) =
        ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * Real.cos (x - (i : ℝ) * Real.pi) := by
      rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * Real.cos (x - (i : ℝ) * Real.pi)) := by ring
    _ = (-1 : ℝ) ^ i * Real.cos x := by rw [← h1]

private lemma sin_add_nat_mul_pi (x : ℝ) (i : ℕ) :
    Real.sin (x + (i : ℝ) * Real.pi) = (-1 : ℝ) ^ i * Real.sin x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have harg : x + ((i + 1 : ℕ) : ℝ) * Real.pi = (x + (i : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma sin_nat_mul_pi_sub (i : ℕ) (x : ℝ) :
    Real.sin ((i : ℝ) * Real.pi - x) = (-1 : ℝ) ^ (i + 1) * Real.sin x := by
  have harg : (i : ℝ) * Real.pi - x = (-x) + (i : ℝ) * Real.pi := by ring
  rw [harg, sin_add_nat_mul_pi, Real.sin_neg, pow_succ]
  ring

private lemma sqrt_one_div_eq (T : ℝ) : Real.sqrt (1 / T) = 1 / Real.sqrt T := by
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma sqrt_two_div_eq {T : ℝ} (hT : 0 < T) :
    Real.sqrt (2 / T) = Real.sqrt (2 * T) / T := by
  have hmul : Real.sqrt (2 / T) * T = Real.sqrt (2 * T) := by
    calc
      Real.sqrt (2 / T) * T = (Real.sqrt 2 / Real.sqrt T) * (Real.sqrt T * Real.sqrt T) := by
        rw [Real.sqrt_div zero_le_two, Real.mul_self_sqrt hT.le]
      _ = Real.sqrt 2 * Real.sqrt T := by field_simp [(Real.sqrt_pos.mpr hT).ne']
      _ = Real.sqrt (2 * T) := (Real.sqrt_mul zero_le_two T).symm
  rw [← hmul, mul_div_cancel_right₀ _ hT.ne']

/-- Exact closed-form evaluation of `spectralTransform T (fun t ↦ Real.sin (ω * t)) i` for all
$T > 0$, $\omega > 0$, and $i \in \mathbb{N}$ (Section 3, line 253). -/
theorem spectralTransform_sin {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (i : ℕ) :
    spectralTransform T (fun t ↦ Real.sin (ω * t)) i = sinSpectralFormula T ω i := by
  rw [spectralTransform_def]
  by_cases hi : i = 0
  · subst hi
    rw [sinSpectralFormula_zero]
    have hpt : (fun t : ℝ ↦ cosineBasisFun T 0 t * Real.sin (ω * t)) =
        fun t : ℝ ↦ Real.sqrt (1 / T) * Real.sin (ω * t) := by
      ext t; rw [cosineBasisFun_zero]
    have hint := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Real.sin u) hω.ne' (a := 0) (b := T)
    rw [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul, mul_comm ω T] at hint
    rw [hpt, intervalIntegral.integral_const_mul, hint, sqrt_one_div_eq]
    field_simp [hT.ne', hω.ne']
  · by_cases hres : (i : ℝ) * Real.pi = T * ω
    · rw [sinSpectralFormula_of_resonant hi hres]
      have hω_eq : ω = (i : ℝ) * Real.pi / T := by
        rw [hres, mul_comm, mul_div_cancel_right₀ _ hT.ne']
      have hpt : (fun t : ℝ ↦ cosineBasisFun T i t * Real.sin (ω * t)) =
          fun t : ℝ ↦ Real.sqrt (2 / T) * (Real.cos (ω * t) * Real.sin (ω * t)) := by
        ext t
        rw [cosineBasisFun_of_ne_zero hi]
        have harg : (i : ℝ) * Real.pi * t / T = ω * t := by rw [hω_eq]; ring
        rw [harg, mul_assoc]
      rw [hpt, intervalIntegral.integral_const_mul, integral_cos_mul_sin_of_eq hω]
      have hsin0 : Real.sin (T * ω) = 0 := by rw [← hres]; exact Real.sin_nat_mul_pi i
      rw [hsin0]; ring
    · rw [sinSpectralFormula_of_nonresonant hi hres]
      set α : ℝ := (i : ℝ) * Real.pi / T
      have hα_pos : 0 < α := by
        have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
        exact div_pos (mul_pos hi_pos Real.pi_pos) hT
      have hsum : α + ω ≠ 0 := (add_pos hα_pos hω).ne'
      have hdiff : ω - α ≠ 0 := by
        intro h0
        apply hres
        have hωα : ω = α := sub_eq_zero.mp h0
        simp only [α] at hωα
        rw [hωα, mul_div_cancel₀ _ hT.ne']
      have hpt : (fun t : ℝ ↦ cosineBasisFun T i t * Real.sin (ω * t)) =
          fun t : ℝ ↦ Real.sqrt (2 / T) * (Real.cos (α * t) * Real.sin (ω * t)) := by
        ext t; rw [cosineBasisFun_of_ne_zero hi, mul_assoc]; congr 1; congr 1; simp only [α]; ring
      rw [hpt, intervalIntegral.integral_const_mul, integral_cos_mul_sin_of_ne hsum hdiff]
      have harg1 : (ω + α) * T = T * ω + (i : ℝ) * Real.pi := by
        simp only [α]; field_simp [hT.ne']
      have harg2 : (ω - α) * T = T * ω - (i : ℝ) * Real.pi := by
        simp only [α]; field_simp [hT.ne']
      rw [harg1, harg2, cos_add_nat_mul_pi, cos_sub_nat_mul_pi]
      have hden1 : ω + α = (T * ω + (i : ℝ) * Real.pi) / T := by
        simp only [α]; field_simp [hT.ne']
      have hden2 : ω - α = (T * ω - (i : ℝ) * Real.pi) / T := by
        simp only [α]; field_simp [hT.ne']
      have hden_ne1 : T * ω + (i : ℝ) * Real.pi ≠ 0 := by
        intro h0
        have hsum0 : ω + α = 0 := by rw [hden1, h0, zero_div]
        exact hsum (by linarith)
      have hden_ne2 : T * ω - (i : ℝ) * Real.pi ≠ 0 := by
        intro h0; exact hdiff (by rw [hden2, h0, zero_div])
      have hfac : ((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2 =
          -((T * ω + (i : ℝ) * Real.pi) * (T * ω - (i : ℝ) * Real.pi)) := by ring
      rw [hden1, hden2, sqrt_two_div_eq hT, hfac]
      field_simp [hT.ne', hden_ne1, hden_ne2]
      ring

/-- Closed-form non-stationary cosine-basis spectral characteristic of $f(t) = \cos(\omega t)$ on
$[0, T]$ for $\omega > 0$ (Section 3, line 258). -/
noncomputable def cosSpectralFormula (T ω : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then
    Real.sin (T * ω) / (Real.sqrt T * ω)
  else if (i : ℝ) * Real.pi = T * ω then
    Real.sqrt (T / 2)
  else
    T * Real.sqrt (2 * T) * (-1 : ℝ) ^ (i + 1) * ω * Real.sin (T * ω) /
      (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2)

theorem cosSpectralFormula_def (T ω : ℝ) (i : ℕ) :
    cosSpectralFormula T ω i =
      if i = 0 then
        Real.sin (T * ω) / (Real.sqrt T * ω)
      else if (i : ℝ) * Real.pi = T * ω then
        Real.sqrt (T / 2)
      else
        T * Real.sqrt (2 * T) * (-1 : ℝ) ^ (i + 1) * ω * Real.sin (T * ω) /
          (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2) := by
  rw [cosSpectralFormula]

@[simp]
theorem cosSpectralFormula_zero (T ω : ℝ) :
    cosSpectralFormula T ω 0 = Real.sin (T * ω) / (Real.sqrt T * ω) := by
  simp [cosSpectralFormula]

theorem cosSpectralFormula_of_resonant {T ω : ℝ} {i : ℕ} (hi : i ≠ 0)
    (hres : (i : ℝ) * Real.pi = T * ω) :
    cosSpectralFormula T ω i = Real.sqrt (T / 2) := by
  simp [cosSpectralFormula, hi, hres]

theorem cosSpectralFormula_of_nonresonant {T ω : ℝ} {i : ℕ} (hi : i ≠ 0)
    (hres : (i : ℝ) * Real.pi ≠ T * ω) :
    cosSpectralFormula T ω i =
      T * Real.sqrt (2 * T) * (-1 : ℝ) ^ (i + 1) * ω * Real.sin (T * ω) /
        (((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2) := by
  simp [cosSpectralFormula, hi, hres]

private lemma integral_cos_mul_cos_of_ne {α β T : ℝ} (hsum : α + β ≠ 0) (hdiff : α - β ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (α * t) * Real.cos (β * t) =
      (Real.sin ((α + β) * T) / (α + β) + Real.sin ((α - β) * T) / (α - β)) / 2 := by
  have hpt : (fun t : ℝ ↦ Real.cos (α * t) * Real.cos (β * t)) =
      fun t : ℝ ↦ (Real.cos ((α + β) * t) + Real.cos ((α - β) * t)) / 2 := by
    ext t
    have h1 := Real.cos_add (α * t) (β * t)
    have h2 := Real.cos_sub (α * t) (β * t)
    have ha : (α + β) * t = α * t + β * t := by ring
    have hs : (α - β) * t = α * t - β * t := by ring
    rw [ha, hs, h1, h2]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((α + β) * t)) volume 0 T :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((α - β) * t)) volume 0 T :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  have hint1 := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.cos u) hsum (a := 0) (b := T)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint1
  have hint2 := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.cos u) hdiff (a := 0) (b := T)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint2
  rw [hpt, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, hint1, hint2]
  field_simp [hsum, hdiff]

/-- Exact closed-form evaluation of `spectralTransform T (fun t ↦ Real.cos (ω * t)) i` for all
$T > 0$, $\omega > 0$, and $i \in \mathbb{N}$ (Section 3, line 258). -/
theorem spectralTransform_cos {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (i : ℕ) :
    spectralTransform T (fun t ↦ Real.cos (ω * t)) i = cosSpectralFormula T ω i := by
  rw [spectralTransform_def]
  by_cases hi : i = 0
  · subst hi
    rw [cosSpectralFormula_zero]
    have hpt : (fun t : ℝ ↦ cosineBasisFun T 0 t * Real.cos (ω * t)) =
        fun t : ℝ ↦ Real.sqrt (1 / T) * Real.cos (ω * t) := by
      ext t; rw [cosineBasisFun_zero]
    have hint := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Real.cos u) hω.ne' (a := 0) (b := T)
    rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, mul_comm ω T] at hint
    rw [hpt, intervalIntegral.integral_const_mul, hint, sqrt_one_div_eq]
    field_simp [hT.ne', hω.ne']
  · by_cases hres : (i : ℝ) * Real.pi = T * ω
    · rw [cosSpectralFormula_of_resonant hi hres]
      have hω_eq : ω = (i : ℝ) * Real.pi / T := by
        rw [hres, mul_comm, mul_div_cancel_right₀ _ hT.ne']
      have hpt : (fun t : ℝ ↦ cosineBasisFun T i t * Real.cos (ω * t)) =
          fun t : ℝ ↦ Real.sqrt (2 / T) *
            Real.cos ((i : ℝ) * Real.pi * (t - 0) / (T - 0)) ^ 2 := by
        ext t
        rw [cosineBasisFun_of_ne_zero hi]
        have harg : ω * t = (i : ℝ) * Real.pi * t / T := by rw [hω_eq]; ring
        rw [harg, sub_zero, sub_zero]; ring
      rw [hpt, intervalIntegral.integral_const_mul, TauCeti.integral_cos_sq i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi), sub_zero]
      have hdiv2 : (T / 2 : ℝ) = (Real.sqrt T * Real.sqrt T) / (Real.sqrt 2 * Real.sqrt 2) := by
        rw [Real.mul_self_sqrt hT.le, Real.mul_self_sqrt zero_le_two]
      calc
        Real.sqrt (2 / T) * (T / 2) =
            (Real.sqrt 2 / Real.sqrt T) *
              ((Real.sqrt T * Real.sqrt T) / (Real.sqrt 2 * Real.sqrt 2)) := by
          rw [Real.sqrt_div zero_le_two, ← hdiv2]
        _ = Real.sqrt T / Real.sqrt 2 := by
          field_simp [(Real.sqrt_pos.mpr hT).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        _ = Real.sqrt (T / 2) := (Real.sqrt_div hT.le 2).symm
    · rw [cosSpectralFormula_of_nonresonant hi hres]
      set α : ℝ := (i : ℝ) * Real.pi / T
      have hα_pos : 0 < α := by
        have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
        exact div_pos (mul_pos hi_pos Real.pi_pos) hT
      have hsum : α + ω ≠ 0 := (add_pos hα_pos hω).ne'
      have hdiff : α - ω ≠ 0 := by
        intro h0
        apply hres
        have hαω : α = ω := sub_eq_zero.mp h0
        simp only [α] at hαω
        rw [← hαω, mul_div_cancel₀ _ hT.ne']
      have hpt : (fun t : ℝ ↦ cosineBasisFun T i t * Real.cos (ω * t)) =
          fun t : ℝ ↦ Real.sqrt (2 / T) * (Real.cos (α * t) * Real.cos (ω * t)) := by
        ext t; rw [cosineBasisFun_of_ne_zero hi, mul_assoc]; congr 1; congr 1; simp only [α]; ring
      rw [hpt, intervalIntegral.integral_const_mul, integral_cos_mul_cos_of_ne hsum hdiff]
      have harg1 : (α + ω) * T = T * ω + (i : ℝ) * Real.pi := by
        simp only [α]; field_simp [hT.ne']; ring
      have harg2 : (α - ω) * T = (i : ℝ) * Real.pi - T * ω := by
        simp only [α]; field_simp [hT.ne']
      rw [harg1, harg2, sin_add_nat_mul_pi, sin_nat_mul_pi_sub]
      have hden1 : α + ω = ((i : ℝ) * Real.pi + T * ω) / T := by
        simp only [α]; field_simp [hT.ne']
      have hden2 : α - ω = ((i : ℝ) * Real.pi - T * ω) / T := by
        simp only [α]; field_simp [hT.ne']
      have hden_ne1 : (i : ℝ) * Real.pi + T * ω ≠ 0 := by
        intro h0; exact hsum (by rw [hden1, h0, zero_div])
      have hden_ne2 : (i : ℝ) * Real.pi - T * ω ≠ 0 := by
        intro h0; exact hdiff (by rw [hden2, h0, zero_div])
      have hpow : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
      have hfac : ((i : ℝ) * Real.pi) ^ 2 - (T * ω) ^ 2 =
          ((i : ℝ) * Real.pi + T * ω) * ((i : ℝ) * Real.pi - T * ω) := by ring
      rw [hden1, hden2, sqrt_two_div_eq hT, hpow, hfac]
      field_simp [hT.ne', hden_ne1, hden_ne2]
      ring

/-! ### 2. Spectral transform of standard Gaussian white noise (Section 3, line 262) -/

/-- The $i$-th cosine-basis spectral coordinate $Q_i(\omega) = W(q_i)(\omega)$ of a standard
Gaussian white noise process $W : L_2(\mathbb{T}) \to_{\mathbb{R}} (\Omega \to \mathbb{R})$
(Section 3, line 262). -/
noncomputable def whiteNoiseSpectralCoeff {T : ℝ} (hT : 0 < T) {Ω : Type*}
    (W : L2Signal T →ₗ[ℝ] (Ω → ℝ)) (i : ℕ) (ω : Ω) : ℝ :=
  W (intervalCosineBasis hT i) ω

theorem whiteNoiseSpectralCoeff_def {T : ℝ} (hT : 0 < T) {Ω : Type*}
    (W : L2Signal T →ₗ[ℝ] (Ω → ℝ)) (i : ℕ) (ω : Ω) :
    whiteNoiseSpectralCoeff hT W i ω = W (intervalCosineBasis hT i) ω := by
  rw [whiteNoiseSpectralCoeff]

@[simp]
theorem whiteNoiseSpectralCoeff_apply {T : ℝ} (hT : 0 < T) {Ω : Type*}
    (W : L2Signal T →ₗ[ℝ] (Ω → ℝ)) (i : ℕ) (ω : Ω) :
    whiteNoiseSpectralCoeff hT W i ω = W (intervalCosineBasis hT i) ω := by
  rw [whiteNoiseSpectralCoeff]

theorem norm_intervalCosineBasis {T : ℝ} (hT : 0 < T) (i : ℕ) :
    ‖intervalCosineBasis hT i‖ = 1 := by
  rw [intervalCosineBasis_apply]
  exact (orthonormal_cosineBasisLp hT).1 i

theorem nnnorm_intervalCosineBasis {T : ℝ} (hT : 0 < T) (i : ℕ) :
    ‖intervalCosineBasis hT i‖₊ = 1 := by
  apply NNReal.coe_injective
  rw [coe_nnNorm, NNReal.coe_one, norm_intervalCosineBasis hT i]

/-- Each spectral coefficient $Q_i = W(q_i)$ of standard Gaussian white noise is a standard
normal random variable $\mathcal{N}(0, 1)$ (Section 3, line 262). -/
theorem hasLaw_whiteNoiseSpectralCoeff {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
    {W : L2Signal T →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : ProbabilityTheory.IsIsonormalProcess W P) (i : ℕ) :
    ProbabilityTheory.HasLaw (whiteNoiseSpectralCoeff hT W i)
      (ProbabilityTheory.gaussianReal 0 1) P := by
  have hl := hW.hasLaw (intervalCosineBasis hT i)
  rwa [nnnorm_intervalCosineBasis hT i, one_pow] at hl

/-- The sequence $\{Q_i\}_{i=0}^\infty$ of cosine-basis spectral coordinates of standard
Gaussian white noise consists of mutually independent random variables (Section 3, line 262). -/
theorem iIndepFun_whiteNoiseSpectralCoeff {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
    {W : L2Signal T →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : ProbabilityTheory.IsIsonormalProcess W P) :
    ProbabilityTheory.iIndepFun (whiteNoiseSpectralCoeff hT W) P := by
  classical
  have _ := hW.isProbabilityMeasure
  rw [ProbabilityTheory.iIndepFun_iff_finset]
  intro s
  have hmeas : ∀ i : s, AEMeasurable (s.restrict (whiteNoiseSpectralCoeff hT W) i) P :=
    fun i ↦ (hW.measurable (intervalCosineBasis hT i.1)).aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_charFun_pi hmeas]
  intro t
  let coeff : ℕ → ℝ := fun i ↦ if hi : i ∈ s then t.ofLp ⟨i, hi⟩ else 0
  set h : L2Signal T := ∑ i ∈ s, coeff i • intervalCosineBasis hT i
  have hsum_eq : ∀ ω : Ω,
      (∑ i : s, t.ofLp i * whiteNoiseSpectralCoeff hT W i.1 ω) =
        ∑ i ∈ s, coeff i * whiteNoiseSpectralCoeff hT W i ω := by
    intro ω
    rw [← Finset.sum_coe_sort s (fun i ↦ coeff i * whiteNoiseSpectralCoeff hT W i ω)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coeff, i.2]
  have hnorm_sq : ‖h‖ ^ 2 = ∑ i : s, t.ofLp i ^ 2 := by
    have horth := (intervalCosineBasis hT).orthonormal
    have hinner := horth.inner_sum coeff coeff s
    rw [real_inner_self_eq_norm_sq] at hinner
    simp only [starRingEnd_apply, star_trivial] at hinner
    have hsum_sq : (∑ i ∈ s, coeff i * coeff i) = ∑ i : s, t.ofLp i ^ 2 := by
      rw [← Finset.sum_coe_sort s (fun i ↦ coeff i * coeff i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coeff, i.2, sq]
    rw [hinner, hsum_sq]
  have hlhs_int :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (s.restrict (whiteNoiseSpectralCoeff hT W) · ω))) t =
        ∫ ω, Complex.exp
          (Complex.I * ∑ i : s, (t.ofLp i : ℂ) * (whiteNoiseSpectralCoeff hT W i.1 ω : ℂ)) ∂P := by
    have hpi_meas :
        Measurable (fun ω ↦ WithLp.toLp 2 (s.restrict (whiteNoiseSpectralCoeff hT W) · ω)) := by
      refine (WithLp.measurable_toLp 2 _).comp ?_
      rw [measurable_pi_iff]
      intro i
      exact hW.measurable (intervalCosineBasis hT i.1)
    rw [charFun_apply, integral_map hpi_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Finset.restrict]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hW_eval : ∀ ω : Ω, W h ω = ∑ i : s, t.ofLp i * whiteNoiseSpectralCoeff hT W i.1 ω := by
    intro ω
    rw [hsum_eq ω]
    simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      whiteNoiseSpectralCoeff_apply]
  have hrhs_int : charFun (P.map (W h)) 1 =
      ∫ ω, Complex.exp
        (Complex.I * ∑ i : s, (t.ofLp i : ℂ) * (whiteNoiseSpectralCoeff hT W i.1 ω : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map (hW.measurable h).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    congr 1
    rw [hW_eval ω]
    push_cast
    ring
  rw [hlhs_int, ← hrhs_int, (hW.hasLaw h).map_eq, ProbabilityTheory.charFun_gaussianReal]
  have hprod : (∏ i : s, charFun (P.map (s.restrict (whiteNoiseSpectralCoeff hT W) i)) (t.ofLp i)) =
      Complex.exp (-(∑ i : s, ((t.ofLp i : ℂ) ^ 2)) / 2) := by
    have hterm : ∀ i : s,
        charFun (P.map (s.restrict (whiteNoiseSpectralCoeff hT W) i)) (t.ofLp i) =
          Complex.exp (-((t.ofLp i : ℂ) ^ 2) / 2) := by
      intro i
      dsimp only [Finset.restrict]
      rw [(hasLaw_whiteNoiseSpectralCoeff hT hW i.1).map_eq,
        ProbabilityTheory.charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one]
      ring
    simp_rw [hterm, ← Complex.exp_sum]
    congr 1
    simp only [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [hprod]
  congr 1
  have hnorm_c : (‖h‖ ^ 2 : ℂ) = ∑ i : s, (t.ofLp i : ℂ) ^ 2 := by
    exact_mod_cast hnorm_sq
  push_cast
  rw [hnorm_c]
  ring

/-- Expected sum of squares $\mathbb{E}\bigl[\sum_{i=0}^{L-1} Q_i^2\bigr] = L$ of the first
$L$ white noise spectral coefficients (Section 5, lines 639 and 762). -/
theorem integral_sum_sq_whiteNoiseSpectralCoeff {T : ℝ} (hT : 0 < T) {Ω : Type*}
    [MeasurableSpace Ω] {W : L2Signal T →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : ProbabilityTheory.IsIsonormalProcess W P) (L : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range L, whiteNoiseSpectralCoeff hT W i ω ^ 2) ∂P = (L : ℝ) := by
  suffices hmain :
      Integrable (fun ω ↦ ∑ i ∈ Finset.range L, whiteNoiseSpectralCoeff hT W i ω ^ 2) P ∧
      ∫ ω, (∑ i ∈ Finset.range L, whiteNoiseSpectralCoeff hT W i ω ^ 2) ∂P = (L : ℝ) from
    hmain.2
  induction L with
  | zero =>
    refine ⟨by simp, by simp⟩
  | succ L ih =>
    have hsum : (fun ω ↦ ∑ i ∈ Finset.range (L + 1), whiteNoiseSpectralCoeff hT W i ω ^ 2) =
        fun ω ↦ (∑ i ∈ Finset.range L, whiteNoiseSpectralCoeff hT W i ω ^ 2) +
          whiteNoiseSpectralCoeff hT W L ω ^ 2 := by
      ext ω
      exact Finset.sum_range_succ _ L
    have hint2 : Integrable (fun ω ↦ whiteNoiseSpectralCoeff hT W L ω ^ 2) P :=
      (hW.memLp (intervalCosineBasis hT L) ENNReal.ofNat_ne_top).integrable_sq
    have hterm : ∫ ω, whiteNoiseSpectralCoeff hT W L ω ^ 2 ∂P = 1 := by
      simp only [whiteNoiseSpectralCoeff_apply, hW.integral_sq (intervalCosineBasis hT L),
        norm_intervalCosineBasis hT L, one_pow]
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact ih.1.add hint2
    · rw [hsum, integral_add ih.1 hint2, ih.2, hterm, Nat.cast_add, Nat.cast_one]

/-- Expected squared a priori noise norm $\mathbb{E}\bigl[\sum_{i=0}^{L-1} (\sigma Q_i)^2\bigr] =
\sigma^2 L$ for scaled white noise $v(t) = \sigma \eta(t)$ (Section 5, lines 639 and 762). -/
theorem integral_scaled_sum_sq_whiteNoiseSpectralCoeff {T : ℝ} (hT : 0 < T) {Ω : Type*}
    [MeasurableSpace Ω] {W : L2Signal T →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : ProbabilityTheory.IsIsonormalProcess W P) (σ : ℝ) (L : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range L, (σ * whiteNoiseSpectralCoeff hT W i ω) ^ 2) ∂P =
      σ ^ 2 * (L : ℝ) := by
  have hpt : (fun ω ↦ ∑ i ∈ Finset.range L, (σ * whiteNoiseSpectralCoeff hT W i ω) ^ 2) =
      fun ω ↦ σ ^ 2 * ∑ i ∈ Finset.range L, whiteNoiseSpectralCoeff hT W i ω ^ 2 := by
    ext ω
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hpt, integral_const_mul, integral_sum_sq_whiteNoiseSpectralCoeff hT hW L]

/-- For $\sigma \neq 0$, the expected squared a priori bound $\sigma^2 L \to \infty$ as
$L \to \infty$ (Section 5, line 762). -/
theorem tendsto_expected_aPrioriErrorBoundSq_atTop {σ : ℝ} (hσ : σ ≠ 0) :
    Filter.Tendsto (fun L : ℕ ↦ σ ^ 2 * (L : ℝ)) Filter.atTop Filter.atTop := by
  have hpos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop

/-- Non-vacuity witness: on any finite-dimensional cosine modal subspace of $L_2(\mathbb{T})$,
standard Gaussian measure induces an isonormal Gaussian process. -/
theorem exists_subspace_isonormalProcess {T : ℝ} (hT : 0 < T) (L : ℕ) :
    let K := Submodule.span ℝ (Set.range (fun i : Fin L ↦ intervalCosineBasis hT i.1))
    let mK : MeasurableSpace K := borel K
    have _ : BorelSpace K := ⟨rfl⟩
    have hfin : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    @ProbabilityTheory.IsIsonormalProcess K K _ _ mK
      (ProbabilityTheory.stdGaussianLinearObservable K)
      (@ProbabilityTheory.stdGaussian K _ _ hfin mK) := by
  intro K mK bK hfin
  exact @ProbabilityTheory.isIsonormalProcess_stdGaussian K _ _ hfin mK bK

/-! ### 3. Section 5 signal decomposition, phase delay, and group delay (lines 542--620) -/

/-- Useful test signal $u(t) = \sin(10 \pi t)$ (Section 5, line 542). -/
noncomputable def usefulSignal (t : ℝ) : ℝ :=
  Real.sin (10 * Real.pi * t)

theorem usefulSignal_def (t : ℝ) : usefulSignal t = Real.sin (10 * Real.pi * t) := by
  rw [usefulSignal]

@[simp]
theorem usefulSignal_apply (t : ℝ) : usefulSignal t = Real.sin (10 * Real.pi * t) := by
  rw [usefulSignal]

/-- First deterministic noise component $v_1(t) = \sin(78 \pi t)$ (Section 5, line 563). -/
noncomputable def detNoiseComp1 (t : ℝ) : ℝ :=
  Real.sin (78 * Real.pi * t)

theorem detNoiseComp1_def (t : ℝ) : detNoiseComp1 t = Real.sin (78 * Real.pi * t) := by
  rw [detNoiseComp1]

@[simp]
theorem detNoiseComp1_apply (t : ℝ) : detNoiseComp1 t = Real.sin (78 * Real.pi * t) := by
  rw [detNoiseComp1]

/-- Second deterministic noise component $v_2(t) = \cos(95 \pi t)$ (Section 5, line 563). -/
noncomputable def detNoiseComp2 (t : ℝ) : ℝ :=
  Real.cos (95 * Real.pi * t)

theorem detNoiseComp2_def (t : ℝ) : detNoiseComp2 t = Real.cos (95 * Real.pi * t) := by
  rw [detNoiseComp2]

@[simp]
theorem detNoiseComp2_apply (t : ℝ) : detNoiseComp2 t = Real.cos (95 * Real.pi * t) := by
  rw [detNoiseComp2]

/-- Third deterministic noise component $v_3(t) = \sin(112 \pi t)$ (Section 5, line 563). -/
noncomputable def detNoiseComp3 (t : ℝ) : ℝ :=
  Real.sin (112 * Real.pi * t)

theorem detNoiseComp3_def (t : ℝ) : detNoiseComp3 t = Real.sin (112 * Real.pi * t) := by
  rw [detNoiseComp3]

@[simp]
theorem detNoiseComp3_apply (t : ℝ) : detNoiseComp3 t = Real.sin (112 * Real.pi * t) := by
  rw [detNoiseComp3]

/-- Deterministic noise signal $v(t) = \sigma (\sin 78\pi t + \cos 95\pi t + \sin 112\pi t)$
(Section 5, line 546). -/
noncomputable def detNoiseSignal (σ t : ℝ) : ℝ :=
  σ * (detNoiseComp1 t + detNoiseComp2 t + detNoiseComp3 t)

theorem detNoiseSignal_def (σ t : ℝ) :
    detNoiseSignal σ t = σ * (detNoiseComp1 t + detNoiseComp2 t + detNoiseComp3 t) := by
  rw [detNoiseSignal]

@[simp]
theorem detNoiseSignal_apply (σ t : ℝ) :
    detNoiseSignal σ t = σ * (detNoiseComp1 t + detNoiseComp2 t + detNoiseComp3 t) := by
  rw [detNoiseSignal]

/-- Closed-form spectral characteristic $\sigma (V_1 + V_2 + V_3)$ of the deterministic noise
signal (Section 5, lines 562--565). -/
noncomputable def detNoiseSpectralFormula (T σ : ℝ) (i : ℕ) : ℝ :=
  σ * (sinSpectralFormula T (78 * Real.pi) i +
    cosSpectralFormula T (95 * Real.pi) i +
    sinSpectralFormula T (112 * Real.pi) i)

theorem detNoiseSpectralFormula_def (T σ : ℝ) (i : ℕ) :
    detNoiseSpectralFormula T σ i =
      σ * (sinSpectralFormula T (78 * Real.pi) i +
        cosSpectralFormula T (95 * Real.pi) i +
        sinSpectralFormula T (112 * Real.pi) i) := by
  rw [detNoiseSpectralFormula]

/-- Closed-form spectral decomposition $V = \sigma (V_1 + V_2 + V_3)$ of the deterministic noise
signal for $T > 0$ (Section 5, lines 562--565). -/
theorem spectralTransform_detNoiseSignal {T : ℝ} (hT : 0 < T) (σ : ℝ) (i : ℕ) :
    spectralTransform T (detNoiseSignal σ) i = detNoiseSpectralFormula T σ i := by
  have hdef : detNoiseSignal σ =
      fun t ↦ σ * ((detNoiseComp1 + detNoiseComp2 + detNoiseComp3) t) := by
    ext t; simp [detNoiseSignal, add_assoc]
  have hi1 : IntervalIntegrable detNoiseComp1 volume 0 T :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable detNoiseComp2 volume 0 T :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable detNoiseComp3 volume 0 T :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (detNoiseComp1 + detNoiseComp2) volume 0 T := hi1.add hi2
  rw [hdef, spectralTransform_const_mul, spectralTransform_add hi12 hi3,
    spectralTransform_add hi1 hi2]
  have hc1 : spectralTransform T detNoiseComp1 i = sinSpectralFormula T (78 * Real.pi) i :=
    spectralTransform_sin hT (by positivity) i
  have hc2 : spectralTransform T detNoiseComp2 i = cosSpectralFormula T (95 * Real.pi) i :=
    spectralTransform_cos hT (by positivity) i
  have hc3 : spectralTransform T detNoiseComp3 i = sinSpectralFormula T (112 * Real.pi) i :=
    spectralTransform_sin hT (by positivity) i
  rw [hc1, hc2, hc3, detNoiseSpectralFormula_def]

/-- Spectral characteristic $G = U + V$ of the composite input $g(t) = u(t) + v(t)$ for
deterministic noise (Section 5, lines 556--565). -/
theorem spectralTransform_useful_plus_detNoise {T : ℝ} (hT : 0 < T) (σ : ℝ) (i : ℕ) :
    spectralTransform T (fun t ↦ usefulSignal t + detNoiseSignal σ t) i =
      sinSpectralFormula T (10 * Real.pi) i + detNoiseSpectralFormula T σ i := by
  have hu : IntervalIntegrable usefulSignal volume 0 T :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hv : IntervalIntegrable (detNoiseSignal σ) volume 0 T := by
    have hcont : Continuous (detNoiseSignal σ) := by
      change Continuous fun t ↦ σ * (Real.sin (78 * Real.pi * t) +
        Real.cos (95 * Real.pi * t) + Real.sin (112 * Real.pi * t))
      fun_prop
    exact hcont.intervalIntegrable _ _
  have hsum : (fun t ↦ usefulSignal t + detNoiseSignal σ t) =
      usefulSignal + detNoiseSignal σ := rfl
  rw [hsum, spectralTransform_add hu hv, spectralTransform_detNoiseSignal hT]
  have hu_spec : spectralTransform T usefulSignal i = sinSpectralFormula T (10 * Real.pi) i :=
    spectralTransform_sin hT (by positivity) i
  rw [hu_spec]

/-- Phase delay $\tau_\varphi = -\arg H(i\omega) / \omega$ of a frequency response $H(\omega)$
(Section 5, line 577). -/
noncomputable def phaseDelay (H : ℝ → ℂ) (ω : ℝ) : ℝ :=
  -(H ω).arg / ω

theorem phaseDelay_def (H : ℝ → ℂ) (ω : ℝ) :
    phaseDelay H ω = -(H ω).arg / ω := by
  rw [phaseDelay]

/-- Group delay $\tau_g = -\frac{d \arg H(i\omega)}{d\omega}$ of a continuous unwrapped phase
response (Section 5, line 620). -/
noncomputable def groupDelay (phase : ℝ → ℝ) (ω : ℝ) : ℝ :=
  -deriv phase ω

theorem groupDelay_def (phase : ℝ → ℝ) (ω : ℝ) :
    groupDelay phase ω = -deriv phase ω := by
  rw [groupDelay]

private lemma arg_exp_neg_mul_I {τ ω : ℝ} (hband : |τ * ω| < Real.pi) :
    (Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ))).arg = -(τ * ω) := by
  have hrew : -Complex.I * (τ : ℂ) * (ω : ℂ) = ((-(τ * ω) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.arg_exp_mul_I]
  have habs := abs_lt.mp hband
  refine toIocMod_eq_self Real.two_pi_pos |>.mpr ?_
  constructor <;> linarith [Real.pi_pos]

/-- On a pure time delay $H(\omega) = e^{-i \tau \omega}$ in the principal branch $|\tau\omega| <
\pi$ ($\omega \neq 0$), the phase delay equals $\tau$. -/
theorem phaseDelay_exp_neg_mul_I {τ ω : ℝ} (hω : ω ≠ 0) (hband : |τ * ω| < Real.pi) :
    phaseDelay (fun ω' : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (ω' : ℂ))) ω = τ := by
  rw [phaseDelay_def, arg_exp_neg_mul_I hband]
  field_simp [hω]

/-- On a pure time delay $H(\omega) = e^{-i \tau \omega}$ in the principal branch $|\tau\omega| <
\pi$, the group delay equals $\tau$. -/
theorem groupDelay_arg_exp_neg_mul_I {τ ω : ℝ} (hband : |τ * ω| < Real.pi) :
    groupDelay (fun ω' : ℝ ↦ (Complex.exp (-Complex.I * (τ : ℂ) * (ω' : ℂ))).arg) ω = τ := by
  rw [groupDelay_def]
  have hopen : IsOpen {ω' : ℝ | |τ * ω'| < Real.pi} :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
  have hev : (fun ω' : ℝ ↦ (Complex.exp (-Complex.I * (τ : ℂ) * (ω' : ℂ))).arg) =ᶠ[nhds ω]
      fun ω' : ℝ ↦ -(τ * ω') := by
    filter_upwards [hopen.mem_nhds hband] with ω' hω'
    exact arg_exp_neg_mul_I hω'
  have hderiv : HasDerivAt (fun ω' : ℝ ↦ -(τ * ω')) (-τ) ω := by
    convert ((hasDerivAt_id ω).const_mul τ).neg using 1
    · ext x; simp
    · ring
  rw [hev.deriv_eq, hderiv.deriv, neg_neg]

/-! ### 4. Truncated $L_2(\mathbb{T}^*)$ error norms and Parseval identities (lines 580--616) -/

/-- Squared $L_2(\mathbb{T}^*)$ error $\mathcal{E}^2 = \int_0^{T - \tau} (f(t) - g(t))^2\,dt$
on $\mathbb{T}^* = [0, T - \tau]$ (Section 5, lines 581 and 599). -/
noncomputable def intervalErrorSq (T τ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(T - τ), (f t - g t) ^ 2

theorem intervalErrorSq_def (T τ : ℝ) (f g : ℝ → ℝ) :
    intervalErrorSq T τ f g = ∫ t in (0 : ℝ)..(T - τ), (f t - g t) ^ 2 := by
  rw [intervalErrorSq]

/-- $L_2(\mathbb{T}^*)$ error $\mathcal{E} = \sqrt{\mathcal{E}^2}$ on $\mathbb{T}^* = [0, T - \tau]$
(Section 5, lines 581 and 607). -/
noncomputable def intervalError (T τ : ℝ) (f g : ℝ → ℝ) : ℝ :=
  Real.sqrt (intervalErrorSq T τ f g)

theorem intervalError_def (T τ : ℝ) (f g : ℝ → ℝ) :
    intervalError T τ f g = Real.sqrt (intervalErrorSq T τ f g) := by
  rw [intervalError]

theorem intervalErrorSq_nonneg {T τ : ℝ} (hτ : τ ≤ T) (f g : ℝ → ℝ) :
    0 ≤ intervalErrorSq T τ f g := by
  rw [intervalErrorSq_def]
  exact intervalIntegral.integral_nonneg (sub_nonneg.mpr hτ) fun t _ ↦ sq_nonneg _

theorem intervalError_sq {T τ : ℝ} (hτ : τ ≤ T) (f g : ℝ → ℝ) :
    intervalError T τ f g ^ 2 = intervalErrorSq T τ f g := by
  rw [intervalError_def, Real.sq_sqrt (intervalErrorSq_nonneg hτ f g)]

/-- Equivalence between the truncated integral on $[0, T - \tau]$ and the indicator-weighted
integral on $[0, T]$ for $0 \le \tau \le T$ (Section 5, lines 581 and 599). -/
theorem intervalErrorSq_eq_integral_indicator {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (f g : ℝ → ℝ) :
    intervalErrorSq T τ f g =
      ∫ t in (0 : ℝ)..T, Set.indicator (Set.Icc 0 (T - τ)) 1 t * (f t - g t) ^ 2 := by
  have hT0 : 0 ≤ T := le_trans hτ0 hτT
  have hsub : 0 ≤ T - τ := sub_nonneg.mpr hτT
  have hleT : T - τ ≤ T := sub_le_self T hτ0
  rw [intervalErrorSq_def, intervalIntegral.integral_of_le hsub,
    intervalIntegral.integral_of_le hT0]
  have hpt : (fun t : ℝ ↦ Set.indicator (Set.Icc 0 (T - τ)) 1 t * (f t - g t) ^ 2) =
      Set.indicator (Set.Icc 0 (T - τ)) (fun t : ℝ ↦ (f t - g t) ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc 0 (T - τ) <;> simp [ht]
  rw [hpt, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have hinter : Set.Icc 0 (T - τ) ∩ Set.Ioc 0 T = Set.Ioc 0 (T - τ) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨le_of_lt h.1, h.2⟩, ⟨h.1, le_trans h.2 hleT⟩⟩⟩
  rw [hinter]

/-- Multiplication by the indicator $\chi_{[0, T - \tau]}$ as a bounded operator on `L2Signal T`. -/
noncomputable def truncIndicatorLp (T τ : ℝ) (δ : L2Signal T) : L2Signal T :=
  ((Lp.memLp δ).indicator measurableSet_Icc.nullMeasurableSet).toLp
    (Set.indicator (Set.Icc 0 (T - τ)) (⇑δ))

theorem coeFn_truncIndicatorLp (T τ : ℝ) (δ : L2Signal T) :
    ⇑(truncIndicatorLp T τ δ) =ᵐ[intervalMeasure T]
      Set.indicator (Set.Icc 0 (T - τ)) (⇑δ) :=
  MemLp.coeFn_toLp _

/-- Multiplication by $\chi_{[0, T - \tau]}$ is an idempotent projection on `L2Signal T`. -/
theorem truncIndicatorLp_idem (T τ : ℝ) (δ : L2Signal T) :
    truncIndicatorLp T τ (truncIndicatorLp T τ δ) = truncIndicatorLp T τ δ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_truncIndicatorLp T τ (truncIndicatorLp T τ δ),
    coeFn_truncIndicatorLp T τ δ] with t ht1 ht2
  by_cases hmem : t ∈ Set.Icc 0 (T - τ)
  · simp [ht1, ht2, hmem]
  · rw [ht1, ht2, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

/-- Self-adjointness / projection inner product identity $\langle M_\chi \delta_1, \delta_2 \rangle
= \langle M_\chi \delta_1, M_\chi \delta_2 \rangle$ in `L2Signal T` (Section 5, line 607). -/
theorem inner_truncIndicatorLp_left (T τ : ℝ) (δ₁ δ₂ : L2Signal T) :
    @inner ℝ (L2Signal T) _ (truncIndicatorLp T τ δ₁) δ₂ =
      @inner ℝ (L2Signal T) _ (truncIndicatorLp T τ δ₁) (truncIndicatorLp T τ δ₂) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_truncIndicatorLp T τ δ₁, coeFn_truncIndicatorLp T τ δ₂] with t ht1 ht2
  rw [ht1, ht2]
  by_cases hmem : t ∈ Set.Icc 0 (T - τ) <;> simp [hmem]

/-- Inner product identity $\langle \delta, M_\chi \delta \rangle = \|M_\chi \delta\|^2$
(Section 5, lines 601 and 607). -/
theorem inner_truncIndicatorLp_self (T τ : ℝ) (δ : L2Signal T) :
    @inner ℝ (L2Signal T) _ δ (truncIndicatorLp T τ δ) = ‖truncIndicatorLp T τ δ‖ ^ 2 := by
  rw [real_inner_comm, inner_truncIndicatorLp_left, real_inner_self_eq_norm_sq]

/-- Exact equality $\|M_\chi \delta\|_{L_2(\mathbb{T})}^2 = \int_0^{T - \tau} \delta(t)^2\,dt$
for $0 \le \tau \le T$ (Section 5, lines 581 and 599). -/
theorem norm_truncIndicatorLp_sq {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (δ : L2Signal T) :
    ‖truncIndicatorLp T τ δ‖ ^ 2 = intervalErrorSq T τ (⇑δ) 0 := by
  have hT0 : 0 ≤ T := le_trans hτ0 hτT
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hint1 : ∫ t : ℝ, ‖(truncIndicatorLp T τ δ) t‖ ^ 2 ∂intervalMeasure T =
      ∫ t : ℝ, Set.indicator (Set.Icc 0 (T - τ)) 1 t * (δ t - (0 : ℝ → ℝ) t) ^ 2
        ∂intervalMeasure T := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_truncIndicatorLp T τ δ] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_zero]
    by_cases hmem : t ∈ Set.Icc 0 (T - τ) <;> simp [hmem]
  have hint2 : ∫ t : ℝ, Set.indicator (Set.Icc 0 (T - τ)) 1 t * (δ t - (0 : ℝ → ℝ) t) ^ 2
        ∂intervalMeasure T =
      ∫ t in (0 : ℝ)..T, Set.indicator (Set.Icc 0 (T - τ)) 1 t * (δ t - (0 : ℝ → ℝ) t) ^ 2 :=
    (congrArg (fun μ ↦
      ∫ t : ℝ, Set.indicator (Set.Icc 0 (T - τ)) 1 t * (δ t - (0 : ℝ → ℝ) t) ^ 2 ∂μ)
      (intervalMeasure_eq_Ioc T)).trans (intervalIntegral.integral_of_le hT0).symm
  rw [hint1, hint2, ← intervalErrorSq_eq_integral_indicator hτ0 hτT (⇑δ) 0]

/-- Spectral proportional action $\Delta^* = A \Delta$ for the truncation indicator gain
$a(t) = \chi_{[0, T - \tau]}(t)$ on `L2Signal T` (Section 5, line 605). -/
theorem hasSum_propBlockIndicator_mul_spectralTransform {T : ℝ} (hT : 0 < T) (τ : ℝ)
    (δ : L2Signal T) (i : ℕ) :
    HasSum
      (fun j : ℕ ↦
        propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
          spectralTransform T (⇑δ) j)
      (spectralTransform T (⇑(truncIndicatorLp T τ δ)) i) := by
  have hmeas : AEStronglyMeasurable (Set.indicator (Set.Icc 0 (T - τ)) (1 : ℝ → ℝ))
      (intervalMeasure T) :=
    (continuous_const : Continuous (1 : ℝ → ℝ)).aestronglyMeasurable.indicator measurableSet_Icc
  have hbdd : ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      |Set.indicator (Set.Icc 0 (T - τ)) (1 : ℝ → ℝ) t| ≤ C := by
    refine ⟨1, fun t _ ↦ ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (T - τ) <;> simp [ht]
  have hs := hasSum_propBlockEntry_mul_spectralTransform hT hmeas hbdd δ i
  have heq : spectralTransform T
      (fun t ↦ Set.indicator (Set.Icc 0 (T - τ)) (1 : ℝ → ℝ) t * δ t) i =
      spectralTransform T (⇑(truncIndicatorLp T τ δ)) i := by
    rw [spectralTransform_apply, spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [coeFn_truncIndicatorLp T τ δ] with t ht
    rw [ht]
    by_cases hmem : t ∈ Set.Icc (0 : ℝ) (T - τ) <;> simp [hmem]
  rwa [heq] at hs

/-- Parseval inner product expansion $\sum_{i=0}^\infty \Delta_i \Delta^*_i =
\int_0^{T - \tau} \delta(t)^2\,dt$ for $\delta \in L_2(\mathbb{T})$ and $\delta^* = M_\chi
\delta$ (Section 5, lines 601--607). -/
theorem tsum_spectralTransform_mul_truncIndicatorLp {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (δ : L2Signal T) :
    (∑' i : ℕ,
      spectralTransform T (⇑δ) i * spectralTransform T (⇑(truncIndicatorLp T τ δ)) i) =
      intervalErrorSq T τ (⇑δ) 0 := by
  rw [(hasSum_spectralTransform_mul hT δ (truncIndicatorLp T τ δ)).tsum_eq,
    ← inner_L2Signal_eq_integral hT.le, inner_truncIndicatorLp_self,
    norm_truncIndicatorLp_sq hτ0 hτT δ]

/-- Parseval squared-norm expansion $\sum_{i=0}^\infty (\Delta^*_i)^2 =
\int_0^{T - \tau} \delta(t)^2\,dt$ (Section 5, line 607). -/
theorem tsum_spectralTransform_truncIndicatorLp_sq {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (δ : L2Signal T) :
    (∑' i : ℕ, (spectralTransform T (⇑(truncIndicatorLp T τ δ)) i) ^ 2) =
      intervalErrorSq T τ (⇑δ) 0 := by
  rw [tsum_spectralTransform_sq hT (truncIndicatorLp T τ δ), norm_truncIndicatorLp_sq hτ0 hτT δ]

/-- Spectral quadratic identity $\mathcal{E}^2 = (\Delta^*)^\top A \Delta$ for $a(t) =
\chi_{[0, T - \tau]}(t)$ (Section 5, line 607). -/
theorem tsum_truncIndicatorLp_mul_propBlock_eq_intervalErrorSq {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (δ : L2Signal T) :
    (∑' i : ℕ,
      spectralTransform T (⇑(truncIndicatorLp T τ δ)) i *
        (∑' j : ℕ,
          propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
            spectralTransform T (⇑δ) j)) =
      intervalErrorSq T τ (⇑δ) 0 := by
  have hrow : ∀ i : ℕ,
      (∑' j : ℕ,
        propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
          spectralTransform T (⇑δ) j) =
        spectralTransform T (⇑(truncIndicatorLp T τ δ)) i :=
    fun i ↦ (hasSum_propBlockIndicator_mul_spectralTransform hT τ δ i).tsum_eq
  simp_rw [hrow, ← sq]
  exact tsum_spectralTransform_truncIndicatorLp_sq hT hτ0 hτT δ

/-- Spectral quadratic identity $\mathcal{E}^2 = \Delta^\top A \Delta$ for $a(t) =
\chi_{[0, T - \tau]}(t)$ (Section 5, line 607). -/
theorem tsum_spectralTransform_mul_propBlock_eq_intervalErrorSq {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (δ : L2Signal T) :
    (∑' i : ℕ,
      spectralTransform T (⇑δ) i *
        (∑' j : ℕ,
          propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
            spectralTransform T (⇑δ) j)) =
      intervalErrorSq T τ (⇑δ) 0 := by
  have hrow : ∀ i : ℕ,
      (∑' j : ℕ,
        propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
          spectralTransform T (⇑δ) j) =
        spectralTransform T (⇑(truncIndicatorLp T τ δ)) i :=
    fun i ↦ (hasSum_propBlockIndicator_mul_spectralTransform hT τ δ i).tsum_eq
  simp_rw [hrow]
  exact tsum_spectralTransform_mul_truncIndicatorLp hT hτ0 hτT δ

/-- Spectral quadratic error formula $\mathcal{E}^2 = (X^* - U)^\top A (X^* - U)$ for
$x^*, u \in L_2(\mathbb{T})$ and $a(t) = \chi_{[0, T - \tau]}(t)$ (Section 5, line 607). -/
theorem tsum_sub_mul_propBlock_eq_intervalErrorSq {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (xStar u : L2Signal T) :
    (∑' i : ℕ,
      (spectralTransform T (⇑xStar) i - spectralTransform T (⇑u) i) *
        (∑' j : ℕ,
          propBlockEntry T (Set.indicator (Set.Icc 0 (T - τ)) 1) i j *
            (spectralTransform T (⇑xStar) j - spectralTransform T (⇑u) j))) =
      intervalErrorSq T τ (⇑xStar) (⇑u) := by
  have hsub_spec : ∀ k : ℕ,
      spectralTransform T (⇑xStar) k - spectralTransform T (⇑u) k =
        spectralTransform T (⇑(xStar - u)) k := by
    intro k
    have : IsFiniteMeasure (intervalMeasure T) := by
      rw [intervalMeasure_def]
      exact isFiniteMeasure_restrict.mpr (by simp)
    have hu : IntervalIntegrable (⇑u) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
        ← intervalMeasure_eq_Ioc]
      exact (Lp.memLp u).integrable one_le_two
    have hx : IntervalIntegrable (⇑xStar) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn,
        ← intervalMeasure_eq_Ioc]
      exact (Lp.memLp xStar).integrable one_le_two
    have hdiff : spectralTransform T (⇑(xStar - u)) k =
        spectralTransform T (⇑xStar - ⇑u) k := by
      rw [spectralTransform_apply, spectralTransform_apply]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [Lp.coeFn_sub xStar u] with t ht
      rw [ht, Pi.sub_apply]
    rw [hdiff, spectralTransform_sub hx hu]
  simp_rw [hsub_spec]
  rw [tsum_spectralTransform_mul_propBlock_eq_intervalErrorSq hT hτ0 hτT (xStar - u),
    intervalErrorSq_eq_integral_indicator hτ0 hτT (⇑(xStar - u)) 0,
    intervalErrorSq_eq_integral_indicator hτ0 hτT (⇑xStar) (⇑u)]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
  filter_upwards [Lp.coeFn_sub xStar u] with t ht
  rw [ht, Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- Explicit finite-section cosine truncation $\sum_{i=0}^{L-1} F_i q(i, \cdot)$ for $L = n + 1$
expressed via `HilbertBasis.finiteProjection` (Section 5, line 626). -/
theorem finiteProjection_L2Signal_eq {T : ℝ} (hT : 0 < T) (n : ℕ) (f : L2Signal T) :
    (intervalCosineBasis hT).finiteProjection n f =
      ∑ i : Fin (n + 1), spectralTransform T (⇑f) i • cosineBasisLp T i := by
  rw [HilbertBasis.finiteProjection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalCosineBasis_repr_apply hT f i, intervalCosineBasis_apply hT i]

/-- $L_2(\mathbb{T})$ convergence of the truncated cosine expansions $\sum_{i=0}^{n} F_i
q(i, \cdot) \to f$ as $n \to \infty$ (Section 5, line 626). -/
theorem tendsto_finiteProjection_L2Signal {T : ℝ} (hT : 0 < T) (f : L2Signal T) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ i : Fin (n + 1), spectralTransform T (⇑f) i • cosineBasisLp T i)
      Filter.atTop (nhds f) := by
  have htend := (intervalCosineBasis hT).tendsto_finiteProjection f
  simpa only [finiteProjection_L2Signal_eq hT] using htend

/-- Contraction bound $\|M_\chi v\|_{L_2(\mathbb{T})} \le \|v\|_{L_2(\mathbb{T})}$. -/
theorem norm_truncIndicatorLp_le (T τ : ℝ) (v : L2Signal T) :
    ‖truncIndicatorLp T τ v‖ ≤ ‖v‖ := by
  have hae : ∀ᵐ t ∂intervalMeasure T, ‖(truncIndicatorLp T τ v) t‖ ≤ ‖v t‖ := by
    filter_upwards [coeFn_truncIndicatorLp T τ v] with t ht
    rw [ht]
    by_cases hmem : t ∈ Set.Icc 0 (T - τ)
    · simp [hmem]
    · simp [hmem]
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)

/-- A priori squared error bound $\mathcal{E}_0^2 = \int_0^{T - \tau} v(t)^2\,dt \le
\int_0^T v(t)^2\,dt$ for $0 \le \tau \le T$ (Section 5, lines 611 and 637--641). -/
theorem intervalErrorSq_zero_le_integral_sq {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {v : ℝ → ℝ} (hv : IntervalIntegrable (fun t ↦ v t ^ 2) volume 0 T) :
    intervalErrorSq T τ v 0 ≤ ∫ t in (0 : ℝ)..T, v t ^ 2 := by
  have hsub : 0 ≤ T - τ := sub_nonneg.mpr hτT
  have hleT : T - τ ≤ T := sub_le_self T hτ0
  rw [intervalErrorSq_def]
  have hpt : (fun t : ℝ ↦ (v t - (0 : ℝ → ℝ) t) ^ 2) = fun t : ℝ ↦ v t ^ 2 := by
    ext t; simp
  rw [hpt]
  exact intervalIntegral.integral_mono_interval le_rfl hsub hleT
    (Filter.Eventually.of_forall fun t ↦ sq_nonneg (v t)) hv

/-- A priori error bound $\mathcal{E}_0 \le \sqrt{\int_0^T v(t)^2\,dt}$ for $0 \le \tau \le T$
(Section 5, lines 611 and 637--641). -/
theorem intervalError_zero_le_sqrt_integral_sq {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {v : ℝ → ℝ} (hv : IntervalIntegrable (fun t ↦ v t ^ 2) volume 0 T) :
    intervalError T τ v 0 ≤ Real.sqrt (∫ t in (0 : ℝ)..T, v t ^ 2) := by
  rw [intervalError_def]
  exact Real.sqrt_le_sqrt (intervalErrorSq_zero_le_integral_sq hτ0 hτT hv)

/-! ### 5. Monte Carlo sample mean and standard deviation estimators (lines 752--761) -/

/-- Empirical sample mean $\bar{\mathcal{E}} = \frac{1}{M} \sum_{j=0}^{M-1} \mathcal{E}_j$
over $M$ realizations, realized via `ProbabilityTheory.sampleMean` (Section 5, lines 753 and 760).
-/
noncomputable def sampleMean (xs : ℕ → ℝ) (M : ℕ) : ℝ :=
  ProbabilityTheory.sampleMean (fun j : Fin M ↦ xs j)

theorem sampleMean_def (xs : ℕ → ℝ) (M : ℕ) :
    sampleMean xs M = (∑ j ∈ Finset.range M, xs j) / (M : ℝ) := by
  rw [sampleMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range]

/-- Identification of `sampleMean` with `ProbabilityTheory.mcSampleMean`. -/
theorem sampleMean_eq_mcSampleMean (xs : ℕ → ℝ) (M : ℕ) :
    sampleMean xs M = ProbabilityTheory.mcSampleMean M xs := by
  rw [sampleMean_def, ProbabilityTheory.mcSampleMean_apply, div_eq_inv_mul]

/-- Biased empirical sample standard deviation
$\sigma_{\mathcal{E}} = \sqrt{\frac{1}{M} \sum_{j=0}^{M-1} (\mathcal{E}_j - \bar{\mathcal{E}})^2}$,
realized via `ProbabilityTheory.sampleStdDev` (Section 5, lines 753 and 760). -/
noncomputable def sampleStdDev (xs : ℕ → ℝ) (M : ℕ) : ℝ :=
  ProbabilityTheory.sampleStdDev (fun j : Fin M ↦ xs j)

theorem sampleStdDev_def (xs : ℕ → ℝ) (M : ℕ) :
    sampleStdDev xs M =
      Real.sqrt ((∑ j ∈ Finset.range M, (xs j - sampleMean xs M) ^ 2) / (M : ℝ)) := by
  rw [sampleStdDev, ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin, sampleMean,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ (xs j - ProbabilityTheory.sampleMean fun k : Fin M ↦ xs ↑k) ^ 2)]

theorem sampleStdDev_nonneg (xs : ℕ → ℝ) (M : ℕ) : 0 ≤ sampleStdDev xs M :=
  ProbabilityTheory.sampleStdDev_nonneg _

theorem sampleMean_add (xs ys : ℕ → ℝ) (M : ℕ) :
    sampleMean (fun j ↦ xs j + ys j) M = sampleMean xs M + sampleMean ys M := by
  simpa only [sampleMean_eq_mcSampleMean] using ProbabilityTheory.mcSampleMean_add M xs ys

theorem sampleMean_const_mul (c : ℝ) (xs : ℕ → ℝ) (M : ℕ) :
    sampleMean (fun j ↦ c * xs j) M = c * sampleMean xs M :=
  ProbabilityTheory.sampleMean_const_mul c _

theorem sampleMean_const (c : ℝ) {M : ℕ} (hM : 0 < M) :
    sampleMean (fun _ ↦ c) M = c := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact ProbabilityTheory.sampleMean_const c

theorem sampleMean_add_const (xs : ℕ → ℝ) (c : ℝ) {M : ℕ} (hM : 0 < M) :
    sampleMean (fun j ↦ xs j + c) M = sampleMean xs M + c := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact ProbabilityTheory.sampleMean_add_const _ c

/-- Shift invariance of the sample standard deviation under adding a constant offset to every
sample realization. -/
theorem sampleStdDev_add_const (xs : ℕ → ℝ) (c : ℝ) (M : ℕ) :
    sampleStdDev (fun j ↦ xs j + c) M = sampleStdDev xs M :=
  ProbabilityTheory.sampleStdDev_add_const _ c

/-- Positive homogeneity $\sigma(c \cdot x) = |c| \sigma(x)$ of the sample standard deviation. -/
theorem sampleStdDev_const_mul (c : ℝ) (xs : ℕ → ℝ) (M : ℕ) :
    sampleStdDev (fun j ↦ c * xs j) M = |c| * sampleStdDev xs M :=
  ProbabilityTheory.sampleStdDev_const_mul c _

theorem le_sampleMean_of_forall_le {a : ℝ} {xs : ℕ → ℝ} {M : ℕ} (hM : 0 < M)
    (h : ∀ j < M, a ≤ xs j) : a ≤ sampleMean xs M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [sampleMean_def, le_div_iff₀ hMpos]
  calc
    a * (M : ℝ) = ∑ _j ∈ Finset.range M, a := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.range M, xs j :=
      Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj)

theorem sampleMean_le_of_forall_le {b : ℝ} {xs : ℕ → ℝ} {M : ℕ} (hM : 0 < M)
    (h : ∀ j < M, xs j ≤ b) : sampleMean xs M ≤ b := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [sampleMean_def, div_le_iff₀ hMpos]
  calc
    ∑ j ∈ Finset.range M, xs j ≤ ∑ _j ∈ Finset.range M, b :=
      Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj)
    _ = b * (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-! ### 6. Compiled-source discrepancy counterexamples (lines 217 vs. 239--240, and line 603) -/

/-- Evaluation of the proportional block entry $A_{00}$ for $a(t) = \chi_{[0, 1 - 1/4]}(t)$ on
$T = 1$: $A_{00} = 3/4$ (Section 3, line 217). -/
theorem propBlockEntry_indicator_one_quarter_zero_zero :
    propBlockEntry 1 (Set.indicator (Set.Icc 0 (1 - (1 / 4 : ℝ))) 1) 0 0 = 3 / 4 := by
  rw [propBlockEntry_def]
  have hpt : (fun t : ℝ ↦
      Set.indicator (Set.Icc 0 (1 - (1 / 4 : ℝ))) 1 t *
        cosineBasisFun 1 0 t * cosineBasisFun 1 0 t) =
      Set.indicator (Set.Icc 0 (3 / 4 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext t
    have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [hsub, cosineBasisFun_zero]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (3 / 4) <;> simp [ht]
  rw [hpt, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have hinter : Set.Icc (0 : ℝ) (3 / 4) ∩ Set.Ioc 0 1 = Set.Ioc (0 : ℝ) (3 / 4) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨le_of_lt h.1, h.2⟩, ⟨h.1, by linarith⟩⟩⟩
  rw [hinter, MeasureTheory.integral_const, smul_eq_mul, mul_one]
  simp
  norm_num

/-- Evaluation of the printed closed-form formula on lines 239--240 at $T = 1, \tau = 1/4, i = 0,
$j = 0$: it yields $1/4$ (corresponding to $\chi_{[0, \tau]}$ rather than $\chi_{[0, T - \tau]}$).
-/
theorem propBlockIndicatorFormula_one_quarter_zero_zero :
    propBlockIndicatorFormula 1 (1 / 4) 0 0 = 1 / 4 := by
  rw [propBlockIndicatorFormula_def]
  norm_num

/-- **Erratum 1 counterexample (lines 217 vs. 239--240)**: at $T = 1$, $\tau = 1/4$, $i = j = 0$,
the proportional block entry for $a(t) = \chi_{[0, T - \tau]}(t)$ equals $3/4$, whereas the formula
printed on lines 239--240 evaluates to $1/4$ ($3/4 \neq 1/4$). -/
theorem erratum_propBlockIndicator_counterexample :
    propBlockEntry 1 (Set.indicator (Set.Icc 0 (1 - (1 / 4 : ℝ))) 1) 0 0 ≠
      propBlockIndicatorFormula 1 (1 / 4) 0 0 := by
  rw [propBlockEntry_indicator_one_quarter_zero_zero,
    propBlockIndicatorFormula_one_quarter_zero_zero]
  norm_num

/-- Evaluation of $\Delta_0 = \mathbb{S}[x^* - u]_0 = 0$ when $x^* = u$ on $T = 1$ (Section 5,
line 601). -/
theorem spectralTransform_zero_diff_at_zero :
    spectralTransform 1 (fun t ↦ usefulSignal t - usefulSignal t) 0 = 0 := by
  rw [spectralTransform_def]
  simp

/-- Evaluation of $(X^* - G)_0 = \mathbb{S}[u]_0 - \mathbb{S}[u + 1]_0 = -1$ at $T = 1$,
$u(t) = \sin(10 \pi t)$, $v(t) = 1$, $x^* = u$, $g = u + v$ (Section 5, line 603). -/
theorem spectralTransform_sub_noisy_at_zero :
    spectralTransform 1 usefulSignal 0 -
      spectralTransform 1 (fun t ↦ usefulSignal t + 1) 0 = -1 := by
  have hu : IntervalIntegrable usefulSignal volume 0 1 :=
    (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _
  have hv : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hsum : (fun t : ℝ ↦ usefulSignal t + 1) = usefulSignal + fun _ : ℝ ↦ (1 : ℝ) := rfl
  rw [hsum, spectralTransform_add hu hv]
  have h1 : spectralTransform 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 1 := by
    rw [spectralTransform_def]
    simp
  linarith

/-- **Erratum 2 counterexample (line 603)**: for $T = 1$, $u(t) = \sin(10 \pi t)$, $v(t) = 1$,
$g = u + v$, and $x^* = u$, the true error spectrum $\Delta = \mathbb{S}[x^* - u]$ has
$\Delta_0 = 0$, whereas the printed expression $X^* - G$ has $(X^* - G)_0 = -1$ ($0 \neq -1$). -/
theorem erratum_deltaSpectrum_counterexample :
    spectralTransform 1 (fun t ↦ usefulSignal t - usefulSignal t) 0 ≠
      spectralTransform 1 usefulSignal 0 -
        spectralTransform 1 (fun t ↦ usefulSignal t + 1) 0 := by
  rw [spectralTransform_zero_diff_at_zero, spectralTransform_sub_noisy_at_zero]
  norm_num

end Papers.arxiv_2508_07206
