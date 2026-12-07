module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eray Can Elumar, Cem Tekin, Osman Yagan,
   "Cost-aware LLM-based Online Dataset Annotation", arXiv:2505.15101 (v2),
   https://arxiv.org/abs/2505.15101v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta Shape Parameter Estimation and Bayesian Beta-Mixture Posterior

This module formalizes the statistical estimation and Bayesian posterior inference procedures for
Beta distributions developed in `arXiv:2505.15101v2`, verified under standard Lean axioms:

1. **Maximum-Likelihood Score Equations**: Defines the finite-sample Beta log-likelihood
   `betaLogLikelihood`, equates it to the sum of log-densities of `ProbabilityTheory.betaPDFReal`
   on `(0, 1)`, computes the partial derivatives of `Real.log (ProbabilityTheory.beta α β)` and
   `betaLogLikelihood` via the real digamma function `Real.digamma`, and derives the coupled
   first-order digamma optimality system at any interior local maximum.
2. **Method-of-Moments Estimation**: Reuses `ProbabilityTheory.finsetSampleMean` and defines
   `sampleVariance`, `momPrecision`, `momAlpha`, and `momBeta`, connects `ProbabilityTheory.HasLaw`
   random variables to the exact Beta mean and variance, proves positivity and **uniqueness** of
   the method-of-moments shape parameters `(momAlpha m v, momBeta m v)` over `(0, ∞) × (0, ∞)`,
   establishes population parameter recovery, and proves sample feasibility (`0 < m < 1` and
   `0 < v < m (1 - m)`) for every finite sample in `(0, 1)` taking at least two distinct values.
3. **Bayesian Beta-Mixture Posterior**: Defines the two-component Beta-mixture posterior estimator
   `betaMixturePosterior`, proves strict denominator positivity and `[0, 1]` range bounds on
   `(0, 1)`, and establishes the exact measure-theoretic Bayes / Radon–Nikodym identity against
   the marginal Beta-mixture law.

## Main declarations

* `Papers.arxiv_2505_15101.betaLogLikelihood` — finite-sample Beta log-likelihood objective.
* `Papers.arxiv_2505_15101.betaLogLikelihood_eq_sum_log_betaPDFReal` — agreement with the sum of
  logarithms of `ProbabilityTheory.betaPDFReal` on `(0, 1)`.
* `Papers.arxiv_2505_15101.hasDerivAt_log_beta_left` and
  `Papers.arxiv_2505_15101.hasDerivAt_log_beta_right` — partial derivatives of the log-Beta
  function in terms of `Real.digamma`.
* `Papers.arxiv_2505_15101.hasDerivAt_betaLogLikelihood_alpha`,
  `Papers.arxiv_2505_15101.hasDerivAt_betaLogLikelihood_beta`, and
  `Papers.arxiv_2505_15101.betaLogLikelihood_score_eq_zero_of_isLocalMax` — partial score
  derivatives and stationary MLE equations on `(0, 1)` samples.
* `Papers.arxiv_2505_15101.sampleVariance`, `Papers.arxiv_2505_15101.momPrecision`,
  `Papers.arxiv_2505_15101.momAlpha`, and `Papers.arxiv_2505_15101.momBeta` — empirical
  variance (over `ProbabilityTheory.finsetSampleMean`) and method-of-moments Beta estimators.
* `Papers.arxiv_2505_15101.prop_method_moments`,
  `Papers.arxiv_2505_15101.prop_method_moments_population`, and
  `Papers.arxiv_2505_15101.prop_method_moments_of_samples` — unique moment-matching Beta shape
  parameters, population recovery, and finite-sample validity.
* `Papers.arxiv_2505_15101.betaMixturePosterior` and
  `Papers.arxiv_2505_15101.integral_betaMixturePosterior_eq_joint` — Bayesian posterior
  correctness estimator and its exact Bayes' rule set-integral identity.

## Source correspondence

* `arxiv.tex`, `arXiv:2505.15101v2`:
  - Section `sec:alg` (Bayesian Estimation of Label Correctness): `betaMixturePosterior`,
    `betaMixtureDenom_pos`, `betaMixturePosterior_mem_Icc`,
    `integral_betaMixturePosterior_eq_joint`.
  - Appendix `append:beta_updates`, equation `ch4:eq:update_est1`: `betaLogLikelihood`,
    `betaLogLikelihood_eq_sum_log_betaPDFReal`, `hasDerivAt_betaLogLikelihood_alpha`,
    `hasDerivAt_betaLogLikelihood_beta`, `betaLogLikelihood_score_eq_zero_of_isLocalMax`.
  - Appendix `append:beta_updates`, Proposition `app:prop_method_moments` and equation
    `eq:update_est2`: `sampleVariance`, `momPrecision`, `momAlpha`, `momBeta`, `beta_mean_eq`,
    `beta_variance_eq`, `prop_method_moments`, `prop_method_moments_population`,
    `finsetSampleMean_mem_Ioo`, `sampleVariance_pos_and_lt`, `prop_method_moments_of_samples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15101

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Internal kernel bridges for `ProbabilityTheory.beta` and `ProbabilityTheory.betaPDFReal` -/

private lemma beta_eq_gamma_div (α β : ℝ) :
    ProbabilityTheory.beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rfl

private lemma betaPDFReal_eq_ite (α β x : ℝ) :
    ProbabilityTheory.betaPDFReal α β x =
      if 0 < x ∧ x < 1 then (1 / ProbabilityTheory.beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1)
      else 0 := by
  rfl

private lemma betaPDFReal_of_mem_Ioo {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal α β x =
      (1 / ProbabilityTheory.beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  rw [betaPDFReal_eq_ite, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1, hx.2⟩).elim]

private lemma betaPDFReal_of_not_mem_Ioo {α β x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal α β x = 0 := by
  rw [betaPDFReal_eq_ite, ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1, h.2⟩).elim]

private lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-! ### 1. Beta Log-Likelihood and Maximum-Likelihood Score Equations -/

/-- Finite-sample log-likelihood of observations `q` indexed by `s` under a Beta distribution with
shape parameters `α` and `β`. -/
noncomputable def betaLogLikelihood {ι : Type*} (s : Finset ι) (q : ι → ℝ) (α β : ℝ) : ℝ :=
  (α - 1) * (∑ k ∈ s, Real.log (q k)) + (β - 1) * (∑ k ∈ s, Real.log (1 - q k)) -
    (s.card : ℝ) * Real.log (ProbabilityTheory.beta α β)

theorem betaLogLikelihood_def {ι : Type*} (s : Finset ι) (q : ι → ℝ) (α β : ℝ) :
    betaLogLikelihood s q α β =
      (α - 1) * (∑ k ∈ s, Real.log (q k)) + (β - 1) * (∑ k ∈ s, Real.log (1 - q k)) -
        (s.card : ℝ) * Real.log (ProbabilityTheory.beta α β) := by
  rfl

@[simp]
theorem betaLogLikelihood_empty {ι : Type*} (q : ι → ℝ) (α β : ℝ) :
    betaLogLikelihood (∅ : Finset ι) q α β = 0 := by
  simp [betaLogLikelihood_def]

/-- For positive shape parameters `α, β` and samples lying strictly in `(0, 1)`,
`betaLogLikelihood` equals the sum of log-densities of `ProbabilityTheory.betaPDFReal`. -/
theorem betaLogLikelihood_eq_sum_log_betaPDFReal {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) :
    betaLogLikelihood s q α β =
      ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal α β (q k)) := by
  have hbeta : 0 < ProbabilityTheory.beta α β := ProbabilityTheory.beta_pos hα hβ
  have hterm : ∀ k ∈ s,
      Real.log (ProbabilityTheory.betaPDFReal α β (q k)) =
        (α - 1) * Real.log (q k) + (β - 1) * Real.log (1 - q k) -
          Real.log (ProbabilityTheory.beta α β) := by
    intro k hk
    have hqk := hq k hk
    have h1 : 0 < 1 - q k := sub_pos.mpr hqk.2
    have hinv : (1 / ProbabilityTheory.beta α β) ≠ 0 := one_div_ne_zero hbeta.ne'
    have hr1 : q k ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hqk.1 (α - 1)).ne'
    have hr2 : (1 - q k) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos h1 (β - 1)).ne'
    rw [betaPDFReal_of_mem_Ioo hqk, Real.log_mul (mul_ne_zero hinv hr1) hr2,
      Real.log_mul hinv hr1, one_div, Real.log_inv, Real.log_rpow hqk.1, Real.log_rpow h1]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaLogLikelihood_def]

/-- Derivative of `a ↦ Real.log (ProbabilityTheory.beta a β)` at `α > 0` for `β > 0` in terms of
`Real.digamma`. -/
theorem hasDerivAt_log_beta_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fun a ↦ Real.log (ProbabilityTheory.beta a β))
      (Real.digamma α - Real.digamma (α + β)) α := by
  have heq : (fun a ↦ Real.log (ProbabilityTheory.beta a β)) =ᶠ[nhds α]
      fun a ↦ (Real.log ∘ Real.Gamma) a + Real.log (Real.Gamma β) -
        (Real.log ∘ Real.Gamma) (a + β) := by
    filter_upwards [Ioi_mem_nhds hα] with a (ha : 0 < a)
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hGab : Real.Gamma (a + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hβ)).ne'
    simp only [Function.comp_apply, beta_eq_gamma_div]
    rw [Real.log_div (mul_ne_zero hGa hGb) hGab, Real.log_mul hGa hGb]
  have hd1 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma α) α :=
    Real.hasDerivAt_log_Gamma (ne_neg_natCast_of_pos hα)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ Real.log (Real.Gamma β)) 0 α :=
    hasDerivAt_const α (Real.log (Real.Gamma β))
  have hd3 : HasDerivAt (fun a ↦ (Real.log ∘ Real.Gamma) (a + β)) (Real.digamma (α + β)) α :=
    (Real.hasDerivAt_log_Gamma (ne_neg_natCast_of_pos (add_pos hα hβ))).comp_add_const α β
  have hd := (hd1.add hd2).sub hd3
  rw [add_zero] at hd
  exact hd.congr_of_eventuallyEq heq

/-- Derivative of `b ↦ Real.log (ProbabilityTheory.beta α b)` at `β > 0` for `α > 0` in terms of
`Real.digamma`. -/
theorem hasDerivAt_log_beta_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fun b ↦ Real.log (ProbabilityTheory.beta α b))
      (Real.digamma β - Real.digamma (α + β)) β := by
  have hcomm : ∀ b : ℝ, ProbabilityTheory.beta α b = ProbabilityTheory.beta b α := by
    intro b
    simp only [beta_eq_gamma_div, mul_comm (Real.Gamma α), add_comm α]
  simp_rw [hcomm]
  rw [add_comm α β]
  exact hasDerivAt_log_beta_left hβ hα

/-- Partial derivative of the Beta log-density sum
`a ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal a β (q k))` at `α > 0` for `β > 0` and
samples `q` in `(0, 1)`. -/
theorem hasDerivAt_betaLogLikelihood_alpha {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal a β (q k)))
      ((∑ k ∈ s, Real.log (q k)) -
        (s.card : ℝ) * (Real.digamma α - Real.digamma (α + β))) α := by
  have hd1 : HasDerivAt (fun a ↦ (a - 1) * (∑ k ∈ s, Real.log (q k)))
      (1 * (∑ k ∈ s, Real.log (q k))) α :=
    ((hasDerivAt_id α).sub_const 1).mul_const _
  have hd2 : HasDerivAt (fun _ : ℝ ↦ (β - 1) * (∑ k ∈ s, Real.log (1 - q k))) 0 α :=
    hasDerivAt_const α _
  have hd3 : HasDerivAt (fun a ↦ (s.card : ℝ) * Real.log (ProbabilityTheory.beta a β))
      ((s.card : ℝ) * (Real.digamma α - Real.digamma (α + β))) α :=
    (hasDerivAt_log_beta_left hα hβ).const_mul (s.card : ℝ)
  have hd := (hd1.add hd2).sub hd3
  rw [one_mul, add_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hα] with a ha
  exact (betaLogLikelihood_eq_sum_log_betaPDFReal s q ha hβ hq).symm

/-- Partial derivative of the Beta log-density sum
`b ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal α b (q k))` at `β > 0` for `α > 0` and
samples `q` in `(0, 1)`. -/
theorem hasDerivAt_betaLogLikelihood_beta {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal α b (q k)))
      ((∑ k ∈ s, Real.log (1 - q k)) -
        (s.card : ℝ) * (Real.digamma β - Real.digamma (α + β))) β := by
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (α - 1) * (∑ k ∈ s, Real.log (q k))) 0 β :=
    hasDerivAt_const β _
  have hd2 : HasDerivAt (fun b ↦ (b - 1) * (∑ k ∈ s, Real.log (1 - q k)))
      (1 * (∑ k ∈ s, Real.log (1 - q k))) β :=
    ((hasDerivAt_id β).sub_const 1).mul_const _
  have hd3 : HasDerivAt (fun b ↦ (s.card : ℝ) * Real.log (ProbabilityTheory.beta α b))
      ((s.card : ℝ) * (Real.digamma β - Real.digamma (α + β))) β :=
    (hasDerivAt_log_beta_right hα hβ).const_mul (s.card : ℝ)
  have hd := (hd1.add hd2).sub hd3
  rw [one_mul, zero_add] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hβ] with b hb
  exact (betaLogLikelihood_eq_sum_log_betaPDFReal s q hα hb hq).symm

/-- First-order maximum-likelihood optimality equations: for samples `q` in `(0, 1)`, if `(α, β)`
with `0 < α` and `0 < β` is a coordinate-wise local maximizer of the Beta log-density sum
`∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal · · (q k))`, then both digamma score equations
vanish. -/
theorem betaLogLikelihood_score_eq_zero_of_isLocalMax {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1)
    (hmaxα : IsLocalMax (fun a ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal a β (q k))) α)
    (hmaxβ : IsLocalMax (fun b ↦ ∑ k ∈ s, Real.log (ProbabilityTheory.betaPDFReal α b (q k))) β) :
    (∑ k ∈ s, Real.log (q k)) - (s.card : ℝ) * (Real.digamma α - Real.digamma (α + β)) = 0 ∧
      (∑ k ∈ s, Real.log (1 - q k)) -
        (s.card : ℝ) * (Real.digamma β - Real.digamma (α + β)) = 0 :=
  ⟨hmaxα.hasDerivAt_eq_zero (hasDerivAt_betaLogLikelihood_alpha s q hα hβ hq),
    hmaxβ.hasDerivAt_eq_zero (hasDerivAt_betaLogLikelihood_beta s q hα hβ hq)⟩

/-! ### 2. Beta Moments and Method-of-Moments Estimation -/

/-- Uncorrected empirical variance of observations `q` over a finite index set `s`, centered around
`ProbabilityTheory.finsetSampleMean s q`. -/
noncomputable def sampleVariance {ι : Type*} (s : Finset ι) (q : ι → ℝ) : ℝ :=
  (∑ k ∈ s, (q k - ProbabilityTheory.finsetSampleMean s q) ^ 2) / (s.card : ℝ)

theorem sampleVariance_def {ι : Type*} (s : Finset ι) (q : ι → ℝ) :
    sampleVariance s q =
      (∑ k ∈ s, (q k - ProbabilityTheory.finsetSampleMean s q) ^ 2) / (s.card : ℝ) := by
  rfl

@[simp]
theorem sampleVariance_empty {ι : Type*} (q : ι → ℝ) :
    sampleVariance (∅ : Finset ι) q = 0 := by
  simp [sampleVariance_def]

@[simp]
theorem sampleVariance_const {ι : Type*} (s : Finset ι) (c : ℝ) :
    sampleVariance s (fun _ ↦ c) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact sampleVariance_empty _
  · rw [sampleVariance_def, ProbabilityTheory.finsetSampleMean_const hs]
    simp

/-- Method-of-moments total concentration estimate `m * (1 - m) / v - 1` from mean `m` and
variance `v`. -/
noncomputable def momPrecision (m v : ℝ) : ℝ :=
  m * (1 - m) / v - 1

theorem momPrecision_def (m v : ℝ) :
    momPrecision m v = m * (1 - m) / v - 1 := by
  rfl

/-- Method-of-moments first Beta shape parameter estimate `m * momPrecision m v`. -/
noncomputable def momAlpha (m v : ℝ) : ℝ :=
  m * momPrecision m v

theorem momAlpha_def (m v : ℝ) :
    momAlpha m v = m * momPrecision m v := by
  rfl

/-- Method-of-moments second Beta shape parameter estimate `(1 - m) * momPrecision m v`. -/
noncomputable def momBeta (m v : ℝ) : ℝ :=
  (1 - m) * momPrecision m v

theorem momBeta_def (m v : ℝ) :
    momBeta m v = (1 - m) * momPrecision m v := by
  rfl

@[simp]
theorem momAlpha_add_momBeta (m v : ℝ) :
    momAlpha m v + momBeta m v = momPrecision m v := by
  rw [momAlpha_def, momBeta_def]
  ring

/-- Expectation of a real random variable `q` with `Beta(α, β)` law (`0 < α`, `0 < β`). -/
theorem beta_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : HasLaw q (ProbabilityTheory.betaMeasure α β) P) :
    ∫ ω, q ω ∂P = α / (α + β) :=
  hq.integral_eq.trans (TauCeti.Probability.integral_id_betaMeasure hα hβ)

/-- Variance of a real random variable `q` with `Beta(α, β)` law (`0 < α`, `0 < β`). -/
theorem beta_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : HasLaw q (ProbabilityTheory.betaMeasure α β) P) :
    ProbabilityTheory.variance q P = α * β / ((α + β) ^ 2 * (α + β + 1)) :=
  hq.variance_eq.trans (TauCeti.Probability.variance_id_betaMeasure hα hβ)

/-- Strict positivity of `momPrecision m v` whenever `0 < v < m (1 - m)`. -/
theorem momPrecision_pos {m v : ℝ} (hv0 : 0 < v) (hvm : v < m * (1 - m)) :
    0 < momPrecision m v := by
  rw [momPrecision_def, sub_pos, one_lt_div hv0]
  exact hvm

/-- Strict positivity of `momAlpha m v` whenever `0 < m` and `0 < v < m (1 - m)`. -/
theorem momAlpha_pos {m v : ℝ} (hm0 : 0 < m) (hv0 : 0 < v) (hvm : v < m * (1 - m)) :
    0 < momAlpha m v := by
  rw [momAlpha_def]
  exact mul_pos hm0 (momPrecision_pos hv0 hvm)

/-- Strict positivity of `momBeta m v` whenever `m < 1` and `0 < v < m (1 - m)`. -/
theorem momBeta_pos {m v : ℝ} (hm1 : m < 1) (hv0 : 0 < v) (hvm : v < m * (1 - m)) :
    0 < momBeta m v := by
  rw [momBeta_def]
  exact mul_pos (sub_pos.mpr hm1) (momPrecision_pos hv0 hvm)

/-- The Beta distribution with method-of-moments parameters `(momAlpha m v, momBeta m v)` has mean
equal to `m`. -/
theorem beta_mean_mom {m v : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hv0 : 0 < v)
    (hvm : v < m * (1 - m)) :
    (∫ x, x ∂ProbabilityTheory.betaMeasure (momAlpha m v) (momBeta m v)) = m := by
  have ha := momAlpha_pos hm0 hv0 hvm
  have hb := momBeta_pos hm1 hv0 hvm
  have hν := (momPrecision_pos hv0 hvm).ne'
  rw [TauCeti.Probability.integral_id_betaMeasure ha hb, momAlpha_add_momBeta, momAlpha_def,
    mul_div_cancel_right₀ m hν]

/-- The Beta distribution with method-of-moments parameters `(momAlpha m v, momBeta m v)` has
variance equal to `v`. -/
theorem beta_variance_mom {m v : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hv0 : 0 < v)
    (hvm : v < m * (1 - m)) :
    ProbabilityTheory.variance id
        (ProbabilityTheory.betaMeasure (momAlpha m v) (momBeta m v)) = v := by
  have ha := momAlpha_pos hm0 hv0 hvm
  have hb := momBeta_pos hm1 hv0 hvm
  have hν : momPrecision m v ≠ 0 := (momPrecision_pos hv0 hvm).ne'
  have hm0' : m ≠ 0 := hm0.ne'
  have hm1' : 1 - m ≠ 0 := (sub_pos.mpr hm1).ne'
  have hv0' : v ≠ 0 := hv0.ne'
  rw [TauCeti.Probability.variance_id_betaMeasure ha hb, momAlpha_add_momBeta, momAlpha_def,
    momBeta_def]
  have hden : momPrecision m v + 1 = m * (1 - m) / v := by
    rw [momPrecision_def]
    ring
  rw [hden]
  field_simp

private lemma eq_mom_of_beta_moments {a b m v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmean : (∫ x, x ∂ProbabilityTheory.betaMeasure a b) = m)
    (hvar : ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure a b) = v) :
    a = momAlpha m v ∧ b = momBeta m v := by
  rw [TauCeti.Probability.integral_id_betaMeasure ha hb] at hmean
  rw [TauCeti.Probability.variance_id_betaMeasure ha hb] at hvar
  have hs : 0 < a + b := add_pos ha hb
  have hs_ne : a + b ≠ 0 := hs.ne'
  have hs1_ne : a + b + 1 ≠ 0 := (by linarith : 0 < a + b + 1).ne'
  have hv_pos : 0 < v := by
    rw [← hvar]
    exact div_pos (mul_pos ha hb) (mul_pos (sq_pos_of_pos hs) (by linarith))
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have ha_eq : a = m * (a + b) := by
    rw [← hmean, div_mul_cancel₀ a hs_ne]
  have hb_eq : b = (1 - m) * (a + b) := by
    rw [← hmean]
    field_simp
    ring
  have hprec : a + b = momPrecision m v := by
    rw [momPrecision_def, ← hvar, ← hmean]
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp
    ring
  exact ⟨by rw [ha_eq, hprec, ← momAlpha_def], by rw [hb_eq, hprec, ← momBeta_def]⟩

/-- Method-of-moments characterization and uniqueness: for any `0 < m < 1` and
`0 < v < m (1 - m)`, `(momAlpha m v, momBeta m v)` is the unique pair of positive shape parameters
whose Beta distribution has mean `m` and variance `v`. -/
theorem prop_method_moments {m v : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hv0 : 0 < v)
    (hvm : v < m * (1 - m)) (p : ℝ × ℝ) :
    (0 < p.1 ∧ 0 < p.2 ∧ (∫ x, x ∂ProbabilityTheory.betaMeasure p.1 p.2) = m ∧
      ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure p.1 p.2) = v) ↔
      p = (momAlpha m v, momBeta m v) := by
  constructor
  · rintro ⟨ha, hb, hmean, hvar⟩
    obtain ⟨ha_eq, hb_eq⟩ := eq_mom_of_beta_moments ha hb hmean hvar
    exact Prod.ext ha_eq hb_eq
  · rintro rfl
    exact ⟨momAlpha_pos hm0 hv0 hvm, momBeta_pos hm1 hv0 hvm,
      beta_mean_mom hm0 hm1 hv0 hvm, beta_variance_mom hm0 hm1 hv0 hvm⟩

/-- Exact population recovery: applying `momAlpha` and `momBeta` to the true expectation and
variance of any `Beta(α, β)`-distributed random variable (`0 < α`, `0 < β`) recovers `(α, β)`. -/
theorem prop_method_moments_population {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : HasLaw q (ProbabilityTheory.betaMeasure α β) P) :
    momAlpha (∫ ω, q ω ∂P) (ProbabilityTheory.variance q P) = α ∧
      momBeta (∫ ω, q ω ∂P) (ProbabilityTheory.variance q P) = β := by
  have hmean : (∫ x, x ∂ProbabilityTheory.betaMeasure α β) = ∫ ω, q ω ∂P := hq.integral_eq.symm
  have hvar : ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure α β) =
      ProbabilityTheory.variance q P := hq.variance_eq.symm
  obtain ⟨h1, h2⟩ := eq_mom_of_beta_moments hα hβ hmean hvar
  exact ⟨h1.symm, h2.symm⟩

/-- For any nonempty finite sample taking values in `(0, 1)`, the empirical mean
`ProbabilityTheory.finsetSampleMean s q` lies strictly in `(0, 1)`. -/
theorem finsetSampleMean_mem_Ioo {ι : Type*} {s : Finset ι} {q : ι → ℝ} (hs : s.Nonempty)
    (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.finsetSampleMean s q ∈ Ioo (0 : ℝ) 1 := by
  have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [ProbabilityTheory.finsetSampleMean_apply]
  refine ⟨div_pos (Finset.sum_pos (fun k hk ↦ (hq k hk).1) hs) hcard, (div_lt_one hcard).mpr ?_⟩
  calc
    ∑ k ∈ s, q k < ∑ _k ∈ s, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hs fun k hk ↦ (hq k hk).2
    _ = (s.card : ℝ) := by simp

private lemma finsetSampleMean_mul_one_sub_sub_sampleVariance {ι : Type*} {s : Finset ι}
    (q : ι → ℝ) (hs : s.Nonempty) :
    ProbabilityTheory.finsetSampleMean s q * (1 - ProbabilityTheory.finsetSampleMean s q) -
        sampleVariance s q =
      (∑ k ∈ s, q k * (1 - q k)) / (s.card : ℝ) := by
  set m := ProbabilityTheory.finsetSampleMean s q
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsum : ∑ k ∈ s, q k = (s.card : ℝ) * m := by
    rw [show m = (∑ k ∈ s, q k) / (s.card : ℝ) from ProbabilityTheory.finsetSampleMean_apply s q,
      mul_div_cancel₀ _ hn]
  have hsq : ∑ k ∈ s, (q k - m) ^ 2 = (∑ k ∈ s, q k ^ 2) - (s.card : ℝ) * m ^ 2 := by
    have hexp : ∀ k ∈ s, (q k - m) ^ 2 = q k ^ 2 - 2 * m * q k + m ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  have hprod : ∑ k ∈ s, q k * (1 - q k) = (∑ k ∈ s, q k) - ∑ k ∈ s, q k ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sampleVariance_def, show ProbabilityTheory.finsetSampleMean s q = m from rfl, hsq, hprod,
    hsum]
  field_simp
  ring

/-- For any finite sample in `(0, 1)` taking at least two distinct values, the empirical variance
satisfies `0 < sampleVariance s q` and
`sampleVariance s q < ProbabilityTheory.finsetSampleMean s q *
  (1 - ProbabilityTheory.finsetSampleMean s q)`. -/
theorem sampleVariance_pos_and_lt {ι : Type*} {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) (hneq : ∃ i ∈ s, ∃ j ∈ s, q i ≠ q j) :
    0 < sampleVariance s q ∧
      sampleVariance s q <
        ProbabilityTheory.finsetSampleMean s q * (1 - ProbabilityTheory.finsetSampleMean s q) := by
  obtain ⟨i, hi, j, hj, hij⟩ := hneq
  have hs : s.Nonempty := ⟨i, hi⟩
  have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  constructor
  · rw [sampleVariance_def]
    apply div_pos _ hcard
    have hex : ∃ k ∈ s, q k ≠ ProbabilityTheory.finsetSampleMean s q := by
      by_cases him : q i = ProbabilityTheory.finsetSampleMean s q
      · exact ⟨j, hj, fun hjm ↦ hij (him.trans hjm.symm)⟩
      · exact ⟨i, hi, him⟩
    obtain ⟨k₀, hk₀, hne⟩ := hex
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (q k - ProbabilityTheory.finsetSampleMean s q))
      ⟨k₀, hk₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  · rw [← sub_pos, finsetSampleMean_mul_one_sub_sub_sampleVariance q hs]
    refine div_pos (Finset.sum_pos (fun k hk ↦ ?_) hs) hcard
    exact mul_pos (hq k hk).1 (sub_pos.mpr (hq k hk).2)

/-- Sample-level method-of-moments theorem: for any finite sample in `(0, 1)` with at least two
distinct observations, the empirical method-of-moments estimates are strictly positive and uniquely
match `ProbabilityTheory.finsetSampleMean s q` and `sampleVariance s q`. -/
theorem prop_method_moments_of_samples {ι : Type*} {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ k ∈ s, q k ∈ Ioo (0 : ℝ) 1) (hneq : ∃ i ∈ s, ∃ j ∈ s, q i ≠ q j) :
    0 < momAlpha (ProbabilityTheory.finsetSampleMean s q) (sampleVariance s q) ∧
      0 < momBeta (ProbabilityTheory.finsetSampleMean s q) (sampleVariance s q) ∧
      ∀ p : ℝ × ℝ,
        (0 < p.1 ∧ 0 < p.2 ∧
          (∫ x, x ∂ProbabilityTheory.betaMeasure p.1 p.2) =
            ProbabilityTheory.finsetSampleMean s q ∧
          ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure p.1 p.2) =
            sampleVariance s q) ↔
          p = (momAlpha (ProbabilityTheory.finsetSampleMean s q) (sampleVariance s q),
            momBeta (ProbabilityTheory.finsetSampleMean s q) (sampleVariance s q)) := by
  have ⟨i, hi, _⟩ := hneq
  have hm := finsetSampleMean_mem_Ioo ⟨i, hi⟩ hq
  obtain ⟨hv0, hvm⟩ := sampleVariance_pos_and_lt hq hneq
  exact ⟨momAlpha_pos hm.1 hv0 hvm, momBeta_pos hm.2 hv0 hvm,
    prop_method_moments hm.1 hm.2 hv0 hvm⟩

/-! ### 3. Bayesian Beta-Mixture Posterior Estimator -/

/-- Two-component Beta-mixture posterior ratio evaluating
`μ * ProbabilityTheory.betaPDFReal α₁ β₁ q` divided by the marginal mixture density
`μ * ProbabilityTheory.betaPDFReal α₁ β₁ q + (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q`. -/
noncomputable def betaMixturePosterior (μ α₁ β₁ α₀ β₀ q : ℝ) : ℝ :=
  (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q) /
    (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q +
      (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q)

theorem betaMixturePosterior_def (μ α₁ β₁ α₀ β₀ q : ℝ) :
    betaMixturePosterior μ α₁ β₁ α₀ β₀ q =
      (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q) /
        (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q +
          (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q) := by
  rfl

/-- Strict positivity of the two-component Beta-mixture marginal density at `q ∈ (0, 1)` for
`μ ∈ [0, 1]` and positive shape parameters. -/
theorem betaMixtureDenom_pos {μ α₁ β₁ α₀ β₀ q : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < μ * ProbabilityTheory.betaPDFReal α₁ β₁ q +
      (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q := by
  have hf₁ : 0 < ProbabilityTheory.betaPDFReal α₁ β₁ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₁ hβ₁
  have hf₀ : 0 < ProbabilityTheory.betaPDFReal α₀ β₀ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₀ hβ₀
  rcases eq_or_lt_of_le hμ.1 with rfl | hμ_pos
  · simp [hf₀]
  · exact add_pos_of_pos_of_nonneg (mul_pos hμ_pos hf₁)
      (mul_nonneg (sub_nonneg.mpr hμ.2) hf₀.le)

/-- For `μ ∈ [0, 1]`, positive Beta shape parameters, and `q ∈ (0, 1)`, the Bayesian Beta-mixture
posterior lies in `[0, 1]`. -/
theorem betaMixturePosterior_mem_Icc {μ α₁ β₁ α₀ β₀ q : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaMixturePosterior μ α₁ β₁ α₀ β₀ q ∈ Icc (0 : ℝ) 1 := by
  have hden := betaMixtureDenom_pos hμ hα₁ hβ₁ hα₀ hβ₀ hq
  have hf₁ : 0 < ProbabilityTheory.betaPDFReal α₁ β₁ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₁ hβ₁
  have hf₀ : 0 < ProbabilityTheory.betaPDFReal α₀ β₀ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₀ hβ₀
  rw [betaMixturePosterior_def]
  refine ⟨div_nonneg (mul_nonneg hμ.1 hf₁.le) hden.le, (div_le_one hden).mpr ?_⟩
  have hnonneg : 0 ≤ (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q :=
    mul_nonneg (sub_nonneg.mpr hμ.2) hf₀.le
  linarith

/-- For a non-degenerate prior `μ ∈ (0, 1)`, positive Beta shape parameters, and `q ∈ (0, 1)`, the
Bayesian Beta-mixture posterior lies strictly in `(0, 1)`. -/
theorem betaMixturePosterior_mem_Ioo {μ α₁ β₁ α₀ β₀ q : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaMixturePosterior μ α₁ β₁ α₀ β₀ q ∈ Ioo (0 : ℝ) 1 := by
  have hden := betaMixtureDenom_pos ⟨hμ.1.le, hμ.2.le⟩ hα₁ hβ₁ hα₀ hβ₀ hq
  have hf₁ : 0 < ProbabilityTheory.betaPDFReal α₁ β₁ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₁ hβ₁
  have hf₀ : 0 < ProbabilityTheory.betaPDFReal α₀ β₀ q :=
    ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₀ hβ₀
  rw [betaMixturePosterior_def]
  refine ⟨div_pos (mul_pos hμ.1 hf₁) hden, (div_lt_one hden).mpr ?_⟩
  have hpos : 0 < (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q :=
    mul_pos (sub_pos.mpr hμ.2) hf₀
  linarith

@[simp]
theorem betaMixturePosterior_zero (α₁ β₁ α₀ β₀ q : ℝ) :
    betaMixturePosterior 0 α₁ β₁ α₀ β₀ q = 0 := by
  simp [betaMixturePosterior_def]

@[simp]
theorem betaMixturePosterior_one {α₁ β₁ α₀ β₀ q : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaMixturePosterior 1 α₁ β₁ α₀ β₀ q = 1 := by
  have hf₁ : ProbabilityTheory.betaPDFReal α₁ β₁ q ≠ 0 :=
    (ProbabilityTheory.betaPDFReal_pos hq.1 hq.2 hα₁ hβ₁).ne'
  rw [betaMixturePosterior_def]
  simp [hf₁]

private lemma norm_betaMixturePosterior_le_one {μ α₁ β₁ α₀ β₀ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (q : ℝ) :
    ‖betaMixturePosterior μ α₁ β₁ α₀ β₀ q‖ ≤ 1 := by
  by_cases hq : q ∈ Ioo (0 : ℝ) 1
  · have hmem := betaMixturePosterior_mem_Icc hμ hα₁ hβ₁ hα₀ hβ₀ hq
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  · rw [betaMixturePosterior_def, betaPDFReal_of_not_mem_Ioo hq]
    simp

private lemma measurable_betaMixturePosterior (μ α₁ β₁ α₀ β₀ : ℝ) :
    Measurable (betaMixturePosterior μ α₁ β₁ α₀ β₀) := by
  have hm₁ := ProbabilityTheory.measurable_betaPDFReal α₁ β₁
  have hm₀ := ProbabilityTheory.measurable_betaPDFReal α₀ β₀
  exact (measurable_const.mul hm₁).div ((measurable_const.mul hm₁).add (measurable_const.mul hm₀))

/-- Measure-theoretic Bayes' rule (Radon–Nikodym identity) for `betaMixturePosterior`: integrating
the posterior over any measurable set `B` with respect to the marginal two-component Beta-mixture
measure equals the joint probability `μ * (ProbabilityTheory.betaMeasure α₁ β₁).real B`. -/
theorem integral_betaMixturePosterior_eq_joint {μ α₁ β₁ α₀ β₀ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ q in B, betaMixturePosterior μ α₁ β₁ α₀ β₀ q
        ∂(ENNReal.ofReal μ • ProbabilityTheory.betaMeasure α₁ β₁ +
          ENNReal.ofReal (1 - μ) • ProbabilityTheory.betaMeasure α₀ β₀) =
      μ * (ProbabilityTheory.betaMeasure α₁ β₁).real B := by
  let g : ℝ → ℝ := betaMixturePosterior μ α₁ β₁ α₀ β₀
  let μ₁ : Measure ℝ := ProbabilityTheory.betaMeasure α₁ β₁
  let μ₀ : Measure ℝ := ProbabilityTheory.betaMeasure α₀ β₀
  have hprob₁ : IsProbabilityMeasure μ₁ := ProbabilityTheory.isProbabilityMeasureBeta hα₁ hβ₁
  have hprob₀ : IsProbabilityMeasure μ₀ := ProbabilityTheory.isProbabilityMeasureBeta hα₀ hβ₀
  have hgm : Measurable g := measurable_betaMixturePosterior μ α₁ β₁ α₀ β₀
  have hg_bdd : ∀ q : ℝ, ‖g q‖ ≤ 1 :=
    norm_betaMixturePosterior_le_one hμ hα₁ hβ₁ hα₀ hβ₀
  have hint_g : ∀ ν : Measure ℝ, IsFiniteMeasure ν → Integrable g ν := fun ν _ ↦
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hint₁ : Integrable g (ENNReal.ofReal μ • μ₁.restrict B) :=
    (hint_g μ₁ inferInstance).restrict.smul_measure ENNReal.ofReal_ne_top
  have hint₀ : Integrable g (ENNReal.ofReal (1 - μ) • μ₀.restrict B) :=
    (hint_g μ₀ inferInstance).restrict.smul_measure ENNReal.ofReal_ne_top
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure hint₁ hint₀, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hμ.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hμ.2), smul_eq_mul,
    smul_eq_mul, ← integral_indicator hB, ← integral_indicator hB]
  rw [TauCeti.Probability.integral_betaMeasure_eq hα₁ hβ₁,
    TauCeti.Probability.integral_betaMeasure_eq hα₀ hβ₀]
  have hint_ind₁ : Integrable (B.indicator g) μ₁ :=
    (integrable_indicator_iff hB).mpr (hint_g μ₁ inferInstance).restrict
  have hint_ind₀ : Integrable (B.indicator g) μ₀ :=
    (integrable_indicator_iff hB).mpr (hint_g μ₀ inferInstance).restrict
  have hint_vol₁ : Integrable (fun q ↦ ProbabilityTheory.betaPDFReal α₁ β₁ q • B.indicator g q) :=
    (TauCeti.Probability.integrable_betaMeasure_iff hα₁ hβ₁).mp hint_ind₁
  have hint_vol₀ : Integrable (fun q ↦ ProbabilityTheory.betaPDFReal α₀ β₀ q • B.indicator g q) :=
    (TauCeti.Probability.integrable_betaMeasure_iff hα₀ hβ₀).mp hint_ind₀
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_vol₁.const_mul μ) (hint_vol₀.const_mul (1 - μ))]
  have hpt : (fun q ↦ μ * (ProbabilityTheory.betaPDFReal α₁ β₁ q • B.indicator g q) +
      (1 - μ) * (ProbabilityTheory.betaPDFReal α₀ β₀ q • B.indicator g q)) =
      fun q ↦ μ * (ProbabilityTheory.betaPDFReal α₁ β₁ q • B.indicator (fun _ ↦ (1 : ℝ)) q) := by
    ext q
    simp only [smul_eq_mul]
    by_cases hqB : q ∈ B
    · simp only [Set.indicator_of_mem hqB, mul_one]
      by_cases hqI : q ∈ Ioo (0 : ℝ) 1
      · have hden := (betaMixtureDenom_pos hμ hα₁ hβ₁ hα₀ hβ₀ hqI).ne'
        have hgq : g q = (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q) /
            (μ * ProbabilityTheory.betaPDFReal α₁ β₁ q +
              (1 - μ) * ProbabilityTheory.betaPDFReal α₀ β₀ q) := rfl
        rw [hgq]
        field_simp
      · simp [betaPDFReal_of_not_mem_Ioo hqI]
    · simp [Set.indicator_of_notMem hqB]
  rw [hpt, integral_const_mul, ← TauCeti.Probability.integral_betaMeasure_eq hα₁ hβ₁,
    integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]

/-! ### 4. Concrete Non-Vacuity Sanity Checks -/

/-- Concrete `Beta(2, 3)` sanity check: mean `2 / 5` and variance `1 / 25` yield exact
method-of-moments parameters `momAlpha (2 / 5) (1 / 25) = 2` and
`momBeta (2 / 5) (1 / 25) = 3`. -/
theorem mom_beta_two_three :
    momAlpha (2 / 5) (1 / 25) = 2 ∧ momBeta (2 / 5) (1 / 25) = 3 := by
  rw [momAlpha_def, momBeta_def, momPrecision_def]
  norm_num

/-- End-to-end finite-sample non-vacuity check on `{1 / 5, 3 / 5}`: the two-point sample satisfies
all hypotheses of `prop_method_moments_of_samples` with empirical mean `2 / 5`, empirical variance
`1 / 25`, and recovered Beta shape parameters `(2, 3)`. -/
theorem mom_two_point_sample_beta_two_three :
    let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 5 else 3 / 5
    (∀ k ∈ Finset.univ, q k ∈ Ioo (0 : ℝ) 1) ∧
      (∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, q i ≠ q j) ∧
      ProbabilityTheory.finsetSampleMean Finset.univ q = 2 / 5 ∧
      sampleVariance Finset.univ q = 1 / 25 ∧
      momAlpha (ProbabilityTheory.finsetSampleMean Finset.univ q)
        (sampleVariance Finset.univ q) = 2 ∧
      momBeta (ProbabilityTheory.finsetSampleMean Finset.univ q)
        (sampleVariance Finset.univ q) = 3 := by
  dsimp only
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 5 else 3 / 5
  have hq : ∀ k ∈ Finset.univ, q k ∈ Ioo (0 : ℝ) 1 := by
    intro k _
    fin_cases k <;> simp only [q, mem_Ioo] <;> norm_num
  have hneq : ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, q i ≠ q j :=
    ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by simp only [q]; norm_num⟩
  have hm : ProbabilityTheory.finsetSampleMean Finset.univ q = 2 / 5 := by
    rw [ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_two]
    simp only [q]
    norm_num
  have hv : sampleVariance Finset.univ q = 1 / 25 := by
    rw [sampleVariance_def, hm, Fin.sum_univ_two]
    simp only [q]
    norm_num
  exact ⟨hq, hneq, hm, hv, by rw [hm, hv]; exact mom_beta_two_three.1,
    by rw [hm, hv]; exact mom_beta_two_three.2⟩

end Papers.arxiv_2505_15101
