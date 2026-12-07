module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. E. Feldman, "Berms without Calibration",
   arXiv:2510.15984 (v2), https://arxiv.org/abs/2510.15984, DOI:
   https://doi.org/10.21314/JOR.2025.015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15984.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF

/-!
# Relative-Strike Swaptions, Martingale Correlation, and Gaussian Bachelier Valuation

This module formalizes Section 2 of K. E. Feldman, *Berms without Calibration*
(`arXiv:2510.15984v2`) under standard Lean axioms:

1. **ATM-at-expiry relative-strike swaptions**: When the ATM fixing coincides with expiry, the
   martingale property `R_{ex} = \E[R_s \mid \mathcal{F}_{T_{ex}}]` collapses the payoff
   `(\omega(R_{ex} - \E[R_s \mid \mathcal{F}_{T_{ex}}] - K))^+` to the deterministic constant
   `(- \omega K)^+`, together with a concrete counterexample to the sign typo `(\omega K)^+` in
   the source text.
2. **Martingale correlation theorem**: For any square-integrable swap rate `R_s` and conditional
   expectation fixing `R_{fix} = \E[R_s \mid \mathcal{F}_{T_{fix}}]`, we prove
   `cov[R_s, R_{fix}] = Var[R_{fix}]`, `Var[R_s - R_{fix}] = Var[R_s] - Var[R_{fix}] ≥ 0`, and
   Pearson correlation `√Var[R_{fix}] / √Var[R_s] = vol_{fix} √T_{fix} / (vol_s √T_s)`.
3. **Univariate Bachelier expectation and zero-volatility limit**: Exact integration of
   `swaptionPayoff` against `gaussianPDFReal`, and convergence of `bachelierPrice 0 K σ ω` to
   `(- \omega K)^+` as `σ → 0^+`.
4. **Gaussian relative-strike swaption pricing**: Factoring `bivariateGaussianPDF` at correlation
   `ρ = σ_z / σ_x` into independent normal densities for `(x - z)` and `z`, yielding the exact
   double-integral and probabilistic valuation `A(t) \Omega(0, K, √(σ_x^2 - σ_z^2), \omega)`.

## Main declarations

- `Papers.arxiv_2510_15984.atmAtExpiry_price_ae`: Deterministic value of an ATM-at-expiry
  relative-strike swaption.
- `Papers.arxiv_2510_15984.atmAtExpiry_literal_sign_counterexample`: Concrete counterexample
  refuting the un-negated sign `(\omega K)^+`.
- `Papers.arxiv_2510_15984.covariance_self_condExp`,
  `Papers.arxiv_2510_15984.variance_sub_condExp_eq`: `L²`-projection identities for conditional
  expectations.
- `Papers.arxiv_2510_15984.martingaleCorrelation_eq`,
  `Papers.arxiv_2510_15984.martingaleCorrelation_vol_eq`: Martingale correlation formulas.
- `Papers.arxiv_2510_15984.integral_swaptionPayoff_mul_gaussianPDFReal`: Univariate Gaussian
  expectation of `swaptionPayoff` equals `bachelierPrice`.
- `Papers.arxiv_2510_15984.tendsto_bachelierPrice_zero_nhdsWithin_zero`: Zero-volatility limit
  of `bachelierPrice 0 K σ ω`.
- `Papers.arxiv_2510_15984.integral_swaptionPayoff_sub_bivariateGaussianPDF`,
  `Papers.arxiv_2510_15984.gaussianRelativeStrike_price_eq`: Gaussian relative-strike swaption
  valuation formula.
- `Papers.arxiv_2510_15984.equalVariance_relativeStrike_price_ae`: Deterministic collapse
  in the zero residual-variance regime `Var[R_s; P] = Var[R_fix; P]`.

## Source correspondence

- `Konstantin_Feldman_Berms_without_Calibration_Very_Final.tex`, Section 2:
  - ATM-at-expiry swaption, Eq. (12) (lines 213–217, with repaired sign `(- \omega K)^+`).
  - Theorem 3, Eqs. (15)–(16) (lines 229–243).
  - Theorem 4, Eq. (18) (lines 252–271) and the zero-residual-volatility remark at lines 273–274.

## Formalization Notes

- **ATM-at-expiry sign discrepancy (Eq. (12), line 216; line 274)**: In lines 214–215, the
  relative-strike payoff is
  `(\omega(R(T_{ex}, T_s, T_e) - \E^{\mathcal{A}}[R(T_s, T_s, T_e) \mid \mathcal{F}_{T_{ex}}]`
  `- K))^+`. Substituting `R(T_{ex}, T_s, T_e) = \E^{\mathcal{A}}[R(T_s, T_s, T_e) \mid`
  `\mathcal{F}_{T_{ex}}]` gives `(\omega(-K))^+ = max (- \omega K) 0`, rather than `(\omega K)^+`
  printed at line 216 and in the `σ_x = σ_z` remark at line 274. Theorem 4 (Eq. (18), line 254)
  itself uses `\Omega(0, K, \cdot, \omega)`, whose `σ → 0^+` limit matches the repaired value
  `max (- \omega K) 0`. Both the counterexample and repaired identity are proved below.
-/

namespace Papers.arxiv_2510_15984

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

public section

/-! ### 1. ATM-at-Expiry Relative Strike Swaption and Sign Repair -/

/-- When the swap rate equals the ATM fixing level, the relative-strike swaption payoff with
spread `K` reduces to `max (-ω * K) 0`. -/
theorem swaptionPayoff_atmAtExpiry (ω K R : ℝ) :
    swaptionPayoff ω (R + K) R = max (-ω * K) 0 := by
  simp only [swaptionPayoff_apply]
  have h : ω * (R - (R + K)) = -ω * K := by ring
  rw [h]

/-- If the swap rate at expiry matches the conditional expectation of the underlying swap rate
almost surely, the ATM-at-expiry relative-strike payoff is almost surely constant equal to
`max (-ω * K) 0`. -/
theorem atmAtExpiry_payoff_ae {Ω : Type*} {m mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {R_s R_ex : Ω → ℝ} (h_mart : R_ex =ᵐ[P] P[R_s | m]) (ω K : ℝ) :
    (fun x ↦ swaptionPayoff ω (P[R_s | m] x + K) (R_ex x)) =ᵐ[P] fun _ ↦ max (-ω * K) 0 := by
  filter_upwards [h_mart] with x hx
  rw [hx, swaptionPayoff_atmAtExpiry]

/-- The fair value of an ATM-at-expiry relative-strike swaption under any sub-σ-algebra `m_t ≤ mΩ`
is deterministic and equals `A_t * max (-ω * K) 0` almost surely. -/
theorem atmAtExpiry_price_ae {Ω : Type*} {m_t m_ex mΩ : MeasurableSpace Ω} (hm_t : m_t ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R_s R_ex : Ω → ℝ}
    (h_mart : R_ex =ᵐ[P] P[R_s | m_ex]) (A_t ω K : ℝ) :
    (fun x ↦ A_t * P[fun y ↦ swaptionPayoff ω (P[R_s | m_ex] y + K) (R_ex y) | m_t] x) =ᵐ[P]
      fun _ ↦ A_t * max (-ω * K) 0 := by
  have hce : P[fun y ↦ swaptionPayoff ω (P[R_s | m_ex] y + K) (R_ex y) | m_t] =ᵐ[P]
      P[fun _ ↦ max (-ω * K) 0 | m_t] :=
    condExp_congr_ae (atmAtExpiry_payoff_ae P h_mart ω K)
  rw [condExp_const hm_t (max (-ω * K) 0)] at hce
  filter_upwards [hce] with x hx
  rw [hx]

/-- Counterexample refuting the un-negated formula `A_t * max (ω * K) 0` on a genuine probability
space satisfying all standing assumptions (`MemLp 2`, positive variance, martingale fixing,
`0 < A_t`, and `ω = 1`). -/
theorem atmAtExpiry_literal_sign_counterexample :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (m_t m_ex : MeasurableSpace ℝ) (_ : m_t ≤ Real.measurableSpace)
      (_ : m_ex ≤ Real.measurableSpace) (R_s R_ex : ℝ → ℝ) (A_t ω K : ℝ),
      MemLp R_s 2 P ∧ 0 < Var[R_s; P] ∧ (R_ex =ᵐ[P] P[R_s | m_ex]) ∧
      0 < A_t ∧ (ω = 1 ∨ ω = -1) ∧
      ¬ ((fun x ↦ A_t * P[fun y ↦ swaptionPayoff ω (P[R_s | m_ex] y + K) (R_ex y) | m_t] x) =ᵐ[P]
        fun _ ↦ A_t * max (ω * K) 0) := by
  let P : Measure ℝ := gaussianReal 0 1
  refine ⟨P, inferInstance, ⊥, Real.measurableSpace, bot_le, le_rfl, id,
    P[id | Real.measurableSpace], 1, 1, 1, memLp_id_gaussianReal 2, ?_, EventuallyEq.rfl,
    zero_lt_one, Or.inl rfl, ?_⟩
  · simp [P]
  · intro h_eq
    have h_rep := atmAtExpiry_price_ae (bot_le : (⊥ : MeasurableSpace ℝ) ≤ Real.measurableSpace) P
      (R_s := id) (R_ex := P[id | Real.measurableSpace]) EventuallyEq.rfl 1 1 1
    have h_const : (fun _ : ℝ ↦ (1 : ℝ) * max (-(1 : ℝ) * 1) 0) =ᵐ[P]
        fun _ ↦ (1 : ℝ) * max ((1 : ℝ) * 1) 0 := h_rep.symm.trans h_eq
    rcases h_const.exists with ⟨_, h_num⟩
    norm_num at h_num

/-! ### 2. Martingale Correlation Theorem -/

/-- Conditional expectation preserves square-integrability (`L²`). -/
theorem memLp_two_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω)
    {R : Ω → ℝ} (hR : MemLp R 2 P) :
    MemLp (P[R | m]) 2 P :=
  hR.condExp (by norm_num)

/-- Orthogonality of conditional expectation: for `R ∈ L²(P)` and `m ≤ mΩ`,
`∫ R * P[R | m] dP = ∫ (P[R | m])^2 dP`. -/
theorem integral_mul_condExp_self {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) :
    ∫ ω, R ω * P[R | m] ω ∂P = ∫ ω, P[R | m] ω ^ 2 ∂P := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hR_fix : MemLp (P[R | m]) 2 P := memLp_two_condExp P hR
  have h_prod : Integrable (R * P[R | m]) P := hR.integrable_mul hR_fix
  have hR_int : Integrable R P := hR.integrable one_le_two
  have h_pull : P[R * P[R | m] | m] =ᵐ[P] P[R | m] * P[R | m] :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp h_prod hR_int
  calc
    ∫ ω, R ω * P[R | m] ω ∂P
        = ∫ ω, P[R * P[R | m] | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (P[R | m] * P[R | m]) ω ∂P := integral_congr_ae h_pull
    _ = ∫ ω, P[R | m] ω ^ 2 ∂P := by simp_rw [Pi.mul_apply, sq]

/-- Covariance between a square-integrable variable and its conditional expectation equals the
variance of the conditional expectation. -/
theorem covariance_self_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) :
    cov[R, P[R | m]; P] = Var[P[R | m]; P] := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hR_fix : MemLp (P[R | m]) 2 P := memLp_two_condExp P hR
  rw [covariance_eq_sub hR hR_fix, variance_eq_sub hR_fix]
  change (∫ ω, R ω * P[R | m] ω ∂P) - (∫ ω, R ω ∂P) * (∫ ω, P[R | m] ω ∂P) =
    (∫ ω, P[R | m] ω ^ 2 ∂P) - (∫ ω, P[R | m] ω ∂P) ^ 2
  rw [integral_mul_condExp_self hm P hR, integral_condExp hm, sq]

/-- Congruence form of `covariance_self_condExp` for any variable `R_fix =ᵐ[P] P[R | m]`. -/
theorem covariance_eq_variance_of_ae_eq_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R R_fix : Ω → ℝ}
    (hR : MemLp R 2 P) (h_mart : R_fix =ᵐ[P] P[R | m]) :
    cov[R, R_fix; P] = Var[R_fix; P] := by
  have hcov : cov[R, R_fix; P] = cov[R, P[R | m]; P] := by
    simp only [covariance]
    rw [integral_congr_ae h_mart]
    refine integral_congr_ae ?_
    filter_upwards [h_mart] with ω hω
    rw [hω]
  rw [hcov, covariance_self_condExp hm P hR, variance_congr h_mart]

/-- Pythagorean variance decomposition for conditional expectation:
`Var[R - P[R | m]] = Var[R] - Var[P[R | m]]`, coinciding with `∫ (R - P[R | m])^2 dP`. -/
theorem variance_sub_condExp_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) :
    Var[R - P[R | m]; P] = Var[R; P] - Var[P[R | m]; P] ∧
      ∫ ω, (R ω - P[R | m] ω) ^ 2 ∂P = Var[R; P] - Var[P[R | m]; P] := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hR_fix : MemLp (P[R | m]) 2 P := memLp_two_condExp P hR
  have h_var : Var[R - P[R | m]; P] = Var[R; P] - Var[P[R | m]; P] := by
    rw [variance_sub hR hR_fix, covariance_self_condExp hm P hR]
    ring
  have h_mean : ∫ ω, (R - P[R | m]) ω ∂P = 0 := by
    change ∫ ω, R ω - P[R | m] ω ∂P = 0
    rw [integral_sub (hR.integrable one_le_two) (hR_fix.integrable one_le_two),
      integral_condExp hm, sub_self]
  refine ⟨h_var, ?_⟩
  rw [← h_var, variance_of_integral_eq_zero (hR.sub hR_fix).aemeasurable h_mean]
  rfl

/-- Conditional expectation contracts variance: `Var[P[R | m]] ≤ Var[R]`. -/
theorem variance_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) :
    Var[P[R | m]; P] ≤ Var[R; P] := by
  have h_eq := (variance_sub_condExp_eq hm P hR).1
  linarith [variance_nonneg (R - P[R | m]) P]

/-- Martingale correlation formula in variance form: if `R_fix =ᵐ[P] P[R | m]` and both
variances are positive, the Pearson correlation equals `√Var[R_fix] / √Var[R]` and lies in
`(0, 1]`. -/
theorem martingaleCorrelation_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R R_fix : Ω → ℝ}
    (hR : MemLp R 2 P) (h_mart : R_fix =ᵐ[P] P[R | m])
    (hvar_s : 0 < Var[R; P]) (hvar_fix : 0 < Var[R_fix; P]) :
    cov[R, R_fix; P] / (√Var[R; P] * √Var[R_fix; P]) = √Var[R_fix; P] / √Var[R; P] ∧
      0 < cov[R, R_fix; P] / (√Var[R; P] * √Var[R_fix; P]) ∧
      cov[R, R_fix; P] / (√Var[R; P] * √Var[R_fix; P]) ≤ 1 := by
  have hcov : cov[R, R_fix; P] = Var[R_fix; P] :=
    covariance_eq_variance_of_ae_eq_condExp hm P hR h_mart
  have h_sqrt_s : 0 < √Var[R; P] := Real.sqrt_pos.mpr hvar_s
  have h_sqrt_fix : 0 < √Var[R_fix; P] := Real.sqrt_pos.mpr hvar_fix
  have h_eq : cov[R, R_fix; P] / (√Var[R; P] * √Var[R_fix; P]) = √Var[R_fix; P] / √Var[R; P] := by
    rw [hcov]
    nth_rw 1 [← Real.mul_self_sqrt hvar_fix.le]
    field_simp
  have h_le : Var[R_fix; P] ≤ Var[R; P] := by
    rw [variance_congr h_mart]
    exact variance_condExp_le hm P hR
  refine ⟨h_eq, ?_, ?_⟩
  · rw [h_eq]
    exact div_pos h_sqrt_fix h_sqrt_s
  · rw [h_eq, div_le_one h_sqrt_s]
    exact Real.sqrt_le_sqrt h_le

/-- Martingale correlation theorem in annualized implied-volatility parametrization: if
`Var[R; P] = vol_s ^ 2 * T_s` and `Var[R_fix; P] = vol_fix ^ 2 * T_fix`, then the correlation
equals `vol_fix * √T_fix / (vol_s * √T_s)`. -/
theorem martingaleCorrelation_vol_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [IsProbabilityMeasure P] {R R_fix : Ω → ℝ}
    (hR : MemLp R 2 P) (h_mart : R_fix =ᵐ[P] P[R | m])
    {T_fix T_s vol_fix vol_s : ℝ}
    (hT_fix : 0 < T_fix) (hT_s : 0 < T_s) (hvol_fix : 0 < vol_fix) (hvol_s : 0 < vol_s)
    (hvar_s : Var[R; P] = vol_s ^ 2 * T_s) (hvar_fix : Var[R_fix; P] = vol_fix ^ 2 * T_fix) :
    cov[R, R_fix; P] / (√Var[R; P] * √Var[R_fix; P]) =
        vol_fix * √T_fix / (vol_s * √T_s) ∧
      cov[R, R_fix; P] / (vol_s * vol_fix * √(T_fix * T_s)) =
        vol_fix * √T_fix / (vol_s * √T_s) := by
  have hvar_s_pos : 0 < Var[R; P] := by rw [hvar_s]; positivity
  have hvar_fix_pos : 0 < Var[R_fix; P] := by rw [hvar_fix]; positivity
  have hs_eq : √Var[R; P] = vol_s * √T_s := by
    rw [hvar_s, Real.sqrt_mul (sq_nonneg vol_s), Real.sqrt_sq hvol_s.le]
  have hfix_eq : √Var[R_fix; P] = vol_fix * √T_fix := by
    rw [hvar_fix, Real.sqrt_mul (sq_nonneg vol_fix), Real.sqrt_sq hvol_fix.le]
  have h1 := (martingaleCorrelation_eq hm P hR h_mart hvar_s_pos hvar_fix_pos).1
  refine ⟨by simpa only [hs_eq, hfix_eq] using h1, ?_⟩
  rw [covariance_eq_variance_of_ae_eq_condExp hm P hR h_mart, hvar_fix, Real.sqrt_mul hT_fix.le]
  nth_rw 1 [← Real.mul_self_sqrt hT_fix.le]
  field_simp

/-! ### 3. Univariate Bachelier Formula and Zero-Volatility Limit -/

/-- Derivative of the univariate Gaussian density `gaussianPDFReal μ v` for `v ≠ 0`. -/
theorem hasDerivAt_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-(t - μ) / (v : ℝ) * gaussianPDFReal μ v t) t := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : HasDerivAt (fun x : ℝ ↦ x - μ) 1 t := (hasDerivAt_id t).sub_const μ
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - μ) ^ 2) (2 * (t - μ)) t := by
    simpa using h1.fun_pow 2
  have h3 : HasDerivAt (fun x : ℝ ↦ -(x - μ) ^ 2 / (2 * (v : ℝ)))
      (-(2 * (t - μ)) / (2 * (v : ℝ))) t :=
    h2.neg.div_const (2 * (v : ℝ))
  have h4 := h3.exp.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
  have h_eq : (fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ)))) = gaussianPDFReal μ v := by
    ext x
    rw [gaussianPDFReal_def]
  rw [h_eq] at h4
  convert h4 using 1
  rw [gaussianPDFReal_def]
  field_simp

private lemma hasDerivAt_neg_var_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(v : ℝ) * gaussianPDFReal μ v x)
      ((t - μ) * gaussianPDFReal μ v t) t := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  convert (hasDerivAt_gaussianPDFReal μ hv t).const_mul (-(v : ℝ)) using 1
  field_simp

/-- The univariate Gaussian density vanishes at `+∞` whenever `v ≠ 0`. -/
theorem tendsto_gaussianPDFReal_atTop (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal μ v) atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h_sub : Tendsto (fun t : ℝ ↦ t - μ) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (f := id) (l := atTop) (-μ) tendsto_id
  have h_sq : Tendsto (fun t : ℝ ↦ (t - μ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h_sub
  have h_neg : Tendsto (fun t : ℝ ↦ -(t - μ) ^ 2 / (2 * (v : ℝ))) atTop atBot := by
    have hmul := Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (inv_pos.mpr (by positivity : 0 < 2 * (v : ℝ)))) h_sq
    refine hmul.congr fun t ↦ ?_
    ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - μ) ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_neg
  have hmul := hexp.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [mul_zero] at hmul
  simpa only [gaussianPDFReal_def] using hmul

/-- `t ↦ t * gaussianPDFReal μ v t` is Lebesgue integrable on `ℝ`. -/
theorem integrable_id_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ t * gaussianPDFReal μ v t) := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianPDFReal_zero_var]
  have h_id : Integrable (id : ℝ → ℝ) (gaussianReal μ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h_id
  refine h_id.congr (ae_of_all _ fun t ↦ ?_)
  simp [toReal_gaussianPDF]

/-- `t ↦ (t - K) * gaussianPDFReal μ v t` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sub_mul_gaussianPDFReal (μ K : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ (t - K) * gaussianPDFReal μ v t) := by
  have h : (fun t : ℝ ↦ (t - K) * gaussianPDFReal μ v t) =
      fun t ↦ t * gaussianPDFReal μ v t - K * gaussianPDFReal μ v t := by
    ext t
    ring
  rw [h]
  exact (integrable_id_mul_gaussianPDFReal μ v).sub ((integrable_gaussianPDFReal μ v).const_mul K)

/-- `t ↦ swaptionPayoff ω K t * gaussianPDFReal μ v t` is Lebesgue integrable on `ℝ`. -/
theorem integrable_swaptionPayoff_mul_gaussianPDFReal (ω K μ : ℝ) (v : ℝ≥0) :
    Integrable (fun t : ℝ ↦ swaptionPayoff ω K t * gaussianPDFReal μ v t) := by
  have h_dom : Integrable (fun t : ℝ ↦ |ω| * ‖(t - K) * gaussianPDFReal μ v t‖) :=
    (integrable_sub_mul_gaussianPDFReal μ K v).norm.const_mul |ω|
  have h_meas : Measurable (fun t : ℝ ↦ swaptionPayoff ω K t * gaussianPDFReal μ v t) := by
    simp only [swaptionPayoff_def]
    fun_prop
  refine h_dom.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (swaptionPayoff_nonneg ω K t)
    (gaussianPDFReal_nonneg μ v t)), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg μ v t), swaptionPayoff_apply]
  have hmax : max (ω * (t - K)) 0 ≤ |ω| * |t - K| := by
    refine max_le ?_ (by positivity)
    rw [← abs_mul]
    exact le_abs_self _
  calc
    max (ω * (t - K)) 0 * gaussianPDFReal μ v t
        ≤ (|ω| * |t - K|) * gaussianPDFReal μ v t :=
          mul_le_mul_of_nonneg_right hmax (gaussianPDFReal_nonneg μ v t)
    _ = |ω| * (|t - K| * gaussianPDFReal μ v t) := by ring

/-- First-moment upper tail of a univariate Gaussian density:
`∫ t in Ioi K, (t - μ) * gaussianPDFReal μ v t = v * gaussianPDFReal μ v K`. -/
theorem integral_Ioi_sub_mul_gaussianPDFReal (μ K : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ t in Ioi K, (t - μ) * gaussianPDFReal μ v t) = (v : ℝ) * gaussianPDFReal μ v K := by
  have hlim : Tendsto (fun x : ℝ ↦ -(v : ℝ) * gaussianPDFReal μ v x) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atTop μ hv).const_mul (-(v : ℝ))
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := K)
    (fun t _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal μ hv t)
    (integrable_sub_mul_gaussianPDFReal μ μ v).integrableOn hlim
  linarith

private lemma sq_mul_gaussianPDFReal_eq_stdNormalPDF (μ K : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (v : ℝ) * gaussianPDFReal μ v K = σ * stdNormalPDF ((μ - K) / σ) := by
  intro v
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have h_std : stdNormalPDF ((μ - K) / σ) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((μ - K) / σ) ^ 2 / 2) := by
    rw [stdNormalPDF_def, gaussianPDFReal_def]
    simp [sub_zero]
  rw [h_std, gaussianPDFReal_def]
  dsimp only
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hv_coe, hsqrt]
  have hexp : -(K - μ) ^ 2 / (2 * σ ^ 2) = -((μ - K) / σ) ^ 2 / 2 := by
    field_simp
    ring
  rw [hexp]
  field_simp

private theorem integral_swaptionPayoff_one_mul_gaussianPDFReal (μ K : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    (∫ t : ℝ, swaptionPayoff 1 K t * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t) =
      bachelierPrice μ K σ 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' this
  have hind : (fun t : ℝ ↦ swaptionPayoff 1 K t * gaussianPDFReal μ v t) =
      (Ioi K).indicator (fun t : ℝ ↦ (t - K) * gaussianPDFReal μ v t) := by
    ext t
    rw [swaptionPayoff_apply, one_mul]
    by_cases ht : K < t
    · have hsub : 0 ≤ t - K := sub_nonneg.mpr ht.le
      simp [ht, max_eq_left hsub]
    · have hsub : t - K ≤ 0 := sub_nonpos.mpr (not_lt.mp ht)
      simp [ht, max_eq_right hsub]
  rw [hind, integral_indicator measurableSet_Ioi]
  have hdecomp : (fun t : ℝ ↦ (t - K) * gaussianPDFReal μ v t) =
      fun t ↦ (t - μ) * gaussianPDFReal μ v t + (μ - K) * gaussianPDFReal μ v t := by
    ext t
    ring
  rw [hdecomp, integral_add (integrable_sub_mul_gaussianPDFReal μ μ v).integrableOn
    ((integrable_gaussianPDFReal μ v).const_mul (μ - K)).integrableOn,
    integral_const_mul, integral_Ioi_sub_mul_gaussianPDFReal μ K hv,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf μ hv K,
    sq_mul_gaussianPDFReal_eq_stdNormalPDF μ K hσ, bachelierPrice_def, stdNormalCDF_def]
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [hsqrt_v, one_mul]
  ring

/-- Fundamental univariate Gaussian-Bachelier identity: for `σ > 0` and `ω ∈ {1, -1}`,
the Gaussian expectation of `swaptionPayoff ω K` equals `bachelierPrice μ K σ ω`. -/
theorem integral_swaptionPayoff_mul_gaussianPDFReal (μ K : ℝ) {σ ω : ℝ}
    (hσ : 0 < σ) (hω : ω = 1 ∨ ω = -1) :
    (∫ t : ℝ, swaptionPayoff ω K t * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t) =
      bachelierPrice μ K σ ω := by
  rcases hω with rfl | rfl
  · exact integral_swaptionPayoff_one_mul_gaussianPDFReal μ K hσ
  · let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hv : v ≠ 0 := by
      intro h
      have : (v : ℝ) = 0 := congrArg NNReal.toReal h
      exact (sq_pos_of_pos hσ).ne' this
    have hpcp : (fun t : ℝ ↦ swaptionPayoff (-1) K t * gaussianPDFReal μ v t) =
        fun t ↦
          swaptionPayoff 1 K t * gaussianPDFReal μ v t - (t - K) * gaussianPDFReal μ v t := by
      ext t
      rw [swaptionPayoff_apply, swaptionPayoff_apply, one_mul, neg_one_mul]
      rcases le_total K t with ht | ht
      · have h1 : max (t - K) 0 = t - K := max_eq_left (sub_nonneg.mpr ht)
        have h2 : max (-(t - K)) 0 = 0 := max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr ht))
        rw [h1, h2]
        ring
      · have h1 : max (t - K) 0 = 0 := max_eq_right (sub_nonpos.mpr ht)
        have h2 : max (-(t - K)) 0 = -(t - K) := max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr ht))
        rw [h1, h2]
        ring
    have h_mean : ∫ t : ℝ, (t - K) * gaussianPDFReal μ v t = μ - K := by
      have h_eq : (fun t : ℝ ↦ (t - K) * gaussianPDFReal μ v t) =
          fun t ↦ gaussianPDFReal μ v t • (t - K) := by
        ext t
        rw [smul_eq_mul, mul_comm]
      rw [h_eq, ← integral_gaussianReal_eq_integral_smul hv]
      have h_id : Integrable (fun t : ℝ ↦ t) (gaussianReal μ v) :=
        memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
      rw [integral_sub h_id (integrable_const K), integral_const, probReal_univ, one_smul,
        integral_id_gaussianReal]
    rw [hpcp, integral_sub (integrable_swaptionPayoff_mul_gaussianPDFReal 1 K μ v)
      (integrable_sub_mul_gaussianPDFReal μ K v),
      integral_swaptionPayoff_one_mul_gaussianPDFReal μ K hσ, h_mean]
    linarith [bachelierPrice_put_call_parity μ K σ]

/-- Expectation of `swaptionPayoff ω K` under `gaussianReal μ (σ ^ 2)` equals
`bachelierPrice μ K σ ω`. -/
theorem integral_swaptionPayoff_gaussianReal (μ K : ℝ) {σ ω : ℝ}
    (hσ : 0 < σ) (hω : ω = 1 ∨ ω = -1) :
    (∫ t : ℝ, swaptionPayoff ω K t ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)) =
      bachelierPrice μ K σ ω := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' this
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal μ v _)]
  exact integral_swaptionPayoff_mul_gaussianPDFReal μ K hσ hω

private lemma tendsto_mul_stdNormalPDF_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ * stdNormalPDF (c / σ)) (𝓝[>] 0) (𝓝 0) := by
  have h_bound : ∀ σ : ℝ, ‖σ * stdNormalPDF (c / σ)‖ ≤ ‖σ‖ * (√(2 * Real.pi))⁻¹ := by
    intro σ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (stdNormalPDF_pos (c / σ)).le, stdNormalPDF_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)
    have hexp : Real.exp (-(c / σ) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num))
    simpa [mul_one] using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h_bound ?_
  have h_id : Tendsto (fun σ : ℝ ↦ ‖σ‖ * (√(2 * Real.pi))⁻¹) (𝓝[>] 0)
      (𝓝 (‖(0 : ℝ)‖ * (√(2 * Real.pi))⁻¹)) :=
    ((continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
  simpa using h_id

/-- Zero-volatility limit of `bachelierPrice`: as `σ → 0^+`, `bachelierPrice F K σ ω` converges
to the intrinsic payoff `max (ω * (F - K)) 0`. -/
theorem tendsto_bachelierPrice_nhdsWithin_zero (F K ω : ℝ) :
    Tendsto (fun σ : ℝ ↦ bachelierPrice F K σ ω) (𝓝[>] 0) (𝓝 (max (ω * (F - K)) 0)) := by
  simp_rw [bachelierPrice_def]
  have h2 := tendsto_mul_stdNormalPDF_nhdsWithin_zero (F - K)
  set a : ℝ := ω * (F - K)
  have h1 : Tendsto (fun σ : ℝ ↦ a * stdNormalCDF (a / σ)) (𝓝[>] 0) (𝓝 (max a 0)) := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hmax : max a 0 = 0 := max_eq_right ha.le
      have hdiv : Tendsto (fun σ : ℝ ↦ a / σ) (𝓝[>] 0) atBot := by
        have h_inv : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg ha h_inv
      have hcdf : Tendsto (fun σ : ℝ ↦ stdNormalCDF (a / σ)) (𝓝[>] 0) (𝓝 0) := by
        simp_rw [stdNormalCDF_def]
        exact (ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)).comp hdiv
      rw [hmax]
      simpa using hcdf.const_mul a
    · rw [ha]
      simp
    · have hmax : max a 0 = a := max_eq_left ha.le
      have hdiv : Tendsto (fun σ : ℝ ↦ a / σ) (𝓝[>] 0) atTop := by
        have h_inv : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop ha h_inv
      have hcdf : Tendsto (fun σ : ℝ ↦ stdNormalCDF (a / σ)) (𝓝[>] 0) (𝓝 1) := by
        simp_rw [stdNormalCDF_def]
        exact (ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)).comp hdiv
      rw [hmax]
      simpa using hcdf.const_mul a
  simpa using h1.add h2

/-- Zero-volatility limit at zero forward spread (`σ_x = σ_z` case):
`bachelierPrice 0 K σ ω → max (-ω * K) 0` as `σ → 0^+`. -/
theorem tendsto_bachelierPrice_zero_nhdsWithin_zero (K ω : ℝ) :
    Tendsto (fun σ : ℝ ↦ bachelierPrice 0 K σ ω) (𝓝[>] 0) (𝓝 (max (-ω * K) 0)) := by
  have h := tendsto_bachelierPrice_nhdsWithin_zero 0 K ω
  have ha : ω * (0 - K) = -ω * K := by ring
  rwa [ha] at h

/-! ### 4. Gaussian Relative-Strike Swaption Theorem -/

private lemma abs_div_lt_one_of_pos_lt {σ_z σ_x : ℝ} (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) :
    |σ_z / σ_x| < 1 := by
  have hσ_x : 0 < σ_x := hσ_z.trans hσ_zx
  rw [abs_of_pos (div_pos hσ_z hσ_x), div_lt_one hσ_x]
  exact hσ_zx

/-- Bivariate Gaussian density factorization at martingale correlation `ρ = σ_z / σ_x`:
`bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) x z =
  gaussianPDFReal 0 (σ_x ^ 2 - σ_z ^ 2) (x - z) * gaussianPDFReal 0 (σ_z ^ 2) z`. -/
theorem bivariateGaussianPDF_martingaleCorr_eq_mul {σ_x σ_z : ℝ}
    (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) (x z : ℝ) :
    bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) x z =
      gaussianPDFReal 0 ⟨σ_x ^ 2 - σ_z ^ 2, by nlinarith⟩ (x - z) *
        gaussianPDFReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩ z := by
  have hσ_x : 0 < σ_x := hσ_z.trans hσ_zx
  have hρ : |σ_z / σ_x| < 1 := abs_div_lt_one_of_pos_lt hσ_z hσ_zx
  have h_diff_pos : 0 < σ_x ^ 2 - σ_z ^ 2 := by nlinarith
  have h_one_sub : 0 < 1 - (σ_z / σ_x) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (σ_z / σ_x)]
  let v_diff : ℝ≥0 := ⟨σ_x ^ 2 - σ_z ^ 2, by nlinarith⟩
  let v_z : ℝ≥0 := ⟨σ_z ^ 2, sq_nonneg σ_z⟩
  have hv_diff_coe : (v_diff : ℝ) = σ_x ^ 2 - σ_z ^ 2 := rfl
  have hv_z_coe : (v_z : ℝ) = σ_z ^ 2 := rfl
  change bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) x z =
    gaussianPDFReal 0 v_diff (x - z) * gaussianPDFReal 0 v_z z
  rw [bivariateGaussianPDF_of_abs_lt_one 0 0 hσ_x hσ_z hρ x z,
    gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [hv_diff_coe, hv_z_coe]
  simp only [sub_zero]
  have h_sqrt_one_sub : σ_x * √(1 - (σ_z / σ_x) ^ 2) = √(σ_x ^ 2 - σ_z ^ 2) := by
    calc
      σ_x * √(1 - (σ_z / σ_x) ^ 2)
          = √(σ_x ^ 2) * √(1 - (σ_z / σ_x) ^ 2) := by rw [Real.sqrt_sq hσ_x.le]
      _ = √(σ_x ^ 2 * (1 - (σ_z / σ_x) ^ 2)) := (Real.sqrt_mul (sq_nonneg σ_x) _).symm
      _ = √(σ_x ^ 2 - σ_z ^ 2) := by
            congr 1
            field_simp
  have h_pref : (2 * Real.pi * σ_x * σ_z * √(1 - (σ_z / σ_x) ^ 2))⁻¹ =
      (√(2 * Real.pi * (σ_x ^ 2 - σ_z ^ 2)))⁻¹ * (√(2 * Real.pi * σ_z ^ 2))⁻¹ := by
    have h_mul : √(2 * Real.pi * (σ_x ^ 2 - σ_z ^ 2)) * √(2 * Real.pi * σ_z ^ 2) =
        2 * Real.pi * σ_x * σ_z * √(1 - (σ_z / σ_x) ^ 2) := by
      rw [Real.sqrt_mul (by positivity) (σ_x ^ 2 - σ_z ^ 2),
        Real.sqrt_mul (by positivity) (σ_z ^ 2),
        Real.sqrt_sq hσ_z.le]
      calc
        √(2 * Real.pi) * √(σ_x ^ 2 - σ_z ^ 2) * (√(2 * Real.pi) * σ_z)
            = (√(2 * Real.pi) * √(2 * Real.pi)) * σ_z * √(σ_x ^ 2 - σ_z ^ 2) := by ring
        _ = 2 * Real.pi * σ_z * √(σ_x ^ 2 - σ_z ^ 2) := by
              rw [Real.mul_self_sqrt (by positivity)]
        _ = 2 * Real.pi * (σ_x * √(1 - (σ_z / σ_x) ^ 2)) * σ_z := by rw [← h_sqrt_one_sub]; ring
        _ = 2 * Real.pi * σ_x * σ_z * √(1 - (σ_z / σ_x) ^ 2) := by ring
    rw [← mul_inv, h_mul]
  have h_exp_arg :
      -(x ^ 2 - 2 * (σ_z / σ_x) * (σ_x / σ_z) * x * z + (σ_x ^ 2 / σ_z ^ 2) * z ^ 2) /
          (2 * (1 - (σ_z / σ_x) ^ 2) * σ_x ^ 2) =
        -(x - z) ^ 2 / (2 * (σ_x ^ 2 - σ_z ^ 2)) + -z ^ 2 / (2 * σ_z ^ 2) := by
    have hσ_x_ne : σ_x ≠ 0 := hσ_x.ne'
    have hσ_z_ne : σ_z ≠ 0 := hσ_z.ne'
    have hdiff_ne : σ_x ^ 2 - σ_z ^ 2 ≠ 0 := h_diff_pos.ne'
    have h1_ne : 1 - (σ_z / σ_x) ^ 2 ≠ 0 := h_one_sub.ne'
    field_simp
    ring
  rw [h_pref, h_exp_arg, Real.exp_add]
  ring

/-- The integrand `(x, z) ↦ swaptionPayoff ω K (x - z) * bivariateGaussianPDF 0 0 σ_x σ_z ρ x z`
at `ρ = σ_z / σ_x` is integrable over `ℝ × ℝ` for `0 < σ_z < σ_x`. -/
theorem integrable_swaptionPayoff_sub_mul_bivariateGaussianPDF (ω K : ℝ) {σ_x σ_z : ℝ}
    (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) :
    Integrable fun p : ℝ × ℝ ↦
      swaptionPayoff ω K (p.1 - p.2) *
        bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) p.1 p.2 := by
  let v_diff : ℝ≥0 := ⟨σ_x ^ 2 - σ_z ^ 2, by nlinarith⟩
  let v_z : ℝ≥0 := ⟨σ_z ^ 2, sq_nonneg σ_z⟩
  have h_eq : (fun p : ℝ × ℝ ↦ swaptionPayoff ω K (p.1 - p.2) *
      bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) p.1 p.2) =
      fun p : ℝ × ℝ ↦ (swaptionPayoff ω K (p.1 - p.2) *
        gaussianPDFReal 0 v_diff (p.1 - p.2)) * gaussianPDFReal 0 v_z p.2 := by
    ext ⟨x, z⟩
    rw [bivariateGaussianPDF_martingaleCorr_eq_mul hσ_z hσ_zx x z, mul_assoc]
  rw [h_eq, Measure.volume_eq_prod]
  have h_meas : Measurable (fun p : ℝ × ℝ ↦ (swaptionPayoff ω K (p.1 - p.2) *
      gaussianPDFReal 0 v_diff (p.1 - p.2)) * gaussianPDFReal 0 v_z p.2) := by
    simp only [swaptionPayoff_def]
    fun_prop
  refine (integrable_prod_iff' h_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
  · have h_f : Integrable (fun t : ℝ ↦ swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) :=
      integrable_swaptionPayoff_mul_gaussianPDFReal ω K 0 v_diff
    exact (h_f.comp_sub_right z).mul_const (gaussianPDFReal 0 v_z z)
  · have h_row : (fun z : ℝ ↦ ∫ x : ℝ, ‖(swaptionPayoff ω K (x - z) *
        gaussianPDFReal 0 v_diff (x - z)) * gaussianPDFReal 0 v_z z‖) =
        fun z : ℝ ↦ (∫ t : ℝ, swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) *
          gaussianPDFReal 0 v_z z := by
      ext z
      have h_nn : ∀ x : ℝ, ‖(swaptionPayoff ω K (x - z) * gaussianPDFReal 0 v_diff (x - z)) *
          gaussianPDFReal 0 v_z z‖ = (swaptionPayoff ω K (x - z) *
            gaussianPDFReal 0 v_diff (x - z)) * gaussianPDFReal 0 v_z z := fun x ↦
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (swaptionPayoff_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _)) (gaussianPDFReal_nonneg _ _ _))
      simp_rw [h_nn, integral_mul_const]
      congr 1
      exact MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun t ↦ swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) z
    rw [h_row]
    exact (integrable_gaussianPDFReal 0 v_z).const_mul _

/-- Centered bivariate Gaussian relative-strike integral identity: for `0 < σ_z < σ_x` and
`ω ∈ {1, -1}`, integrating `swaptionPayoff ω K (x - z)` against
`bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x)` yields
`bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω`. -/
theorem integral_swaptionPayoff_sub_bivariateGaussianPDF (K : ℝ) {σ_x σ_z ω : ℝ}
    (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) (hω : ω = 1 ∨ ω = -1) :
    (∫ p : ℝ × ℝ, swaptionPayoff ω K (p.1 - p.2) *
        bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) p.1 p.2) =
      bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω := by
  let v_diff : ℝ≥0 := ⟨σ_x ^ 2 - σ_z ^ 2, by nlinarith⟩
  let v_z : ℝ≥0 := ⟨σ_z ^ 2, sq_nonneg σ_z⟩
  have hv_z : v_z ≠ 0 := by
    intro h
    have : (v_z : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ_z).ne' this
  have h_diff_pos : 0 < σ_x ^ 2 - σ_z ^ 2 := by nlinarith
  have h_sqrt_pos : 0 < √(σ_x ^ 2 - σ_z ^ 2) := Real.sqrt_pos.mpr h_diff_pos
  have hv_diff_sq : (⟨(√(σ_x ^ 2 - σ_z ^ 2)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v_diff := by
    ext
    exact Real.sq_sqrt h_diff_pos.le
  have h_int := integrable_swaptionPayoff_sub_mul_bivariateGaussianPDF ω K hσ_z hσ_zx
  rw [Measure.volume_eq_prod] at h_int ⊢
  calc
    (∫ p : ℝ × ℝ, swaptionPayoff ω K (p.1 - p.2) *
        bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) p.1 p.2 ∂(volume.prod volume))
        = ∫ z : ℝ, ∫ x : ℝ, swaptionPayoff ω K (x - z) *
            bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) x z :=
          integral_prod_symm _ h_int
    _ = ∫ z : ℝ, (∫ x : ℝ, swaptionPayoff ω K (x - z) *
            gaussianPDFReal 0 v_diff (x - z)) * gaussianPDFReal 0 v_z z := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have h_eq : (fun x : ℝ ↦ swaptionPayoff ω K (x - z) *
              bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) x z) =
              fun x : ℝ ↦ (swaptionPayoff ω K (x - z) * gaussianPDFReal 0 v_diff (x - z)) *
                gaussianPDFReal 0 v_z z := by
            ext x
            rw [bivariateGaussianPDF_martingaleCorr_eq_mul hσ_z hσ_zx x z, mul_assoc]
          rw [h_eq, integral_mul_const]
    _ = ∫ z : ℝ, (∫ t : ℝ, swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) *
            gaussianPDFReal 0 v_z z := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          congr 1
          exact MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun t ↦ swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) z
    _ = (∫ t : ℝ, swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t) *
          ∫ z : ℝ, gaussianPDFReal 0 v_z z :=
          integral_const_mul _ _
    _ = ∫ t : ℝ, swaptionPayoff ω K t * gaussianPDFReal 0 v_diff t := by
          rw [integral_gaussianPDFReal_eq_one 0 hv_z, mul_one]
    _ = bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω := by
          rw [← hv_diff_sq]
          exact integral_swaptionPayoff_mul_gaussianPDFReal 0 K h_sqrt_pos hω

/-- Equal-mean invariance of the Gaussian relative-strike swaption integral: shifting both swap
rates by a common forward mean `μ` preserves the Bachelier valuation
`bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω`. -/
theorem integral_swaptionPayoff_sub_bivariateGaussianPDF_of_mean (μ K : ℝ) {σ_x σ_z ω : ℝ}
    (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) (hω : ω = 1 ∨ ω = -1) :
    (∫ p : ℝ × ℝ, swaptionPayoff ω K (p.1 - p.2) *
        bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) p.1 p.2) =
      bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω := by
  have hσ_x : 0 < σ_x := hσ_z.trans hσ_zx
  have h_shift : ∀ x z : ℝ,
      bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) x z =
        bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) (x - μ) (z - μ) := by
    intro x z
    simp only [bivariateGaussianPDF_def, sub_zero]
  have h_diff : ∀ x z : ℝ, swaptionPayoff ω K (x - z) =
      swaptionPayoff ω K ((x - μ) - (z - μ)) := by
    intro x z
    congr 1
    ring
  let g : ℝ × ℝ → ℝ := fun p ↦
    swaptionPayoff ω K (p.1 - p.2) * bivariateGaussianPDF 0 0 σ_x σ_z (σ_z / σ_x) p.1 p.2
  have h_integrand : (fun p : ℝ × ℝ ↦ swaptionPayoff ω K (p.1 - p.2) *
      bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) p.1 p.2) =
      fun p : ℝ × ℝ ↦ g (p.1 - μ, p.2 - μ) := by
    ext ⟨x, z⟩
    dsimp [g]
    rw [h_shift x z, h_diff x z]
  have h_int₀ : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_swaptionPayoff_sub_mul_bivariateGaussianPDF ω K hσ_z hσ_zx
  have h_meas_sub : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (p.1 - μ, p.2 - μ))
      (volume.prod volume) := by
    have h_meas_g : Measurable (fun p : ℝ × ℝ ↦ g (p.1 - μ, p.2 - μ)) := by
      simp only [g, swaptionPayoff_def, bivariateGaussianPDF_def, sub_zero]
      fun_prop
    exact h_meas_g.aestronglyMeasurable
  have h_int_sub : Integrable (fun p : ℝ × ℝ ↦ g (p.1 - μ, p.2 - μ)) (volume.prod volume) := by
    refine (integrable_prod_iff h_meas_sub).mpr ⟨?_, ?_⟩
    · have h_row : ∀ᵐ x' ∂volume, Integrable (fun z' : ℝ ↦ g (x', z')) volume :=
        h_int₀.prod_right_ae
      have h_mp : MeasurePreserving (fun x : ℝ ↦ x - μ) volume volume :=
        measurePreserving_sub_right volume μ
      filter_upwards [h_mp.quasiMeasurePreserving.ae h_row] with x hx
      exact hx.comp_sub_right μ
    · have h_norm_eq : (fun x : ℝ ↦ ∫ z : ℝ, ‖g (x - μ, z - μ)‖) =
          fun x : ℝ ↦ ∫ z' : ℝ, ‖g (x - μ, z')‖ := by
        ext x
        exact MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun z' ↦ ‖g (x - μ, z')‖) μ
      rw [h_norm_eq]
      exact h_int₀.integral_norm_prod_left.comp_sub_right μ
  rw [h_integrand, Measure.volume_eq_prod]
  calc
    (∫ p : ℝ × ℝ, g (p.1 - μ, p.2 - μ) ∂(volume.prod volume))
        = ∫ x : ℝ, ∫ z : ℝ, g (x - μ, z - μ) := integral_prod _ h_int_sub
    _ = ∫ x : ℝ, ∫ z' : ℝ, g (x - μ, z') := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          exact MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun z' ↦ g (x - μ, z')) μ
    _ = ∫ x' : ℝ, ∫ z' : ℝ, g (x', z') :=
          MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun x' ↦ ∫ z' : ℝ, g (x', z')) μ
    _ = ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) := (integral_prod _ h_int₀).symm
    _ = bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω := by
          rw [← Measure.volume_eq_prod]
          exact integral_swaptionPayoff_sub_bivariateGaussianPDF K hσ_z hσ_zx hω

/-- Gaussian relative-strike swaption pricing theorem: if `R_fix =ᵐ[P] P[R_s | m_fix]` for
`R_s ∈ L²(P)` with `Var[R_s] = σ_x ^ 2`, `Var[R_fix] = σ_z ^ 2` (`0 < σ_z < σ_x`), and the
joint law of `(R_s, R_fix)` has bivariate Gaussian density with common mean `μ` and Pearson
correlation `ρ = cov[R_s, R_fix] / (√Var[R_s] * √Var[R_fix])`, then the swaption fair value
equals `A_t * bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω`. -/
theorem gaussianRelativeStrike_price_eq {Ω : Type*} {m_fix mΩ : MeasurableSpace Ω}
    (hm_fix : m_fix ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P]
    {R_s R_fix : Ω → ℝ} (hR : MemLp R_s 2 P) (h_mart : R_fix =ᵐ[P] P[R_s | m_fix])
    {μ σ_x σ_z A_t K ω : ℝ} (hσ_z : 0 < σ_z) (hσ_zx : σ_z < σ_x) (hω : ω = 1 ∨ ω = -1)
    (hvar_s : Var[R_s; P] = σ_x ^ 2) (hvar_fix : Var[R_fix; P] = σ_z ^ 2)
    (hlaw : HasLaw (fun x ↦ (R_s x, R_fix x))
      (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (bivariateGaussianPDF μ μ σ_x σ_z
          (cov[R_s, R_fix; P] / (√Var[R_s; P] * √Var[R_fix; P])) p.1 p.2)) P) :
    A_t * ∫ x : Ω, swaptionPayoff ω (R_fix x + K) (R_s x) ∂P =
      A_t * bachelierPrice 0 K √(σ_x ^ 2 - σ_z ^ 2) ω := by
  have hσ_x : 0 < σ_x := hσ_z.trans hσ_zx
  have hvar_s_pos : 0 < Var[R_s; P] := by rw [hvar_s]; positivity
  have hvar_fix_pos : 0 < Var[R_fix; P] := by rw [hvar_fix]; positivity
  have h_corr : cov[R_s, R_fix; P] / (√Var[R_s; P] * √Var[R_fix; P]) = σ_z / σ_x := by
    rw [(martingaleCorrelation_eq hm_fix P hR h_mart hvar_s_pos hvar_fix_pos).1,
      hvar_s, hvar_fix, Real.sqrt_sq hσ_x.le, Real.sqrt_sq hσ_z.le]
  rw [h_corr] at hlaw
  have h_payoff : (fun x : Ω ↦ swaptionPayoff ω (R_fix x + K) (R_s x)) =
      (fun p : ℝ × ℝ ↦ swaptionPayoff ω K (p.1 - p.2)) ∘ (fun x : Ω ↦ (R_s x, R_fix x)) := by
    ext x
    simp only [Function.comp_apply, swaptionPayoff_apply]
    congr 2
    ring
  have h_cont : Continuous (fun p : ℝ × ℝ ↦ swaptionPayoff ω K (p.1 - p.2)) := by
    simp only [swaptionPayoff_def]
    fun_prop
  rw [h_payoff, hlaw.integral_comp h_cont.aestronglyMeasurable]
  have h_dens_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) p.1 p.2)) := by
    simp only [bivariateGaussianPDF_def]
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul h_dens_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_dens_eq :
      (∫ p : ℝ × ℝ,
          (ENNReal.ofReal (bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) p.1 p.2)).toReal •
            swaptionPayoff ω K (p.1 - p.2)) =
        ∫ p : ℝ × ℝ, swaptionPayoff ω K (p.1 - p.2) *
          bivariateGaussianPDF μ μ σ_x σ_z (σ_z / σ_x) p.1 p.2 := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal
      (bivariateGaussianPDF_nonneg μ μ hσ_x.le hσ_z.le _ p.1 p.2), mul_comm]
  rw [h_dens_eq, integral_swaptionPayoff_sub_bivariateGaussianPDF_of_mean μ K hσ_z hσ_zx hω]

/-- When `Var[R_fix; P] = Var[R_s; P]` for a martingale fixing `R_fix =ᵐ[P] P[R_s | m_fix]`,
the residual vanishes almost surely so `R_s =ᵐ[P] R_fix`. -/
theorem ae_eq_of_variance_eq_condExp {Ω : Type*} {m_fix mΩ : MeasurableSpace Ω}
    (hm_fix : m_fix ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P]
    {R_s R_fix : Ω → ℝ} (hR : MemLp R_s 2 P) (h_mart : R_fix =ᵐ[P] P[R_s | m_fix])
    (hvar_eq : Var[R_s; P] = Var[R_fix; P]) :
    R_s =ᵐ[P] R_fix := by
  have hR_fix : MemLp (P[R_s | m_fix]) 2 P := memLp_two_condExp P hR
  have h_int_zero : ∫ ω, (R_s ω - P[R_s | m_fix] ω) ^ 2 ∂P = 0 := by
    rw [(variance_sub_condExp_eq hm_fix P hR).2, ← variance_congr h_mart, hvar_eq, sub_self]
  have h_sq_int : Integrable (fun ω ↦ (R_s ω - P[R_s | m_fix] ω) ^ 2) P :=
    (hR.sub hR_fix).integrable_sq
  have h_sq_ae : (fun ω ↦ (R_s ω - P[R_s | m_fix] ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h_sq_int).mp h_int_zero
  filter_upwards [h_sq_ae, h_mart] with ω hsq hω
  have hsub : R_s ω - P[R_s | m_fix] ω = 0 := sq_eq_zero_iff.mp hsq
  linarith

/-- In the zero residual-variance case (`Var[R_s; P] = Var[R_fix; P]`), the relative-strike
swaption fair value under any sub-σ-algebra `m_t ≤ mΩ` collapses to the deterministic constant
`A_t * max (-ω * K) 0` almost surely (repaired sign). -/
theorem equalVariance_relativeStrike_price_ae {Ω : Type*} {m_t m_fix mΩ : MeasurableSpace Ω}
    (hm_t : m_t ≤ mΩ) (hm_fix : m_fix ≤ mΩ) (P : Measure[mΩ] Ω) [IsProbabilityMeasure P]
    {R_s R_fix : Ω → ℝ} (hR : MemLp R_s 2 P) (h_mart : R_fix =ᵐ[P] P[R_s | m_fix])
    (hvar_eq : Var[R_s; P] = Var[R_fix; P]) (A_t ω K : ℝ) :
    (fun x ↦ A_t * P[fun y ↦ swaptionPayoff ω (R_fix y + K) (R_s y) | m_t] x) =ᵐ[P]
      fun _ ↦ A_t * max (-ω * K) 0 := by
  have h_eq := ae_eq_of_variance_eq_condExp hm_fix P hR h_mart hvar_eq
  have h_payoff : (fun y ↦ swaptionPayoff ω (R_fix y + K) (R_s y)) =ᵐ[P]
      fun _ ↦ max (-ω * K) 0 := by
    filter_upwards [h_eq] with y hy
    rw [hy, swaptionPayoff_atmAtExpiry]
  have hce : P[fun y ↦ swaptionPayoff ω (R_fix y + K) (R_s y) | m_t] =ᵐ[P]
      P[fun _ ↦ max (-ω * K) 0 | m_t] := condExp_congr_ae h_payoff
  rw [condExp_const hm_t (max (-ω * K) 0)] at hce
  filter_upwards [hce] with x hx
  rw [hx]

end

end Papers.arxiv_2510_15984
