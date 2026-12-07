module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Finance.BlackScholes.Greeks

/-!
# Parametric Option Market, Effective Volatility, Penalties, and Naive Benchmark (§4.2)

Formalization of the §4.2 parametric model specification from Paulin Aubert, Etienne Chevalier,
and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §4.2): logistic option arrival
intensities via Mathlib's `Real.sigmoid` (verifying Assumption 2.5), Beta mark second moments
connected to `TauCeti` `betaMeasure`, effective volatility `σ_eff` and Black–Scholes reference
price/delta connected to `TauCeti.BlackScholes` (verifying Assumptions 2.4 and 2.6), activity
incentive penalty, and naive benchmark agent.

## Main declarations

- **Logistic intensities (§4.2)**: `logisticIntensityBid`, `logisticIntensityAsk`,
  `logisticIntensityBid_mem_Icc`, `logisticIntensityAsk_mem_Icc`,
  `logisticIntensityAsk_mul_sub_refPrice_le`, `logisticIntensityBid_mul_refPrice_sub_le`,
  `isAdmissibleOptionIntensities_logistic`.
- **Beta moments & Black–Scholes `σ_eff` (§4.2)**: `betaSecondMoment`,
  `integral_sq_betaMeasure_eq_betaSecondMoment`, `betaSecondMoment_baseline`,
  `midPriceVarianceRate`, `effectiveVolatility`, `effectiveVolatility_eq`, `bsEffectiveRefPrice`,
  `bsEffectiveRefPriceDeriv`, `isLinearGrowthRefPrice_bsEffectiveRefPrice`, `bsEffectiveDelta`,
  `abs_bsEffectiveDelta_le_one`.
- **Penalties & naive benchmark (§4.2)**: `deltaHedgePenalty`,
  `isQuadraticGrowthPenalty_deltaHedgePenalty`,
  `isQuadraticGrowthPenalty_deltaHedgePenalty_bsEffectiveDelta`, `activityBenchmark`,
  `activityIncentivePenalty`, `activityIncentivePenalty_eq_zero_of_ge`,
  `isQuadraticGrowthPenalty_activityIncentivePenalty`, `naiveBidQuote`, `naiveAskQuote`,
  `isAdmissibleQuotePair_naive`, `naiveTargetHedge`, `deltaHedgePenalty_naiveTargetHedge`.

## Source correspondence

- `\label{EQN:market_making_option_intensities}`, `\label{eq:sigma_eff}`,
  `\label{EQN:incentive_pen}` (`main.tex` §4.2, lines 918–1060):
  all declarations in this module. Note that `bsEffectiveDelta` formalizes the option delta under
  fixed `σ_eff` (`main.tex` line 1020), which satisfies the uniform bound `|bsEffectiveDelta| ≤ 1`
  required by Assumption 2.6, whereas `bsEffectiveRefPriceDeriv` gives the literal total partial
  derivative `∂_p b(t, e)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_02518

section ParametricOptionMarket

private lemma real_sigmoid_neg_mul_le_one (u : ℝ) : u * Real.sigmoid (-u) ≤ 1 := by
  rw [Real.sigmoid_def, neg_neg, ← div_eq_mul_inv, div_le_one (by linarith [Real.exp_pos u])]
  linarith [Real.add_one_le_exp u]

/-- Parametric logistic option bid intensity (`\label{EQN:market_making_option_intensities}`)
expressed via Mathlib's `Real.sigmoid`. -/
def logisticIntensityBid (lamBBar kb μb : ℝ) (b : ℝ → MarketState → ℝ)
    (t _α β : ℝ) (e : MarketState) : ℝ :=
  lamBBar * Real.sigmoid (-kb * (b t e - β) + μb)

/-- Function-level unfolding of `logisticIntensityBid`. -/
theorem logisticIntensityBid_def (lamBBar kb μb : ℝ) (b : ℝ → MarketState → ℝ) :
    logisticIntensityBid lamBBar kb μb b =
      fun t _α β e ↦ lamBBar * Real.sigmoid (-kb * (b t e - β) + μb) := by rfl

/-- Pointwise evaluation of `logisticIntensityBid`. -/
@[simp, grind =]
theorem logisticIntensityBid_apply (lamBBar kb μb : ℝ) (b : ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) :
    logisticIntensityBid lamBBar kb μb b t α β e =
      lamBBar * Real.sigmoid (-kb * (b t e - β) + μb) := by rfl

/-- Parametric logistic option ask intensity (`\label{EQN:market_making_option_intensities}`)
expressed via Mathlib's `Real.sigmoid`. -/
def logisticIntensityAsk (lamABar ka μa : ℝ) (b : ℝ → MarketState → ℝ)
    (t α _β : ℝ) (e : MarketState) : ℝ :=
  lamABar * Real.sigmoid (ka * (b t e - α) + μa)

/-- Function-level unfolding of `logisticIntensityAsk`. -/
theorem logisticIntensityAsk_def (lamABar ka μa : ℝ) (b : ℝ → MarketState → ℝ) :
    logisticIntensityAsk lamABar ka μa b =
      fun t α _β e ↦ lamABar * Real.sigmoid (ka * (b t e - α) + μa) := by rfl

/-- Pointwise evaluation of `logisticIntensityAsk`. -/
@[simp, grind =]
theorem logisticIntensityAsk_apply (lamABar ka μa : ℝ) (b : ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) :
    logisticIntensityAsk lamABar ka μa b t α β e =
      lamABar * Real.sigmoid (ka * (b t e - α) + μa) := by rfl

/-- Boundedness `0 ≤ λ^b ≤ lamBBar` of the parametric logistic bid intensity. -/
theorem logisticIntensityBid_mem_Icc {lamBBar : ℝ} (hlamb : 0 ≤ lamBBar) (kb μb : ℝ)
    (b : ℝ → MarketState → ℝ) (t α β : ℝ) (e : MarketState) :
    0 ≤ logisticIntensityBid lamBBar kb μb b t α β e ∧
      logisticIntensityBid lamBBar kb μb b t α β e ≤ lamBBar := by
  have hpos := Real.sigmoid_nonneg (-kb * (b t e - β) + μb)
  have hle := Real.sigmoid_le_one (-kb * (b t e - β) + μb)
  rw [logisticIntensityBid_apply]
  exact ⟨mul_nonneg hlamb hpos, mul_le_of_le_one_right hlamb hle⟩

/-- Boundedness `0 ≤ λ^a ≤ lamABar` of the parametric logistic ask intensity. -/
theorem logisticIntensityAsk_mem_Icc {lamABar : ℝ} (hlama : 0 ≤ lamABar) (ka μa : ℝ)
    (b : ℝ → MarketState → ℝ) (t α β : ℝ) (e : MarketState) :
    0 ≤ logisticIntensityAsk lamABar ka μa b t α β e ∧
      logisticIntensityAsk lamABar ka μa b t α β e ≤ lamABar := by
  have hpos := Real.sigmoid_nonneg (ka * (b t e - α) + μa)
  have hle := Real.sigmoid_le_one (ka * (b t e - α) + μa)
  rw [logisticIntensityAsk_apply]
  exact ⟨mul_nonneg hlama hpos, mul_le_of_le_one_right hlama hle⟩

/-- Uniform upper bound on the expected ask markup rate `λ^a * (α - b)` for `0 < ka`. -/
theorem logisticIntensityAsk_mul_sub_refPrice_le {lamABar ka : ℝ}
    (hlama : 0 ≤ lamABar) (hka : 0 < ka) (μa : ℝ) (b : ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) :
    logisticIntensityAsk lamABar ka μa b t α β e * (α - b t e) ≤ lamABar * (1 + |μa|) / ka := by
  rw [logisticIntensityAsk_apply]
  set u : ℝ := ka * (α - b t e) - μa
  have harg : ka * (b t e - α) + μa = -u := by dsimp [u]; ring
  have hsub : α - b t e = (u + μa) / ka := by
    dsimp [u]; rw [sub_add_cancel, mul_div_cancel_left₀ _ hka.ne']
  have hsig_pos := Real.sigmoid_pos (-u)
  have hsig_lt := Real.sigmoid_lt_one (-u)
  have hu_sig := real_sigmoid_neg_mul_le_one u
  have hμ_sig : μa * Real.sigmoid (-u) ≤ |μa| := by
    nlinarith [le_abs_self μa, abs_nonneg μa, hsig_pos, hsig_lt]
  have hprod : Real.sigmoid (-u) * ((u + μa) / ka) ≤ (1 + |μa|) / ka := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hka]; linarith
  rw [harg, hsub, mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hprod hlama

/-- Uniform upper bound on the expected bid markup rate `λ^b * (b - β)` for `0 < kb`. -/
theorem logisticIntensityBid_mul_refPrice_sub_le {lamBBar kb : ℝ}
    (hlamb : 0 ≤ lamBBar) (hkb : 0 < kb) (μb : ℝ) (b : ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) :
    logisticIntensityBid lamBBar kb μb b t α β e * (b t e - β) ≤ lamBBar * (1 + |μb|) / kb := by
  rw [logisticIntensityBid_apply]
  set u : ℝ := kb * (b t e - β) - μb
  have harg : -kb * (b t e - β) + μb = -u := by dsimp [u]; ring
  have hsub : b t e - β = (u + μb) / kb := by
    dsimp [u]; rw [sub_add_cancel, mul_div_cancel_left₀ _ hkb.ne']
  have hsig_pos := Real.sigmoid_pos (-u)
  have hsig_lt := Real.sigmoid_lt_one (-u)
  have hu_sig := real_sigmoid_neg_mul_le_one u
  have hμ_sig : μb * Real.sigmoid (-u) ≤ |μb| := by
    nlinarith [le_abs_self μb, abs_nonneg μb, hsig_pos, hsig_lt]
  have hprod : Real.sigmoid (-u) * ((u + μb) / kb) ≤ (1 + |μb|) / kb := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hkb]; linarith
  rw [harg, hsub, mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hprod hlamb

/-- Verification of Assumption 2.5 (`IsAdmissibleOptionIntensities`) for the §4.2 parametric
logistic intensities (`main.tex` Eq. 19). -/
theorem isAdmissibleOptionIntensities_logistic {lamBBar lamABar kb ka : ℝ}
    (hlamb : 0 < lamBBar) (hlama : 0 < lamABar) (hkb : 0 < kb) (hka : 0 < ka)
    (μb μa : ℝ) (b : ℝ → MarketState → ℝ) (T : ℝ) :
    IsAdmissibleOptionIntensities
      (logisticIntensityBid lamBBar kb μb b) (logisticIntensityAsk lamABar ka μa b)
      b T lamBBar lamABar (lamABar * (1 + |μa|) / ka + lamBBar * (1 + |μb|) / kb) := by
  rw [isAdmissibleOptionIntensities_iff]
  have hClam : 0 < lamABar * (1 + |μa|) / ka + lamBBar * (1 + |μb|) / kb := by positivity
  refine ⟨hlamb, hlama, hClam, fun t _ α _ β _ e _ ↦ ?_⟩
  rcases logisticIntensityBid_mem_Icc hlamb.le kb μb b t α β e with ⟨hb0, hb1⟩
  rcases logisticIntensityAsk_mem_Icc hlama.le ka μa b t α β e with ⟨ha0, ha1⟩
  refine ⟨hb0, hb1, ha0, ha1, ?_⟩
  have ha_rate := logisticIntensityAsk_mul_sub_refPrice_le hlama.le hka μa b t α β e
  have hb_rate := logisticIntensityBid_mul_refPrice_sub_le hlamb.le hkb μb b t α β e
  have he_nn : 1 ≤ 1 + e.l1Norm := by linarith [e.l1Norm_nonneg]
  have hsum : logisticIntensityAsk lamABar ka μa b t α β e * (α - b t e) -
      logisticIntensityBid lamBBar kb μb b t α β e * (β - b t e) ≤
      lamABar * (1 + |μa|) / ka + lamBBar * (1 + |μb|) / kb := by
    linarith [show -(logisticIntensityBid lamBBar kb μb b t α β e * (β - b t e)) =
      logisticIntensityBid lamBBar kb μb b t α β e * (b t e - β) by ring]
  exact hsum.trans (le_mul_of_one_le_right hClam.le he_nn)

/-- Second moment `𝔼[M²] = a(a + 1) / ((a + b)(a + b + 1))` of `Beta(a, b)` (`main.tex` §4.2). -/
def betaSecondMoment (a b : ℝ) : ℝ := a * (a + 1) / ((a + b) * (a + b + 1))

/-- Function-level unfolding of `betaSecondMoment`. -/
theorem betaSecondMoment_def :
    betaSecondMoment = fun a b : ℝ ↦ a * (a + 1) / ((a + b) * (a + b + 1)) := by rfl

/-- Pointwise evaluation of `betaSecondMoment`. -/
@[simp, grind =]
theorem betaSecondMoment_apply (a b : ℝ) :
    betaSecondMoment a b = a * (a + 1) / ((a + b) * (a + b + 1)) := by rfl

/-- Exact equality between `∫ x, x ^ 2 ∂betaMeasure a b` (`TauCeti`) and `betaSecondMoment`. -/
theorem integral_sq_betaMeasure_eq_betaSecondMoment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ^ 2 ∂betaMeasure a b = betaSecondMoment a b := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb 2, betaSecondMoment_apply,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [one_mul, Nat.cast_zero, add_zero, Nat.cast_one]
  field_simp [(add_pos ha hb).ne', (by linarith : a + b + 1 ≠ 0)]

/-- Non-negativity of `betaSecondMoment a b` for `a, b ≥ 0`. -/
theorem betaSecondMoment_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ betaSecondMoment a b := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rw [betaSecondMoment_apply]
  exact div_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hab (by linarith))

/-- Baseline Beta second moment `betaSecondMoment 2 5 = 3 / 28` (`main.tex` Table 1, line 921). -/
theorem betaSecondMoment_baseline : betaSecondMoment 2 5 = 3 / 28 := by
  rw [betaSecondMoment_apply]; norm_num

/-- Instantaneous variance rate `ν` of the mid-price in the linear book (`main.tex` line 992). -/
def midPriceVarianceRate (lamPlus UA m2Plus lamMinus UB m2Minus : ℝ) : ℝ :=
  (1 / 4) * (lamPlus * UA ^ 2 * m2Plus + lamMinus * UB ^ 2 * m2Minus)

/-- Function-level unfolding of `midPriceVarianceRate`. -/
theorem midPriceVarianceRate_def :
    midPriceVarianceRate = fun lamPlus UA m2Plus lamMinus UB m2Minus : ℝ ↦
      (1 / 4) * (lamPlus * UA ^ 2 * m2Plus + lamMinus * UB ^ 2 * m2Minus) := by rfl

/-- Pointwise evaluation of `midPriceVarianceRate`. -/
@[simp, grind =]
theorem midPriceVarianceRate_apply (lamPlus UA m2Plus lamMinus UB m2Minus : ℝ) :
    midPriceVarianceRate lamPlus UA m2Plus lamMinus UB m2Minus =
      (1 / 4) * (lamPlus * UA ^ 2 * m2Plus + lamMinus * UB ^ 2 * m2Minus) := by rfl

/-- Non-negativity of `midPriceVarianceRate` for non-negative intensities and moments. -/
theorem midPriceVarianceRate_nonneg {lamPlus UA m2Plus lamMinus UB m2Minus : ℝ}
    (hlamp : 0 ≤ lamPlus) (hm2p : 0 ≤ m2Plus) (hlamm : 0 ≤ lamMinus) (hm2m : 0 ≤ m2Minus) :
    0 ≤ midPriceVarianceRate lamPlus UA m2Plus lamMinus UB m2Minus := by
  rw [midPriceVarianceRate_apply]; positivity

/-- Effective volatility `σ_eff = √ν / P_t` (`\label{eq:sigma_eff}`, `main.tex` Eq. 20). -/
def effectiveVolatility (lamPlus UA m2Plus lamMinus UB m2Minus p : ℝ) : ℝ :=
  Real.sqrt (midPriceVarianceRate lamPlus UA m2Plus lamMinus UB m2Minus) / p

/-- Function-level unfolding of `effectiveVolatility`. -/
theorem effectiveVolatility_def :
    effectiveVolatility = fun lamPlus UA m2Plus lamMinus UB m2Minus p : ℝ ↦
      Real.sqrt (midPriceVarianceRate lamPlus UA m2Plus lamMinus UB m2Minus) / p := by rfl

/-- Pointwise evaluation of `effectiveVolatility`. -/
@[simp, grind =]
theorem effectiveVolatility_apply (lamPlus UA m2Plus lamMinus UB m2Minus p : ℝ) :
    effectiveVolatility lamPlus UA m2Plus lamMinus UB m2Minus p =
      Real.sqrt (midPriceVarianceRate lamPlus UA m2Plus lamMinus UB m2Minus) / p := by rfl

/-- Closed-form identity for `effectiveVolatility` (`\label{eq:sigma_eff}`, `main.tex` Eq. 20). -/
theorem effectiveVolatility_eq (lamPlus UA m2Plus lamMinus UB m2Minus p : ℝ) :
    effectiveVolatility lamPlus UA m2Plus lamMinus UB m2Minus p =
      (1 / (2 * p)) * Real.sqrt (lamPlus * UA ^ 2 * m2Plus + lamMinus * UB ^ 2 * m2Minus) := by
  rw [effectiveVolatility_apply, midPriceVarianceRate_apply,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; ring

/-- Black–Scholes option reference price `b(t, e) = BS(P_t, K, T - t, 0, σ_eff(t, e))` on the
strictly positive open regime and `ProbabilityTheory.callPayoff K e.p` at the boundary
(`main.tex` §4.2). -/
def bsEffectiveRefPrice (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) : ℝ :=
  if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
    TauCeti.BlackScholes.callPrice e.p 0
      (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)
  else ProbabilityTheory.callPayoff K e.p

/-- Function-level unfolding of `bsEffectiveRefPrice`. -/
theorem bsEffectiveRefPrice_def (K T UA m2Plus UB m2Minus : ℝ) :
    bsEffectiveRefPrice K T UA m2Plus UB m2Minus = fun t e ↦
      if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
        TauCeti.BlackScholes.callPrice e.p 0
          (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)
      else ProbabilityTheory.callPayoff K e.p := by rfl

/-- Pointwise evaluation of `bsEffectiveRefPrice`. -/
@[simp, grind =]
theorem bsEffectiveRefPrice_apply (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) :
    bsEffectiveRefPrice K T UA m2Plus UB m2Minus t e =
      if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
        TauCeti.BlackScholes.callPrice e.p 0
          (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)
      else ProbabilityTheory.callPayoff K e.p := by rfl

/-- Exact total partial derivative `∂_p b(t, e)` of `bsEffectiveRefPrice` with respect to spot `p`
(including the dependence of `σ_eff = √ν / p` on `p`), distinct from the sticky-`σ_eff` option
delta `bsEffectiveDelta` used in `main.tex` line 1020. -/
def bsEffectiveRefPriceDeriv (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) : ℝ :=
  deriv (fun p ↦ bsEffectiveRefPrice K T UA m2Plus UB m2Minus t { e with p := p }) e.p

/-- Function-level unfolding of `bsEffectiveRefPriceDeriv`. -/
theorem bsEffectiveRefPriceDeriv_def (K T UA m2Plus UB m2Minus : ℝ) :
    bsEffectiveRefPriceDeriv K T UA m2Plus UB m2Minus = fun t e ↦
      deriv (fun p ↦ bsEffectiveRefPrice K T UA m2Plus UB m2Minus t { e with p := p }) e.p := by
  rfl

/-- Pointwise evaluation of `bsEffectiveRefPriceDeriv`. -/
@[simp, grind =]
theorem bsEffectiveRefPriceDeriv_apply (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) :
    bsEffectiveRefPriceDeriv K T UA m2Plus UB m2Minus t e =
      deriv (fun p ↦ bsEffectiveRefPrice K T UA m2Plus UB m2Minus t { e with p := p }) e.p := by
  rfl

/-- The Black–Scholes effective-volatility reference price satisfies Assumption 2.4
(`IsLinearGrowthRefPrice` with `Cb = 1`) via `TauCeti.BlackScholes` (`main.tex` §4.2). -/
theorem isLinearGrowthRefPrice_bsEffectiveRefPrice {K : ℝ} (hK : 0 < K)
    (T UA m2Plus UB m2Minus : ℝ) :
    IsLinearGrowthRefPrice (bsEffectiveRefPrice K T UA m2Plus UB m2Minus) T 1 := by
  rw [isLinearGrowthRefPrice_iff]
  refine ⟨zero_lt_one, fun t _ e he ↦ ?_⟩
  have hp_nn : 0 ≤ e.p := (MarketState.isDomainValid_iff.mp he).1
  have hp_le : e.p ≤ e.l1Norm := he.p_le_l1Norm
  rw [bsEffectiveRefPrice_apply]
  split_ifs with hreg
  · rcases hreg with ⟨hp_pos, htT, hvar_pos⟩
    have hσ_pos :
        0 < effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p := by
      rw [effectiveVolatility_apply]; exact div_pos (Real.sqrt_pos.mpr hvar_pos) hp_pos
    have hnn : 0 ≤ TauCeti.BlackScholes.callPrice e.p 0
        (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t) :=
      TauCeti.BlackScholes.callPrice_nonneg hp_pos hσ_pos (sub_pos.mpr htT)
    have hle : TauCeti.BlackScholes.callPrice e.p 0
        (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t) ≤
        1 * (1 + e.l1Norm) := by
      have hcp := TauCeti.BlackScholes.callPrice_le hp_nn hK.le
        (r := 0) (σ := effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p)
        (τ := T - t)
      linarith
    exact ⟨hnn, hle⟩
  · refine ⟨ProbabilityTheory.callPayoff_nonneg K e.p, ?_⟩
    linarith [callPayoff_le_of_nonneg hK.le hp_nn]

/-- Sticky-`σ_eff` Black–Scholes option delta under `σ_eff` (`main.tex` §4.2, line 1020):
partial derivative of `s ↦ BS(s, K, T - t, 0, σ_eff(t, e))` at `s = e.p` holding `σ_eff(t, e)`
fixed. This differs from `bsEffectiveRefPriceDeriv` (total `∂_p b`) and is bounded by `1`
(`abs_bsEffectiveDelta_le_one`) so `deltaHedgePenalty` satisfies Assumption 2.6. -/
def bsEffectiveDelta (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) : ℝ :=
  if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
    deriv (fun s ↦ TauCeti.BlackScholes.callPrice s 0
      (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)) e.p
  else 0

/-- Function-level unfolding of `bsEffectiveDelta`. -/
theorem bsEffectiveDelta_def (K T UA m2Plus UB m2Minus : ℝ) :
    bsEffectiveDelta K T UA m2Plus UB m2Minus = fun t e ↦
      if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
        deriv (fun s ↦ TauCeti.BlackScholes.callPrice s 0
          (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)) e.p
      else 0 := by rfl

/-- Pointwise evaluation of `bsEffectiveDelta`. -/
@[simp, grind =]
theorem bsEffectiveDelta_apply (K T UA m2Plus UB m2Minus t : ℝ) (e : MarketState) :
    bsEffectiveDelta K T UA m2Plus UB m2Minus t e =
      if 0 < e.p ∧ t < T ∧ 0 < midPriceVarianceRate e.lamPlus UA m2Plus e.lamMinus UB m2Minus then
        deriv (fun s ↦ TauCeti.BlackScholes.callPrice s 0
          (effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p) K (T - t)) e.p
      else 0 := by rfl

/-- Boundedness `|bsEffectiveDelta| ≤ 1` via `TauCeti.BlackScholes.deriv_callPrice_spot_mem_Ioo`. -/
theorem abs_bsEffectiveDelta_le_one {K : ℝ} (hK : 0 < K) (T UA m2Plus UB m2Minus t : ℝ)
    (e : MarketState) : |bsEffectiveDelta K T UA m2Plus UB m2Minus t e| ≤ 1 := by
  rw [bsEffectiveDelta_apply]
  split_ifs with hreg
  · rcases hreg with ⟨hp_pos, htT, hvar_pos⟩
    have hσ_ne : effectiveVolatility e.lamPlus UA m2Plus e.lamMinus UB m2Minus e.p ≠ 0 := by
      rw [effectiveVolatility_apply]; exact (div_pos (Real.sqrt_pos.mpr hvar_pos) hp_pos).ne'
    have hmem := TauCeti.BlackScholes.deriv_callPrice_spot_mem_Ioo (r := 0) hp_pos hK hσ_ne
      (sub_pos.mpr htT)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩
  · simp

/-- Quadratic delta-hedging penalty `κ_hedge * (q + i * ∂_p b(t, e))²` (`main.tex` §4.2). -/
def deltaHedgePenalty (κHedge : ℝ) (db : ℝ → MarketState → ℝ)
    (t q : ℝ) (i : ℤ) (e : MarketState) : ℝ := κHedge * (q + (i : ℝ) * db t e) ^ 2

/-- Function-level unfolding of `deltaHedgePenalty`. -/
theorem deltaHedgePenalty_def (κHedge : ℝ) (db : ℝ → MarketState → ℝ) :
    deltaHedgePenalty κHedge db =
      fun t q (i : ℤ) e ↦ κHedge * (q + (i : ℝ) * db t e) ^ 2 := by rfl

/-- Pointwise evaluation of `deltaHedgePenalty`. -/
@[simp, grind =]
theorem deltaHedgePenalty_apply (κHedge : ℝ) (db : ℝ → MarketState → ℝ)
    (t q : ℝ) (i : ℤ) (e : MarketState) :
    deltaHedgePenalty κHedge db t q i e = κHedge * (q + (i : ℝ) * db t e) ^ 2 := by rfl

/-- When `|db t e| ≤ M`, `deltaHedgePenalty` satisfies Assumption 2.6 (`main.tex` line 1035). -/
theorem isQuadraticGrowthPenalty_deltaHedgePenalty {κHedge T M : ℝ}
    {db : ℝ → MarketState → ℝ} (hκ : 0 < κHedge) (hM : 0 ≤ M)
    (hdb : ∀ t ∈ Icc 0 T, ∀ e : MarketState, |db t e| ≤ M) :
    IsQuadraticGrowthPenalty (deltaHedgePenalty κHedge db) T (2 * κHedge * max 1 (M ^ 2)) := by
  have hmax_pos : 0 < max 1 (M ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M ^ 2))
  rw [isQuadraticGrowthPenalty_iff]
  refine ⟨by positivity, fun t ht q i e ↦ ⟨by rw [deltaHedgePenalty_apply]; positivity, ?_⟩⟩
  rw [deltaHedgePenalty_apply]
  have hdb_sq : db t e ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (db t e), ← sq_abs M, abs_of_nonneg hM]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdb t ht e) 2
  have hi_sq : (i : ℝ) ^ 2 * db t e ^ 2 ≤ (i : ℝ) ^ 2 * max 1 (M ^ 2) :=
    mul_le_mul_of_nonneg_left (hdb_sq.trans (le_max_right 1 (M ^ 2))) (sq_nonneg (i : ℝ))
  have hinner : (q + (i : ℝ) * db t e) ^ 2 ≤
      2 * max 1 (M ^ 2) * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) := by
    nlinarith [sq_nonneg (q - (i : ℝ) * db t e), sq_nonneg q, le_max_left (1 : ℝ) (M ^ 2),
      e.sqNorm_nonneg, hmax_pos]
  calc
    κHedge * (q + (i : ℝ) * db t e) ^ 2
        ≤ κHedge * (2 * max 1 (M ^ 2) * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm)) :=
      mul_le_mul_of_nonneg_left hinner hκ.le
    _ = 2 * κHedge * max 1 (M ^ 2) * (1 + q ^ 2 + (i : ℝ) ^ 2 + e.sqNorm) := by ring

/-- Verification of Assumption 2.6 for `deltaHedgePenalty` with Black–Scholes effective-volatility
delta (`main.tex` §4.2, line 1035). -/
theorem isQuadraticGrowthPenalty_deltaHedgePenalty_bsEffectiveDelta {κHedge K : ℝ}
    (hκ : 0 < κHedge) (hK : 0 < K) (T UA m2Plus UB m2Minus : ℝ) :
    IsQuadraticGrowthPenalty
      (deltaHedgePenalty κHedge (bsEffectiveDelta K T UA m2Plus UB m2Minus)) T (2 * κHedge) := by
  simpa using isQuadraticGrowthPenalty_deltaHedgePenalty hκ zero_le_one
    (fun t _ e ↦ abs_bsEffectiveDelta_le_one hK T UA m2Plus UB m2Minus t e)

/-- Target order-flow benchmark `Λ = θ_flow * (lamABar + lamBBar)` (`main.tex` line 1024). -/
def activityBenchmark (θFlow lamABar lamBBar : ℝ) : ℝ := θFlow * (lamABar + lamBBar)

/-- Pointwise evaluation of `activityBenchmark`. -/
@[simp, grind =]
theorem activityBenchmark_apply (θFlow lamABar lamBBar : ℝ) :
    activityBenchmark θFlow lamABar lamBBar = θFlow * (lamABar + lamBBar) := by rfl

/-- Activity incentive penalty `κ_act * (Λ - (λ^a + λ^b))₊²` (`\label{EQN:incentive_pen}`). -/
def activityIncentivePenalty (κAct Λ : ℝ) (lamA lamB : ℝ → ℝ → ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) : ℝ :=
  κAct * (max (Λ - (lamA t α β e + lamB t α β e)) 0) ^ 2

/-- Function-level unfolding of `activityIncentivePenalty`. -/
theorem activityIncentivePenalty_def (κAct Λ : ℝ) (lamA lamB : ℝ → ℝ → ℝ → MarketState → ℝ) :
    activityIncentivePenalty κAct Λ lamA lamB =
      fun t α β e ↦ κAct * (max (Λ - (lamA t α β e + lamB t α β e)) 0) ^ 2 := by rfl

/-- Pointwise evaluation of `activityIncentivePenalty`. -/
@[simp, grind =]
theorem activityIncentivePenalty_apply (κAct Λ : ℝ) (lamA lamB : ℝ → ℝ → ℝ → MarketState → ℝ)
    (t α β : ℝ) (e : MarketState) :
    activityIncentivePenalty κAct Λ lamA lamB t α β e =
      κAct * (max (Λ - (lamA t α β e + lamB t α β e)) 0) ^ 2 := by rfl

/-- The activity incentive penalty vanishes when `Λ ≤ λ^a + λ^b` (`main.tex` line 1034). -/
theorem activityIncentivePenalty_eq_zero_of_ge (κAct Λ : ℝ)
    (lamA lamB : ℝ → ℝ → ℝ → MarketState → ℝ) (t α β : ℝ) (e : MarketState)
    (hflow : Λ ≤ lamA t α β e + lamB t α β e) :
    activityIncentivePenalty κAct Λ lamA lamB t α β e = 0 := by
  rw [activityIncentivePenalty_apply, max_eq_right (sub_nonpos.mpr hflow)]; ring

/-- For `lamA, lamB ≥ 0`, `activityIncentivePenalty` satisfies `IsQuadraticGrowthPenalty`. -/
theorem isQuadraticGrowthPenalty_activityIncentivePenalty {κAct Λ T : ℝ}
    {lamA lamB : ℝ → ℝ → ℝ → MarketState → ℝ}
    (αPolicy βPolicy : ℝ → ℝ → ℤ → MarketState → ℝ) (hκ : 0 < κAct) (hΛ : 0 < Λ)
    (hlam_nn : ∀ t ∈ Icc 0 T, ∀ (q : ℝ) (i : ℤ) (e : MarketState),
      0 ≤ lamA t (αPolicy t q i e) (βPolicy t q i e) e ∧
        0 ≤ lamB t (αPolicy t q i e) (βPolicy t q i e) e) :
    IsQuadraticGrowthPenalty
      (fun t q i e ↦
        activityIncentivePenalty κAct Λ lamA lamB t (αPolicy t q i e) (βPolicy t q i e) e)
      T (κAct * Λ ^ 2) := by
  rw [isQuadraticGrowthPenalty_iff]
  refine ⟨by positivity, fun t ht q i e ↦ ?_⟩
  rcases hlam_nn t ht q i e with ⟨hlama, hlamb⟩
  refine ⟨by rw [activityIncentivePenalty_apply]; positivity, ?_⟩
  rw [activityIncentivePenalty_apply]
  have hmax : max (Λ - (lamA t (αPolicy t q i e) (βPolicy t q i e) e +
      lamB t (αPolicy t q i e) (βPolicy t q i e) e)) 0 ≤ Λ := max_le (by linarith) hΛ.le
  have hle : κAct * max (Λ - (lamA t (αPolicy t q i e) (βPolicy t q i e) e +
      lamB t (αPolicy t q i e) (βPolicy t q i e) e)) 0 ^ 2 ≤ κAct * Λ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hmax 2) hκ.le
  nlinarith [hle, show 0 ≤ κAct * Λ ^ 2 by positivity, sq_nonneg q, sq_nonneg (i : ℝ),
    e.sqNorm_nonneg]

/-- Naive benchmark agent bid quote `β_t^naive = b(t, e) - δ_bid^naive` (`main.tex` §4.2.2). -/
def naiveBidQuote (b : ℝ → MarketState → ℝ) (δBid t : ℝ) (e : MarketState) : ℝ := b t e - δBid

/-- Pointwise evaluation of `naiveBidQuote`. -/
@[simp, grind =]
theorem naiveBidQuote_apply (b : ℝ → MarketState → ℝ) (δBid t : ℝ) (e : MarketState) :
    naiveBidQuote b δBid t e = b t e - δBid := by rfl

/-- Naive benchmark agent ask quote `α_t^naive = b(t, e) + δ_ask^naive` (`main.tex` §4.2.2). -/
def naiveAskQuote (b : ℝ → MarketState → ℝ) (δAsk t : ℝ) (e : MarketState) : ℝ := b t e + δAsk

/-- Pointwise evaluation of `naiveAskQuote`. -/
@[simp, grind =]
theorem naiveAskQuote_apply (b : ℝ → MarketState → ℝ) (δAsk t : ℝ) (e : MarketState) :
    naiveAskQuote b δAsk t e = b t e + δAsk := by rfl

/-- Admissibility of the naive benchmark quote pair `(β^naive, α^naive)` (`main.tex` §4.2.2). -/
theorem isAdmissibleQuotePair_naive (b : ℝ → MarketState → ℝ) {δBid δAsk t : ℝ}
    {e : MarketState} (hδBid : 0 ≤ δBid) (hδAsk : 0 ≤ δAsk) (hb : δBid ≤ b t e) :
    IsAdmissibleQuotePair (naiveBidQuote b δBid t e) (naiveAskQuote b δAsk t e) := by
  rw [isAdmissibleQuotePair_iff, naiveBidQuote_apply, naiveAskQuote_apply]
  exact ⟨by linarith, by linarith⟩

/-- Naive benchmark target delta-hedge inventory `-I_t * ∂_p b(t, e)` (`main.tex` line 1055). -/
def naiveTargetHedge (db : ℝ → MarketState → ℝ) (i : ℤ) (t : ℝ) (e : MarketState) : ℝ :=
  -(i : ℝ) * db t e

/-- Pointwise evaluation of `naiveTargetHedge`. -/
@[simp, grind =]
theorem naiveTargetHedge_apply (db : ℝ → MarketState → ℝ) (i : ℤ) (t : ℝ) (e : MarketState) :
    naiveTargetHedge db i t e = -(i : ℝ) * db t e := by rfl

/-- At `q = naiveTargetHedge db i t e`, `deltaHedgePenalty` vanishes identically. -/
theorem deltaHedgePenalty_naiveTargetHedge (κHedge : ℝ) (db : ℝ → MarketState → ℝ)
    (t : ℝ) (i : ℤ) (e : MarketState) :
    deltaHedgePenalty κHedge db t (naiveTargetHedge db i t e) i e = 0 := by
  rw [deltaHedgePenalty_apply, naiveTargetHedge_apply]; ring

end ParametricOptionMarket

end Papers.arxiv_2511_02518
