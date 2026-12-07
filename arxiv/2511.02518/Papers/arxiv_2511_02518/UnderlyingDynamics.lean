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

public import Papers.arxiv_2511_02518.LinearOrderBook

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Underlying Dynamics and Quote Positivity

Formalization of the underlying mid-price, transient impact, and spread dynamics, Hawkes intensity
subcriticality, and non-negativity preservation of bid and ask quotes from Paulin Aubert, Etienne
Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.1.3 & Lemma 2.2).

## Main declarations

- **Quotes and single-jump impacts (§2.1.3)**: `bestBid`, `bestAsk`, `jumpBid`, `jumpAsk`,
  `jumpSpread`, `jumpMidPrice`, `jumpAsk_sub_jumpBid_eq_jumpSpread`,
  `jumpBid_add_jumpAsk_div_two_eq_jumpMidPrice`, `bestBid_jumpMidPrice_jumpSpread`,
  `bestAsk_jumpMidPrice_jumpSpread`, `le_jumpSpread`.
- **Impulse counting, Hawkes subcriticality, and inter-jump dynamics (§2.1.3)**: `impulseCount`,
  `IsSubcriticalHawkes`, `jumpResilient`, `interJumpResilient`, `interJumpSpread`,
  `interJumpMidPrice`, `interJumpBid`, `interJumpAsk`, `hasDerivAt_interJumpResilient`,
  `hasDerivAt_interJumpSpread`, `hasDerivAt_interJumpMidPrice`, `le_interJumpSpread`,
  `interJumpSpread_mono_initial`.
- **Quote positivity preservation (Lemma 2.2)**: `jumpBid_nonneg`, `jumpAsk_nonneg`,
  `interJumpBid_eq`, `interJumpBid_nonneg`, `interJumpAsk_nonneg`, `ae_nonneg_quotes_of_interJump`,
  `exists_neg_interJumpBid_after_admissible_jump`.

## Source correspondence

- `main.tex` §2.1.3, `\label{EQN:market_making_impulse_counting_process}`,
  `\label{ASS:market_making_hawkes_stability}`, `\label{EQN:mid_price_dynamics}`,
  `\label{EQN:resilient_impact_dynamics}`, `\label{EQN:spread_dynamics}`:
  `bestBid`–`interJumpSpread_mono_initial`.
- `\label{LEM:market_making_positivity_quotes}`, `\label{eq:interjump-B}` (`main.tex` Lemma 2.2):
  `jumpBid_nonneg`–`exists_neg_interJumpBid_after_admissible_jump`.

## Formalization notes

1. **Lemma 2.2 (`\label{LEM:market_making_positivity_quotes}`, `main.tex` lines 418–467)**:
   Inter-jump non-negativity requires `D_u ≤ B_u` at the start `u` of each inter-jump interval
   (`interJumpBid_nonneg`, `ae_nonneg_quotes_of_interJump`). From `D_0 ≤ B_0` alone, an admissible
   sell jump can leave `B_{u+} < D_{u+}` and make the inter-jump bid strictly negative on `(u, t)`
   (`exists_neg_interJumpBid_after_admissible_jump`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_02518

/-! ### Underlying quotes and single-jump market-order impacts (§2.1.3) -/

section QuotesAndJumps

/-- Best bid price associated with mid-price `p` and spread `s`: `B = p - s / 2`. -/
def bestBid (p s : ℝ) : ℝ := p - s / 2

/-- Function-level unfolding of `bestBid`. -/
theorem bestBid_def : bestBid = fun p s ↦ p - s / 2 := by rfl

/-- Pointwise evaluation of `bestBid`. -/
@[simp, grind =]
theorem bestBid_apply (p s : ℝ) : bestBid p s = p - s / 2 := by rfl

/-- Best ask price associated with mid-price `p` and spread `s`: `A = p + s / 2`. -/
def bestAsk (p s : ℝ) : ℝ := p + s / 2

/-- Function-level unfolding of `bestAsk`. -/
theorem bestAsk_def : bestAsk = fun p s ↦ p + s / 2 := by rfl

/-- Pointwise evaluation of `bestAsk`. -/
@[simp, grind =]
theorem bestAsk_apply (p s : ℝ) : bestAsk p s = p + s / 2 := by rfl

/-- The difference between the best ask and best bid equals the spread `s`. -/
theorem bestAsk_sub_bestBid (p s : ℝ) : bestAsk p s - bestBid p s = s := by
  simp only [bestAsk_apply, bestBid_apply]; ring

/-- The average of the best bid and best ask equals the mid-price `p`. -/
theorem bestBid_add_bestAsk_div_two (p s : ℝ) : (bestBid p s + bestAsk p s) / 2 = p := by
  simp only [bestBid_apply, bestAsk_apply]; ring

/-- The best ask equals the best bid plus the spread: `A = B + s`. -/
theorem bestAsk_eq_bestBid_add (p s : ℝ) : bestAsk p s = bestBid p s + s := by
  simp only [bestAsk_apply, bestBid_apply]; ring

/-- Post-jump best bid price after a sell order of volume `qMinus`. -/
def jumpBid (fB : ℝ → ℝ) (p s qMinus : ℝ) : ℝ := bestBid p s - invLiquidityBid fB qMinus

/-- Function-level unfolding of `jumpBid`. -/
theorem jumpBid_def (fB : ℝ → ℝ) :
    jumpBid fB = fun p s qMinus ↦ bestBid p s - invLiquidityBid fB qMinus := by rfl

/-- Pointwise evaluation of `jumpBid`. -/
@[simp, grind =]
theorem jumpBid_apply (fB : ℝ → ℝ) (p s qMinus : ℝ) :
    jumpBid fB p s qMinus = bestBid p s - invLiquidityBid fB qMinus := by rfl

/-- Post-jump best ask price after a buy order of volume `qPlus`. -/
def jumpAsk (fA : ℝ → ℝ) (p s qPlus : ℝ) : ℝ := bestAsk p s + invLiquidityAsk fA qPlus

/-- Function-level unfolding of `jumpAsk`. -/
theorem jumpAsk_def (fA : ℝ → ℝ) :
    jumpAsk fA = fun p s qPlus ↦ bestAsk p s + invLiquidityAsk fA qPlus := by rfl

/-- Pointwise evaluation of `jumpAsk`. -/
@[simp, grind =]
theorem jumpAsk_apply (fA : ℝ → ℝ) (p s qPlus : ℝ) :
    jumpAsk fA p s qPlus = bestAsk p s + invLiquidityAsk fA qPlus := by rfl

/-- Post-jump spread after sell volume `qMinus` and buy volume `qPlus`. -/
def jumpSpread (fB fA : ℝ → ℝ) (s qMinus qPlus : ℝ) : ℝ :=
  s + invLiquidityAsk fA qPlus + invLiquidityBid fB qMinus

/-- Function-level unfolding of `jumpSpread`. -/
theorem jumpSpread_def (fB fA : ℝ → ℝ) : jumpSpread fB fA =
    fun s qMinus qPlus ↦ s + invLiquidityAsk fA qPlus + invLiquidityBid fB qMinus := by rfl

/-- Pointwise evaluation of `jumpSpread`. -/
@[simp, grind =]
theorem jumpSpread_apply (fB fA : ℝ → ℝ) (s qMinus qPlus : ℝ) :
    jumpSpread fB fA s qMinus qPlus =
      s + invLiquidityAsk fA qPlus + invLiquidityBid fB qMinus := by rfl

/-- Post-jump mid-price after sell volume `qMinus` and buy volume `qPlus`. -/
def jumpMidPrice (fB fA : ℝ → ℝ) (p qMinus qPlus : ℝ) : ℝ :=
  p + (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) / 2

/-- Function-level unfolding of `jumpMidPrice`. -/
theorem jumpMidPrice_def (fB fA : ℝ → ℝ) : jumpMidPrice fB fA =
    fun p qMinus qPlus ↦ p + (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) / 2 := by rfl

/-- Pointwise evaluation of `jumpMidPrice`. -/
@[simp, grind =]
theorem jumpMidPrice_apply (fB fA : ℝ → ℝ) (p qMinus qPlus : ℝ) :
    jumpMidPrice fB fA p qMinus qPlus =
      p + (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) / 2 := by rfl

/-- The post-jump spread equals the difference between the post-jump ask and post-jump bid. -/
theorem jumpAsk_sub_jumpBid_eq_jumpSpread (fB fA : ℝ → ℝ) (p s qMinus qPlus : ℝ) :
    jumpAsk fA p s qPlus - jumpBid fB p s qMinus = jumpSpread fB fA s qMinus qPlus := by
  simp only [jumpAsk_apply, jumpBid_apply, bestAsk_apply, bestBid_apply, jumpSpread_apply]; ring

/-- The post-jump mid-price equals the average of the post-jump bid and post-jump ask. -/
theorem jumpBid_add_jumpAsk_div_two_eq_jumpMidPrice (fB fA : ℝ → ℝ) (p s qMinus qPlus : ℝ) :
    (jumpBid fB p s qMinus + jumpAsk fA p s qPlus) / 2 = jumpMidPrice fB fA p qMinus qPlus := by
  simp only [jumpBid_apply, jumpAsk_apply, bestBid_apply, bestAsk_apply, jumpMidPrice_apply]; ring

/-- Consistency of `bestBid` with `jumpMidPrice` and `jumpSpread`. -/
theorem bestBid_jumpMidPrice_jumpSpread (fB fA : ℝ → ℝ) (p s qMinus qPlus : ℝ) :
    bestBid (jumpMidPrice fB fA p qMinus qPlus) (jumpSpread fB fA s qMinus qPlus) =
      jumpBid fB p s qMinus := by
  simp only [bestBid_apply, jumpMidPrice_apply, jumpSpread_apply, jumpBid_apply]; ring

/-- Consistency of `bestAsk` with `jumpMidPrice` and `jumpSpread`. -/
theorem bestAsk_jumpMidPrice_jumpSpread (fB fA : ℝ → ℝ) (p s qMinus qPlus : ℝ) :
    bestAsk (jumpMidPrice fB fA p qMinus qPlus) (jumpSpread fB fA s qMinus qPlus) =
      jumpAsk fA p s qPlus := by
  simp only [bestAsk_apply, jumpMidPrice_apply, jumpSpread_apply, jumpAsk_apply]; ring

/-- Market-order jumps never narrow the spread: `s ≤ jumpSpread fB fA s qMinus qPlus`. -/
theorem le_jumpSpread (fB fA : ℝ → ℝ) (s qMinus qPlus : ℝ) :
    s ≤ jumpSpread fB fA s qMinus qPlus := by
  rw [jumpSpread_apply]
  linarith [invLiquidityAsk_nonneg fA qPlus, invLiquidityBid_nonneg fB qMinus]

end QuotesAndJumps

/-! ### Impulse counting, Hawkes subcriticality, and inter-jump dynamics (§2.1.3) -/

section Dynamics

/-- Counting process of the first `n` impulse intervention times `τ` up to time `t`. -/
def impulseCount (τ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, if τ i ≤ t then (1 : ℝ) else 0

/-- Function-level unfolding of `impulseCount`. -/
theorem impulseCount_def (τ : ℕ → ℝ) (n : ℕ) :
    impulseCount τ n = fun t ↦ ∑ i ∈ Finset.range n, if τ i ≤ t then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `impulseCount`. -/
@[simp, grind =]
theorem impulseCount_apply (τ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    impulseCount τ n t = ∑ i ∈ Finset.range n, if τ i ≤ t then (1 : ℝ) else 0 := by rfl

/-- The impulse counting process is non-negative everywhere. -/
theorem impulseCount_nonneg (τ : ℕ → ℝ) (n : ℕ) (t : ℝ) : 0 ≤ impulseCount τ n t := by
  rw [impulseCount_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_; split_ifs <;> norm_num

/-- The impulse counting process is monotone non-decreasing in time `t`. -/
theorem impulseCount_mono_time (τ : ℕ → ℝ) (n : ℕ) : Monotone (impulseCount τ n) := by
  intro t₁ t₂ ht; rw [impulseCount_apply, impulseCount_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans ht) h2
  · norm_num
  · exact le_rfl

/-- Assumption 2.3 (non-explosivity / subcriticality of the bid and ask Hawkes intensities). -/
def IsSubcriticalHawkes (θMinus κMinus θPlus κPlus : ℝ) : Prop :=
  0 < θMinus ∧ 0 ≤ κMinus ∧ κMinus / θMinus < 1 ∧
    0 < θPlus ∧ 0 ≤ κPlus ∧ κPlus / θPlus < 1

/-- Definitional unfolding of `IsSubcriticalHawkes`. -/
theorem isSubcriticalHawkes_def (θMinus κMinus θPlus κPlus : ℝ) :
    IsSubcriticalHawkes θMinus κMinus θPlus κPlus =
      (0 < θMinus ∧ 0 ≤ κMinus ∧ κMinus / θMinus < 1 ∧
        0 < θPlus ∧ 0 ≤ κPlus ∧ κPlus / θPlus < 1) := by rfl

/-- Characterization of `IsSubcriticalHawkes`. -/
@[simp, grind =]
theorem isSubcriticalHawkes_iff {θMinus κMinus θPlus κPlus : ℝ} :
    IsSubcriticalHawkes θMinus κMinus θPlus κPlus ↔
      0 < θMinus ∧ 0 ≤ κMinus ∧ κMinus / θMinus < 1 ∧
        0 < θPlus ∧ 0 ≤ κPlus ∧ κPlus / θPlus < 1 :=
  Iff.rfl

/-- Positive net mean-reversion rate `0 < θ^- - κ^-` on the bid side under Hawkes subcriticality. -/
theorem IsSubcriticalHawkes.sub_pos_bid {θMinus κMinus θPlus κPlus : ℝ}
    (h : IsSubcriticalHawkes θMinus κMinus θPlus κPlus) : 0 < θMinus - κMinus := by
  rw [isSubcriticalHawkes_iff] at h
  linarith [(div_lt_iff₀ h.1).mp h.2.2.1]

/-- Positive net mean-reversion rate `0 < θ^+ - κ^+` on the ask side under Hawkes subcriticality. -/
theorem IsSubcriticalHawkes.sub_pos_ask {θMinus κMinus θPlus κPlus : ℝ}
    (h : IsSubcriticalHawkes θMinus κMinus θPlus κPlus) : 0 < θPlus - κPlus := by
  rw [isSubcriticalHawkes_iff] at h
  linarith [(div_lt_iff₀ h.2.2.2.1).mp h.2.2.2.2.2]

/-- Post-jump transient impact `D_{t+} = d + ((1 - η) / 2) * (Φ_A⁻¹(q^+) - Φ_B⁻¹(q^-))`. -/
def jumpResilient (fB fA : ℝ → ℝ) (η d qMinus qPlus : ℝ) : ℝ :=
  d + (1 - η) / 2 * (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus)

/-- Function-level unfolding of `jumpResilient`. -/
theorem jumpResilient_def (fB fA : ℝ → ℝ) : jumpResilient fB fA = fun η d qMinus qPlus ↦
    d + (1 - η) / 2 * (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) := by rfl

/-- Pointwise evaluation of `jumpResilient`. -/
@[simp, grind =]
theorem jumpResilient_apply (fB fA : ℝ → ℝ) (η d qMinus qPlus : ℝ) :
    jumpResilient fB fA η d qMinus qPlus =
      d + (1 - η) / 2 * (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) := by rfl

/-- Decomposition of the total mid-price jump into its permanent and resilient components. -/
theorem jumpMidPrice_eq_permanent_add_resilient (fB fA : ℝ → ℝ) (η p d qMinus qPlus : ℝ) :
    jumpMidPrice fB fA p qMinus qPlus =
      p + η / 2 * (invLiquidityAsk fA qPlus - invLiquidityBid fB qMinus) +
        (jumpResilient fB fA η d qMinus qPlus - d) := by
  simp only [jumpMidPrice_apply, jumpResilient_apply]; ring

/-- Inter-jump exponential decay of the transient impact component on `[u, t)`. -/
def interJumpResilient (r dU u t : ℝ) : ℝ := dU * Real.exp (-r * (t - u))

/-- Function-level unfolding of `interJumpResilient`. -/
theorem interJumpResilient_def (r dU u : ℝ) :
    interJumpResilient r dU u = fun t ↦ dU * Real.exp (-r * (t - u)) := by rfl

/-- Pointwise evaluation of `interJumpResilient`. -/
@[simp, grind =]
theorem interJumpResilient_apply (r dU u t : ℝ) :
    interJumpResilient r dU u t = dU * Real.exp (-r * (t - u)) := by rfl

/-- Inter-jump exponential mean reversion of the spread toward `δ` on `[u, t)`. -/
def interJumpSpread (ρ δ sU u t : ℝ) : ℝ := δ + (sU - δ) * Real.exp (-ρ * (t - u))

/-- Function-level unfolding of `interJumpSpread`. -/
theorem interJumpSpread_def (ρ δ sU u : ℝ) :
    interJumpSpread ρ δ sU u = fun t ↦ δ + (sU - δ) * Real.exp (-ρ * (t - u)) := by rfl

/-- Pointwise evaluation of `interJumpSpread`. -/
@[simp, grind =]
theorem interJumpSpread_apply (ρ δ sU u t : ℝ) :
    interJumpSpread ρ δ sU u t = δ + (sU - δ) * Real.exp (-ρ * (t - u)) := by rfl

/-- Inter-jump evolution of the mid-price on `[u, t)`: `P_t = (P_u - D_u) + D_t`. -/
def interJumpMidPrice (r pU dU u t : ℝ) : ℝ := (pU - dU) + interJumpResilient r dU u t

/-- Function-level unfolding of `interJumpMidPrice`. -/
theorem interJumpMidPrice_def (r pU dU u : ℝ) :
    interJumpMidPrice r pU dU u = fun t ↦ (pU - dU) + interJumpResilient r dU u t := by rfl

/-- Pointwise evaluation of `interJumpMidPrice`. -/
@[simp, grind =]
theorem interJumpMidPrice_apply (r pU dU u t : ℝ) :
    interJumpMidPrice r pU dU u t = (pU - dU) + interJumpResilient r dU u t := by rfl

/-- Inter-jump evolution of the best bid price on `[u, t)`: `B_t = P_t - S_t / 2`. -/
def interJumpBid (r ρ δ pU dU sU u t : ℝ) : ℝ :=
  bestBid (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t)

/-- Function-level unfolding of `interJumpBid`. -/
theorem interJumpBid_def (r ρ δ pU dU sU u : ℝ) : interJumpBid r ρ δ pU dU sU u = fun t ↦
    bestBid (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t) := by rfl

/-- Pointwise evaluation of `interJumpBid`. -/
@[simp, grind =]
theorem interJumpBid_apply (r ρ δ pU dU sU u t : ℝ) :
    interJumpBid r ρ δ pU dU sU u t =
      bestBid (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t) := by rfl

/-- Inter-jump evolution of the best ask price on `[u, t)`: `A_t = P_t + S_t / 2`. -/
def interJumpAsk (r ρ δ pU dU sU u t : ℝ) : ℝ :=
  bestAsk (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t)

/-- Function-level unfolding of `interJumpAsk`. -/
theorem interJumpAsk_def (r ρ δ pU dU sU u : ℝ) : interJumpAsk r ρ δ pU dU sU u = fun t ↦
    bestAsk (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t) := by rfl

/-- Pointwise evaluation of `interJumpAsk`. -/
@[simp, grind =]
theorem interJumpAsk_apply (r ρ δ pU dU sU u t : ℝ) :
    interJumpAsk r ρ δ pU dU sU u t =
      bestAsk (interJumpMidPrice r pU dU u t) (interJumpSpread ρ δ sU u t) := by rfl

/-- Initial-time evaluation `interJumpResilient r dU u u = dU`. -/
theorem interJumpResilient_self (r dU u : ℝ) : interJumpResilient r dU u u = dU := by
  simp [interJumpResilient_apply]

/-- Initial-time evaluation `interJumpSpread ρ δ sU u u = sU`. -/
theorem interJumpSpread_self (ρ δ sU u : ℝ) : interJumpSpread ρ δ sU u u = sU := by
  simp [interJumpSpread_apply]

/-- Initial-time evaluation `interJumpMidPrice r pU dU u u = pU`. -/
theorem interJumpMidPrice_self (r pU dU u : ℝ) : interJumpMidPrice r pU dU u u = pU := by
  simp [interJumpMidPrice_apply, interJumpResilient_apply]

/-- Initial-time evaluation `interJumpBid r ρ δ pU dU sU u u = bestBid pU sU`. -/
theorem interJumpBid_self (r ρ δ pU dU sU u : ℝ) :
    interJumpBid r ρ δ pU dU sU u u = bestBid pU sU := by
  simp only [interJumpBid_apply, interJumpMidPrice_self, interJumpSpread_self]

/-- Initial-time evaluation `interJumpAsk r ρ δ pU dU sU u u = bestAsk pU sU`. -/
theorem interJumpAsk_self (r ρ δ pU dU sU u : ℝ) :
    interJumpAsk r ρ δ pU dU sU u u = bestAsk pU sU := by
  simp only [interJumpAsk_apply, interJumpMidPrice_self, interJumpSpread_self]

/-- Inter-jump ODE for the transient impact: `d/dt D_t = -r * D_t`. -/
theorem hasDerivAt_interJumpResilient (r dU u t : ℝ) :
    HasDerivAt (interJumpResilient r dU u) (-r * interJumpResilient r dU u t) t := by
  rw [interJumpResilient_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ -r * (x - u)) (-r) t := by
    simpa using ((hasDerivAt_id t).sub_const u).const_mul (-r)
  convert (hlin.exp).const_mul dU using 1; ring

/-- Inter-jump ODE for the spread: `d/dt S_t = -ρ * (S_t - δ)`. -/
theorem hasDerivAt_interJumpSpread (ρ δ sU u t : ℝ) :
    HasDerivAt (interJumpSpread ρ δ sU u) (-ρ * (interJumpSpread ρ δ sU u t - δ)) t := by
  rw [interJumpSpread_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ -ρ * (x - u)) (-ρ) t := by
    simpa using ((hasDerivAt_id t).sub_const u).const_mul (-ρ)
  have hexp : HasDerivAt (fun x : ℝ ↦ δ + (sU - δ) * Real.exp (-ρ * (x - u)))
      ((sU - δ) * (Real.exp (-ρ * (t - u)) * (-ρ))) t := by
    simpa using ((hlin.exp).const_mul (sU - δ)).const_add δ
  convert hexp using 1; ring

/-- Inter-jump ODE for the mid-price: `d/dt P_t = -r * D_t`. -/
theorem hasDerivAt_interJumpMidPrice (r pU dU u t : ℝ) :
    HasDerivAt (interJumpMidPrice r pU dU u) (-r * interJumpResilient r dU u t) t := by
  simpa [interJumpMidPrice_def] using
    (hasDerivAt_interJumpResilient r dU u t).const_add (pU - dU)

/-- The inter-jump spread remains bounded below by `δ` whenever `δ ≤ sU`. -/
theorem le_interJumpSpread {ρ δ : ℝ} (sU : ℝ) {u t : ℝ} (hs : δ ≤ sU) :
    δ ≤ interJumpSpread ρ δ sU u t := by
  rw [interJumpSpread_apply]
  linarith [mul_nonneg (sub_nonneg.mpr hs) (Real.exp_nonneg (-ρ * (t - u)))]

/-- Monotonicity of the inter-jump spread with respect to its initial condition `sU`. -/
theorem interJumpSpread_mono_initial {ρ δ s₁ s₂ u t : ℝ} (hs : s₁ ≤ s₂) :
    interJumpSpread ρ δ s₁ u t ≤ interJumpSpread ρ δ s₂ u t := by
  simp only [interJumpSpread_apply]
  linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hs δ) (Real.exp_nonneg (-ρ * (t - u)))]

end Dynamics

/-! ### Non-negativity preservation of bid and ask quotes (Lemma 2.2) -/

section QuotePositivity

/-- A market sell order of admissible volume `qMinus ∈ [0, Φ_B(B_{t-})]` preserves non-negativity
of the best bid price (`main.tex` lines 439–443). -/
theorem jumpBid_nonneg (fB : ℝ → ℝ) {p s qMinus : ℝ} (hb : 0 ≤ bestBid p s)
    (hq : qMinus ∈ Icc 0 (cumLiquidityBid fB (bestBid p s))) :
    0 ≤ jumpBid fB p s qMinus := by
  rw [jumpBid_apply, sub_nonneg]; exact invLiquidityBid_le_of_le fB hb hq.2

/-- A market buy order of any volume `qPlus` preserves non-negativity of the best ask price
whenever `0 ≤ bestBid p s` and `0 ≤ s`. -/
theorem jumpAsk_nonneg (fA : ℝ → ℝ) {p s : ℝ} (hb : 0 ≤ bestBid p s) (hs : 0 ≤ s)
    (qPlus : ℝ) : 0 ≤ jumpAsk fA p s qPlus := by
  rw [jumpAsk_apply, bestAsk_eq_bestBid_add]; linarith [invLiquidityAsk_nonneg fA qPlus]

/-- Explicit inter-jump best-bid representation (`\label{eq:interjump-B}`, `main.tex` Eq. 2.18). -/
theorem interJumpBid_eq (r ρ δ pU dU sU u t : ℝ) :
    interJumpBid r ρ δ pU dU sU u t =
      bestBid pU sU - dU * (1 - Real.exp (-r * (t - u))) +
        (1 / 2) * (sU - δ) * (1 - Real.exp (-ρ * (t - u))) := by
  simp only [interJumpBid_apply, bestBid_apply, interJumpMidPrice_apply,
    interJumpResilient_apply, interJumpSpread_apply]; ring

/-- Non-negativity of the inter-jump best bid on `[u, t)` whenever `0 ≤ r`, `0 ≤ ρ`, `δ ≤ sU`,
`u ≤ t`, `0 ≤ B_u`, and `D_u ≤ B_u`. -/
theorem interJumpBid_nonneg {r ρ δ pU dU sU u t : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hs : δ ≤ sU) (hut : u ≤ t) (hb : 0 ≤ bestBid pU sU) (hd : dU ≤ bestBid pU sU) :
    0 ≤ interJumpBid r ρ δ pU dU sU u t := by
  rw [interJumpBid_eq]
  have hexp_r_le : Real.exp (-r * (t - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_ρ_le : Real.exp (-ρ * (t - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hconv : bestBid pU sU - dU * (1 - Real.exp (-r * (t - u))) =
      (bestBid pU sU - dU) * (1 - Real.exp (-r * (t - u))) +
        bestBid pU sU * Real.exp (-r * (t - u)) := by ring
  have h1 : 0 ≤ bestBid pU sU - dU * (1 - Real.exp (-r * (t - u))) := by
    rw [hconv]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hexp_r_le))
      (mul_nonneg hb (Real.exp_nonneg _))
  have h2 : 0 ≤ (1 / 2) * (sU - δ) * (1 - Real.exp (-ρ * (t - u))) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) (sub_nonneg.mpr hexp_ρ_le)
  linarith

/-- Non-negativity of the inter-jump best ask on `[u, t)` whenever `0 ≤ r`, `0 ≤ ρ`, `0 ≤ δ`,
`δ ≤ sU`, `u ≤ t`, `0 ≤ B_u`, and `D_u ≤ B_u`. -/
theorem interJumpAsk_nonneg {r ρ δ pU dU sU u t : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) (hs : δ ≤ sU) (hut : u ≤ t) (hb : 0 ≤ bestBid pU sU)
    (hd : dU ≤ bestBid pU sU) :
    0 ≤ interJumpAsk r ρ δ pU dU sU u t := by
  rw [interJumpAsk_apply, bestAsk_eq_bestBid_add, ← interJumpBid_apply]
  linarith [interJumpBid_nonneg hr hρ hs hut hb hd,
    le_interJumpSpread (ρ := ρ) (u := u) (t := t) sU hs]

/-- Almost-sure quote non-negativity across all times `t ≥ 0` on a probability space `(Ω, ℱ, ℙ)`
for trajectories `(P_t, D_t, S_t)` evolving via inter-jump dynamics from post-jump states
satisfying `0 ≤ B_u`, `D_u ≤ B_u`, and `δ ≤ S_u` (repaired Lemma 2.2,
`\label{LEM:market_making_positivity_quotes}`). -/
theorem ae_nonneg_quotes_of_interJump {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {r ρ δ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (P D S : ℝ → Ω → ℝ)
    (hpath : ∀ᵐ ω ∂ℙ, ∀ t ≥ 0, ∃ u ∈ Icc 0 t,
      0 ≤ bestBid (P u ω) (S u ω) ∧ D u ω ≤ bestBid (P u ω) (S u ω) ∧ δ ≤ S u ω ∧
        P t ω = interJumpMidPrice r (P u ω) (D u ω) u t ∧
        S t ω = interJumpSpread ρ δ (S u ω) u t) :
    ∀ᵐ ω ∂ℙ, ∀ t ≥ 0, 0 ≤ bestBid (P t ω) (S t ω) ∧ 0 ≤ bestAsk (P t ω) (S t ω) := by
  filter_upwards [hpath] with ω hω t ht
  rcases hω t ht with ⟨u, hu, hb, hd, hs, hPt, hSt⟩
  rw [hPt, hSt, ← interJumpBid_apply, ← interJumpAsk_apply]
  exact ⟨interJumpBid_nonneg hr hρ hs hu.2 hb hd, interJumpAsk_nonneg hr hρ hδ hs hu.2 hb hd⟩

/-- Counterexample to Lemma 2.2 without the post-jump invariant `D_{u+} ≤ B_{u+}` using the
Table 1 baseline market parameters (`c_B = c_A = 100`, `U_B = U_A = 0.5`, `δ = 0.02`, `η = 0.3`,
`r = 15120`, `ρ = 50400`, `t = 25 / 252`): starting from `B_0 = 0.20 ≥ D_0 = 0.20` and
`S_0 = 0.02 ≥ δ`, an admissible sell jump of size `q^- = Φ_B(B_0)` leaves
`B_{0+} = 0 < D_{0+} = 0.13` and drives the inter-jump bid strictly negative at `t = 25 / 252`. -/
theorem exists_neg_interJumpBid_after_admissible_jump :
    let fB := linearDensityBid 100 (1 / 2)
    let fA := linearDensityAsk 100 (1 / 2)
    let p0 : ℝ := 21 / 100
    let s0 : ℝ := 2 / 100
    let d0 : ℝ := 20 / 100
    let δ : ℝ := 2 / 100
    let η : ℝ := 3 / 10
    let r : ℝ := 15120
    let ρ : ℝ := 50400
    let qMinus : ℝ := cumLiquidityBid fB (bestBid p0 s0)
    let pU : ℝ := jumpMidPrice fB fA p0 qMinus 0
    let dU : ℝ := jumpResilient fB fA η d0 qMinus 0
    let sU : ℝ := jumpSpread fB fA s0 qMinus 0
    let t : ℝ := 25 / 252
    IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) ∧
      0 < bestBid p0 s0 ∧ d0 ≤ bestBid p0 s0 ∧ δ ≤ s0 ∧
      qMinus ∈ Icc 0 (cumLiquidityBid fB (bestBid p0 s0)) ∧
      bestBid pU sU = 0 ∧ bestBid pU sU < dU ∧
      0 < t ∧ interJumpBid r ρ δ pU dU sU 0 t < 0 := by
  dsimp only
  have hadm := isAdmissibleOrderBook_linearDensity
    (cB := 100) (cA := 100) (UB := 1 / 2) (UA := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb0 : bestBid (21 / 100) (2 / 100) = 2 / 10 := by simp only [bestBid_apply]; norm_num
  have hcum : cumLiquidityBid (linearDensityBid 100 (1 / 2))
      (bestBid (21 / 100) (2 / 100)) = 20 := by
    rw [hb0, cumLiquidityBid_linearDensityBid_of_le _ (by norm_num) (by norm_num)]; norm_num
  have hinvB : invLiquidityBid (linearDensityBid 100 (1 / 2))
      (cumLiquidityBid (linearDensityBid 100 (1 / 2)) (bestBid (21 / 100) (2 / 100))) = 2 / 10 := by
    rw [hcum, invLiquidityBid_linearDensityBid _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hinvA : invLiquidityAsk (linearDensityAsk 100 (1 / 2)) 0 = 0 := invLiquidityAsk_zero _
  have hpU : jumpMidPrice (linearDensityBid 100 (1 / 2)) (linearDensityAsk 100 (1 / 2))
      (21 / 100) (cumLiquidityBid (linearDensityBid 100 (1 / 2))
        (bestBid (21 / 100) (2 / 100))) 0 = 11 / 100 := by
    rw [jumpMidPrice_apply, hinvA, hinvB]; norm_num
  have hdU : jumpResilient (linearDensityBid 100 (1 / 2)) (linearDensityAsk 100 (1 / 2))
      (3 / 10) (20 / 100) (cumLiquidityBid (linearDensityBid 100 (1 / 2))
        (bestBid (21 / 100) (2 / 100))) 0 = 13 / 100 := by
    rw [jumpResilient_apply, hinvA, hinvB]; norm_num
  have hsU : jumpSpread (linearDensityBid 100 (1 / 2)) (linearDensityAsk 100 (1 / 2))
      (2 / 100) (cumLiquidityBid (linearDensityBid 100 (1 / 2))
        (bestBid (21 / 100) (2 / 100))) 0 = 22 / 100 := by
    rw [jumpSpread_apply, hinvA, hinvB]; norm_num
  have hbU : bestBid (11 / 100) (22 / 100) = 0 := by simp only [bestBid_apply]; norm_num
  refine ⟨hadm, by linarith, by linarith, le_rfl, ⟨by linarith, le_rfl⟩, ?_, ?_, by norm_num, ?_⟩
  · rw [hpU, hsU, hbU]
  · rw [hpU, hsU, hbU, hdU]; norm_num
  · rw [hpU, hdU, hsU, interJumpBid_eq, hbU]
    have hexp1500 : Real.exp (-1500) ≤ 1 / 1501 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp (1500 : ℝ)] : (1501 : ℝ) ≤ Real.exp 1500)
    have hexp5000 : 0 ≤ Real.exp (-5000) := Real.exp_nonneg _
    have heq_r : -(15120 : ℝ) * (25 / 252 - 0) = -1500 := by ring
    have heq_rho : -(50400 : ℝ) * (25 / 252 - 0) = -5000 := by ring
    rw [heq_r, heq_rho]
    linarith

end QuotePositivity

end Papers.arxiv_2511_02518
