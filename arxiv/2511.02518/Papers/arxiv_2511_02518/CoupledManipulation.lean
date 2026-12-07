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

public import Papers.arxiv_2511_02518.ExecutionCosts
public import Papers.arxiv_2511_02518.LinearOrderBook
public import Papers.arxiv_2511_02518.UnderlyingNoArbitrage

/-!
# Coupled Markets and Terminal Manipulation

Formalization of coupled-market terminal mid-price distortion bounds, pure execution P&L quadratic
volume bounds, and Proposition 3.3 (terminal no-arbitrage condition in the coupled market, with
the two-sided density repair and counterexample under upper density bounds alone) from Paulin
Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market
impact* (`main.tex`, `arXiv:2511.02518v2`, §3.2).

## Main declarations

- `impulseTerminalWeight`, `terminalMidPriceShift`, `terminalPriceDistortion_le_half_sum_inv`
- `coupledTerminalPnLDiff`, `coupledTerminalPnLDiff_eq_sub`, `coupledTerminalPnLDiff_le`,
  `pureExecPnLDiff_le_quadratic_volume`
- `invLiquidityBid_le_div_of_ge`, `invLiquidityAsk_le_div_of_ge`,
  `terminalPriceDistortion_le_div_mul_volume`, `coupledTerminalPnLDiff_le_of_twoSided_density`,
  `coupledTerminalPnLDiff_lt_zero_of_twoSided_density`,
  `coupledTerminalPnLDiff_le_of_const_density`, `coupledTerminalPnLDiff_lt_zero_of_const_density`
- `exists_coupled_terminal_pnl_gt_rhs_of_upper_density_bound`,
  `exists_coupled_terminal_pnl_eq_zero_of_const_density`

## Source correspondence

- `\label{PROP:market_making_no_arb_coupled_cost_gain}`, `\label{eq:terminal_noarb}`,
  `\label{eq:deltaT_basic}`, `\label{EQN:market_making_no_arbitrage_coupled_market}`,
  `\label{eq:deltaT_sumxi}` (`main.tex` §3.2): all declarations in this module.

## Formalization notes

1. **Proposition 3.3 (`\label{PROP:market_making_no_arb_coupled_cost_gain}`, `main.tex` lines
   674–743)**:
   (a) The upper bound `f_A ≤ m, f_B ≤ m` gives `Φ⁻¹(y) ≥ y / m`, opposite to the upper bound
   needed to deduce Eq. (3.5) (`Δ_T ≤ V_T / (2m)`) from Eq. (3.3). Under the upper density bound
   alone, both Eq. (3.5) and Eq. (3.2) can fail
   (`exists_coupled_terminal_pnl_gt_rhs_of_upper_density_bound`). Adding a lower bound
   `0 < mMin ≤ f_B, f_A` on the truncated support restores Eq. (3.5) with `mMin`
   (`terminalPriceDistortion_le_div_mul_volume`) and yields
   `coupledTerminalPnLDiff_le_of_twoSided_density` (and Eq. (3.2) when `mMin = m` in
   `coupledTerminalPnLDiff_le_of_const_density`).
   (b) Lines 720 and 742 claim that when `|i| * Lφ ≤ δ * m` and `H̄_T ≥ 1`, the right-hand side is
   strictly negative. When `c = 0` and `Δ_T = 0` (e.g., `ξ_0^+ = 0` with `H̄_T = 1`), both
   `ΔΠ̂_T = 0` and the Eq. (3.2) right-hand side equals `0`
   (`exists_coupled_terminal_pnl_eq_zero_of_const_density`). Strict negativity holds under the
   repaired condition `0 < |pTH - pT0| ∨ 0 < c`
   (`coupledTerminalPnLDiff_lt_zero_of_twoSided_density`,
   `coupledTerminalPnLDiff_lt_zero_of_const_density`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2511_02518

section CoupledTerminalManipulation

/-- Single-impulse terminal mid-price shift factor at maturity `T` from an impulse at time `u`:
`w(u) = η / 2 + ((1 - η) / 2) * exp(-r * (T - u))` (`main.tex` lines 693–697). -/
def impulseTerminalWeight (η r T u : ℝ) : ℝ :=
  η / 2 + (1 - η) / 2 * Real.exp (-r * (T - u))

/-- Function-level unfolding of `impulseTerminalWeight`. -/
theorem impulseTerminalWeight_def (η r T : ℝ) : impulseTerminalWeight η r T =
    fun u ↦ η / 2 + (1 - η) / 2 * Real.exp (-r * (T - u)) := by rfl

/-- Pointwise evaluation of `impulseTerminalWeight`. -/
@[simp, grind =]
theorem impulseTerminalWeight_apply (η r T u : ℝ) :
    impulseTerminalWeight η r T u = η / 2 + (1 - η) / 2 * Real.exp (-r * (T - u)) := by rfl

/-- Non-negativity of `impulseTerminalWeight` for `η ∈ [0, 1]`. -/
theorem impulseTerminalWeight_nonneg {η r T u : ℝ} (hη : η ∈ Icc 0 1) :
    0 ≤ impulseTerminalWeight η r T u := by
  rw [impulseTerminalWeight_apply]
  have h1 : 0 ≤ (1 - η) / 2 * Real.exp (-r * (T - u)) :=
    mul_nonneg (by linarith [hη.2]) (Real.exp_nonneg _)
  linarith [hη.1]

/-- Upper bound `impulseTerminalWeight η r T u ≤ 1 / 2` for `η ∈ [0, 1]`, `0 ≤ r`, and `u ≤ T`
(`main.tex` line 699). -/
theorem impulseTerminalWeight_le_half {η r T u : ℝ} (hη : η ∈ Icc 0 1) (hr : 0 ≤ r)
    (huT : u ≤ T) : impulseTerminalWeight η r T u ≤ 1 / 2 := by
  rw [impulseTerminalWeight_apply]
  have hexp : Real.exp (-r * (T - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hexp (by linarith [hη.2] : 0 ≤ (1 - η) / 2)]

/-- Absolute-value bound `|impulseTerminalWeight η r T u| ≤ 1 / 2` for `η ∈ [0, 1]`, `0 ≤ r`,
`u ≤ T`. -/
theorem abs_impulseTerminalWeight_le_half {η r T u : ℝ} (hη : η ∈ Icc 0 1) (hr : 0 ≤ r)
    (huT : u ≤ T) : |impulseTerminalWeight η r T u| ≤ 1 / 2 := by
  rw [abs_of_nonneg (impulseTerminalWeight_nonneg hη)]
  exact impulseTerminalWeight_le_half hη hr huT

/-- Total terminal mid-price shift `P_T^(H) - P_T^(0)` generated by `nBuy` buy impulses
`(τ_j, ξ_j^+)` and `nSell` sell impulses `(ν_i, ξ_i^-)` (`main.tex` lines 691–700). -/
def terminalMidPriceShift (fB fA : ℝ → ℝ) (η r T : ℝ) (nSell nBuy : ℕ)
    (ν ξMinus τ ξPlus : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range nBuy,
    impulseTerminalWeight η r T (τ j) * invLiquidityAsk fA (ξPlus j)) -
  (∑ i ∈ Finset.range nSell,
    impulseTerminalWeight η r T (ν i) * invLiquidityBid fB (ξMinus i))

/-- Function-level unfolding of `terminalMidPriceShift`. -/
theorem terminalMidPriceShift_def (fB fA : ℝ → ℝ) (η r T : ℝ) (nSell nBuy : ℕ) :
    terminalMidPriceShift fB fA η r T nSell nBuy = fun ν ξMinus τ ξPlus ↦
      (∑ j ∈ Finset.range nBuy,
        impulseTerminalWeight η r T (τ j) * invLiquidityAsk fA (ξPlus j)) -
      (∑ i ∈ Finset.range nSell,
        impulseTerminalWeight η r T (ν i) * invLiquidityBid fB (ξMinus i)) := by rfl

/-- Pointwise evaluation of `terminalMidPriceShift`. -/
@[simp, grind =]
theorem terminalMidPriceShift_apply (fB fA : ℝ → ℝ) (η r T : ℝ) (nSell nBuy : ℕ)
    (ν ξMinus τ ξPlus : ℕ → ℝ) :
    terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus =
      (∑ j ∈ Finset.range nBuy,
        impulseTerminalWeight η r T (τ j) * invLiquidityAsk fA (ξPlus j)) -
      (∑ i ∈ Finset.range nSell,
        impulseTerminalWeight η r T (ν i) * invLiquidityBid fB (ξMinus i)) := by rfl

/-- Equation (3.3) (`\label{eq:deltaT_basic}`, `main.tex` lines 700–704):
`Δ_T = |P_T^(H) - P_T^(0)| ≤ (1 / 2) * (∑_{j < nBuy} Φ_A⁻¹(ξ_j^+) + ∑_{i < nSell} Φ_B⁻¹(ξ_i^-))`. -/
theorem terminalPriceDistortion_le_half_sum_inv (fB fA : ℝ → ℝ) {η r T pTH pT0 : ℝ}
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (nSell nBuy : ℕ) (ν ξMinus τ ξPlus : ℕ → ℝ)
    (hν : ∀ i < nSell, ν i ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    |pTH - pT0| ≤
      (1 / 2) * ((∑ j ∈ Finset.range nBuy, invLiquidityAsk fA (ξPlus j)) +
        (∑ i ∈ Finset.range nSell, invLiquidityBid fB (ξMinus i))) := by
  rw [hp, terminalMidPriceShift_apply]
  have hBuy_nn : 0 ≤ ∑ j ∈ Finset.range nBuy,
      impulseTerminalWeight η r T (τ j) * invLiquidityAsk fA (ξPlus j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (impulseTerminalWeight_nonneg hη) (invLiquidityAsk_nonneg fA (ξPlus j))
  have hSell_nn : 0 ≤ ∑ i ∈ Finset.range nSell,
      impulseTerminalWeight η r T (ν i) * invLiquidityBid fB (ξMinus i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (impulseTerminalWeight_nonneg hη) (invLiquidityBid_nonneg fB (ξMinus i))
  have hBuy_le : ∑ j ∈ Finset.range nBuy,
      impulseTerminalWeight η r T (τ j) * invLiquidityAsk fA (ξPlus j) ≤
      (1 / 2) * ∑ j ∈ Finset.range nBuy, invLiquidityAsk fA (ξPlus j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right
        (impulseTerminalWeight_le_half hη hr (hτ j (Finset.mem_range.mp hj)))
        (invLiquidityAsk_nonneg fA (ξPlus j))
  have hSell_le : ∑ i ∈ Finset.range nSell,
      impulseTerminalWeight η r T (ν i) * invLiquidityBid fB (ξMinus i) ≤
      (1 / 2) * ∑ i ∈ Finset.range nSell, invLiquidityBid fB (ξMinus i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right
        (impulseTerminalWeight_le_half hη hr (hν i (Finset.mem_range.mp hi)))
        (invLiquidityBid_nonneg fB (ξMinus i))
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Terminal coupled-market P&L difference
`ΔΠ̂_T = (Π_T^(H) + i * φ(P_T^(H))) - (Π_T^(0) + i * φ(P_T^(0)))` (`main.tex` lines 680–683). -/
def coupledTerminalPnLDiff (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (i : ℤ) (φ : ℝ → ℝ) (pTH pT0 : ℝ) : ℝ :=
  pureExecPnL fB fA c 0 0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus +
    (i : ℝ) * (φ pTH - φ pT0)

/-- Function-level unfolding of `coupledTerminalPnLDiff`. -/
theorem coupledTerminalPnLDiff_def (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ) :
    coupledTerminalPnLDiff fB fA c nSell nBuy =
      fun pSell sSell ξMinus pBuy sBuy ξPlus (i : ℤ) (φ : ℝ → ℝ) pTH pT0 ↦
        pureExecPnL fB fA c 0 0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus +
          (i : ℝ) * (φ pTH - φ pT0) := by rfl

/-- Pointwise evaluation of `coupledTerminalPnLDiff`. -/
@[simp, grind =]
theorem coupledTerminalPnLDiff_apply (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (i : ℤ) (φ : ℝ → ℝ) (pTH pT0 : ℝ) :
    coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus i φ pTH pT0 =
      pureExecPnL fB fA c 0 0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus +
        (i : ℝ) * (φ pTH - φ pT0) := by rfl

/-- Decomposition of `coupledTerminalPnLDiff` for arbitrary initial underlying inventory `q0` and
initial mid-price `p0` (`\label{eq:terminal_noarb}`, `main.tex` lines 680–683). -/
theorem coupledTerminalPnLDiff_eq_sub (fB fA : ℝ → ℝ) (c q0 p0 : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (i : ℤ) (φ : ℝ → ℝ) (pTH pT0 : ℝ) :
    (pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus + (i : ℝ) * φ pTH) -
      (q0 * p0 + (i : ℝ) * φ pT0) =
      coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus i φ pTH pT0 := by
  simp only [coupledTerminalPnLDiff_apply, pureExecPnL_apply]; ring

/-- Equation (3.4) (`\label{EQN:market_making_no_arbitrage_coupled_market}`, `main.tex` lines
714–718): general pathwise upper bound on `ΔΠ̂_T` for an `Lφ`-Lipschitz option payoff `φ`. -/
theorem coupledTerminalPnLDiff_le {fB fA : ℝ → ℝ} {UB UA δ Lφ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (c : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (i : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|) (pTH pT0 : ℝ) :
    coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus i φ pTH pT0 ≤
      |(i : ℝ)| * Lφ * |pTH - pT0| -
        (δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus -
        (∑ k ∈ Finset.range nSell, ∫ y in Ioc 0 (ξMinus k), invLiquidityBid fB y) -
        (∑ j ∈ Finset.range nBuy, ∫ y in Ioc 0 (ξPlus j), invLiquidityAsk fA y) -
        c * totalInterventions nSell nBuy := by
  rw [coupledTerminalPnLDiff_apply,
    pureExecPnL_eq_mark_to_mid h c 0 0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy,
    totalTradedVolume_apply]
  have hsum_sSell : δ * (∑ k ∈ Finset.range nSell, ξMinus k) ≤
      ∑ k ∈ Finset.range nSell, sSell k * ξMinus k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_right (hsSell k (Finset.mem_range.mp hk))
        (hSell k (Finset.mem_range.mp hk)).1
  have hsum_sBuy : δ * (∑ j ∈ Finset.range nBuy, ξPlus j) ≤
      ∑ j ∈ Finset.range nBuy, sBuy j * ξPlus j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hsBuy j (Finset.mem_range.mp hj))
        (hBuy j (Finset.mem_range.mp hj)).1
  have hopt : (i : ℝ) * (φ pTH - φ pT0) ≤ |(i : ℝ)| * Lφ * |pTH - pT0| := by
    calc (i : ℝ) * (φ pTH - φ pT0) ≤ |(i : ℝ)| * |φ pTH - φ pT0| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |(i : ℝ)| * (Lφ * |pTH - pT0|) :=
          mul_le_mul_of_nonneg_left (hφ pTH pT0) (abs_nonneg _)
      _ = |(i : ℝ)| * Lφ * |pTH - pT0| := by ring
  linarith

private lemma sq_sum_range_le (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, f k) ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, (f k) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set S : ℝ := ∑ k ∈ Finset.range n, f k
      set Q : ℝ := ∑ k ∈ Finset.range n, (f k) ^ 2
      have hid : (n : ℝ) * (((n : ℝ) + 1) * (Q + (f n) ^ 2) - (S + f n) ^ 2) =
          ((n : ℝ) + 1) * ((n : ℝ) * Q - S ^ 2) + (S - (n : ℝ) * f n) ^ 2 := by ring
      have hnn : 0 ≤ (n : ℝ) * (((n : ℝ) + 1) * (Q + (f n) ^ 2) - (S + f n) ^ 2) := by
        rw [hid]
        exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ih)) (sq_nonneg _)
      linarith [nonneg_of_mul_nonneg_right hnn hn_pos]

private lemma sq_add_sum_range_le (nSell nBuy : ℕ) (ξMinus ξPlus : ℕ → ℝ) :
    (totalTradedVolume nSell nBuy ξMinus ξPlus) ^ 2 ≤
      totalInterventions nSell nBuy *
        ((∑ k ∈ Finset.range nSell, (ξMinus k) ^ 2) +
          (∑ j ∈ Finset.range nBuy, (ξPlus j) ^ 2)) := by
  rw [totalTradedVolume_apply, totalInterventions_apply]
  have hA := sq_sum_range_le nSell ξMinus; have hB := sq_sum_range_le nBuy ξPlus
  set A : ℝ := ∑ k ∈ Finset.range nSell, ξMinus k; set B : ℝ := ∑ j ∈ Finset.range nBuy, ξPlus j
  set SA : ℝ := ∑ k ∈ Finset.range nSell, (ξMinus k) ^ 2
  set SB : ℝ := ∑ j ∈ Finset.range nBuy, (ξPlus j) ^ 2
  rcases Nat.eq_zero_or_pos nSell with rfl | hnS
  · simp only [A, SA, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]; exact hB
  · rcases Nat.eq_zero_or_pos nBuy with rfl | hnB
    · simp only [B, SB, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]; exact hA
    · have ha : (0 : ℝ) < nSell := Nat.cast_pos.mpr hnS
      have hb : (0 : ℝ) < nBuy := Nat.cast_pos.mpr hnB
      have hid : (nSell : ℝ) * (nBuy : ℝ) *
          (((nSell : ℝ) + (nBuy : ℝ)) * (SA + SB) - (A + B) ^ 2) =
          (nBuy : ℝ) * ((nSell : ℝ) + (nBuy : ℝ)) * ((nSell : ℝ) * SA - A ^ 2) +
            (nSell : ℝ) * ((nSell : ℝ) + (nBuy : ℝ)) * ((nBuy : ℝ) * SB - B ^ 2) +
            ((nBuy : ℝ) * A - (nSell : ℝ) * B) ^ 2 := by ring
      have hnn : 0 ≤ (nSell : ℝ) * (nBuy : ℝ) *
          (((nSell : ℝ) + (nBuy : ℝ)) * (SA + SB) - (A + B) ^ 2) := by
        rw [hid]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hA))
          (mul_nonneg (by positivity) (sub_nonneg.mpr hB))) (sq_nonneg _)
      linarith [nonneg_of_mul_nonneg_right hnn (mul_pos ha hb)]

/-- Quadratic traded-volume upper bound on pure execution P&L under upper density bounds
`f_B ≤ m` and `f_A ≤ m` (`main.tex` lines 730–734):
`Π_T^(H) - Π_T^(0) ≤ -(δ / 2) * V_T - V_T ^ 2 / (2 * m * H̄_T) - c * H̄_T`. -/
theorem pureExecPnLDiff_le_quadratic_volume {fB fA : ℝ → ℝ} {UB UA m δ : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m)
    (hfB : ∀ u ≤ 0, fB u ≤ m) (hfA : ∀ u ≥ 0, fA u ≤ m) (c : ℝ)
    (nSell nBuy : ℕ) (hn : 0 < nSell + nBuy)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j) :
    pureExecPnL fB fA c 0 0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus ≤
      -(δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus -
        (totalTradedVolume nSell nBuy ξMinus ξPlus) ^ 2 /
          (2 * m * totalInterventions nSell nBuy) -
        c * totalInterventions nSell nBuy := by
  have hbase := coupledTerminalPnLDiff_le (Lφ := 0) h c nSell nBuy
    pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy hsSell hsBuy 0 (fun _ ↦ 0)
    (fun _ _ ↦ by simp) 0 0
  simp only [coupledTerminalPnLDiff_apply, Int.cast_zero, zero_mul, add_zero, abs_zero] at hbase
  have hqSell : (∑ k ∈ Finset.range nSell, (ξMinus k) ^ 2) / (2 * m) ≤
      ∑ k ∈ Finset.range nSell, ∫ y in Ioc 0 (ξMinus k), invLiquidityBid fB y := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k hk ↦
      sq_div_two_mul_le_setIntegral_invLiquidityBid h.integrable hm hfB
        (hSell k (Finset.mem_range.mp hk))
  have hqBuy : (∑ j ∈ Finset.range nBuy, (ξPlus j) ^ 2) / (2 * m) ≤
      ∑ j ∈ Finset.range nBuy, ∫ y in Ioc 0 (ξPlus j), invLiquidityAsk fA y := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j hj ↦
      sq_div_two_mul_le_setIntegral_invLiquidityAsk h hm hfA
        (hBuy j (Finset.mem_range.mp hj))
  have hH_pos : 0 < totalInterventions nSell nBuy := by
    rw [totalInterventions_apply]; exact_mod_cast hn
  have hcs : (totalTradedVolume nSell nBuy ξMinus ξPlus) ^ 2 /
      (2 * m * totalInterventions nSell nBuy) ≤
      ((∑ k ∈ Finset.range nSell, (ξMinus k) ^ 2) +
        (∑ j ∈ Finset.range nBuy, (ξPlus j) ^ 2)) / (2 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (sq_add_sum_range_le nSell nBuy ξMinus ξPlus) (by positivity : 0 ≤ 2 * m)
    linarith
  rw [add_div] at hcs; linarith

private lemma cumLiquidityBid_ge_mul_of_ge {fB fA : ℝ → ℝ} {UB UA mMin x : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hfB_low : ∀ u ∈ Ioc (-UB) 0, mMin ≤ fB u)
    (hx : x ∈ Icc 0 UB) : mMin * x ≤ cumLiquidityBid fB x := by
  rw [cumLiquidityBid_apply]
  have hle : ∫ _ in Ioc (-x) 0, mMin ≤ ∫ u in Ioc (-x) 0, fB u :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      (h.integrable.integrableOn_bid_Ioc x) measurableSet_Ioc
      fun u hu ↦ hfB_low u ⟨lt_of_le_of_lt (neg_le_neg hx.2) hu.1, hu.2⟩
  have hconst : ∫ _ in Ioc (-x) 0, mMin = mMin * x := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (neg_nonpos.mpr hx.1),
      sub_neg_eq_add, zero_add, mul_comm]
  exact hconst.symm.trans_le hle

private lemma cumLiquidityAsk_ge_mul_of_ge {fB fA : ℝ → ℝ} {UB UA mMin x : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hfA_low : ∀ u ∈ Ioc 0 UA, mMin ≤ fA u)
    (hx : x ∈ Icc 0 UA) : mMin * x ≤ cumLiquidityAsk fA x := by
  rw [cumLiquidityAsk_apply]
  have hle : ∫ _ in Ioc 0 x, mMin ≤ ∫ u in Ioc 0 x, fA u :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      (h.integrable.integrableOn_ask_Ioc x) measurableSet_Ioc
      fun u hu ↦ hfA_low u ⟨hu.1, hu.2.trans hx.2⟩
  have hconst : ∫ _ in Ioc 0 x, mMin = mMin * x := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx.1, sub_zero, mul_comm]
  exact hconst.symm.trans_le hle

/-- Upper bound `Φ_B⁻¹(y) ≤ y / mMin` under a positive lower density bound `mMin ≤ f_B` on
`(-U_B, 0]`. -/
theorem invLiquidityBid_le_div_of_ge {fB fA : ℝ → ℝ} {UB UA mMin b y : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hmMin : 0 < mMin)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, mMin ≤ fB u) (hy : y ∈ Icc 0 (cumLiquidityBid fB b)) :
    invLiquidityBid fB y ≤ y / mMin := by
  have h1 := cumLiquidityBid_ge_mul_of_ge h hfB_low (invLiquidityBid_mem_Icc h hy)
  rw [cumLiquidityBid_invLiquidityBid h.integrable hy] at h1
  exact (le_div_iff₀' hmMin).mpr h1

/-- Upper bound `Φ_A⁻¹(y) ≤ y / mMin` under a positive lower density bound `mMin ≤ f_A` on
`(0, U_A]`. -/
theorem invLiquidityAsk_le_div_of_ge {fB fA : ℝ → ℝ} {UB UA mMin y : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hmMin : 0 < mMin)
    (hfA_low : ∀ u ∈ Ioc 0 UA, mMin ≤ fA u) (hy : y ∈ Icc 0 (totalLiquidityAsk fA)) :
    invLiquidityAsk fA y ≤ y / mMin := by
  have h1 := cumLiquidityAsk_ge_mul_of_ge h hfA_low (invLiquidityAsk_mem_Icc h hy)
  rw [cumLiquidityAsk_invLiquidityAsk h hy] at h1
  exact (le_div_iff₀' hmMin).mpr h1

/-- Repaired Equation (3.5) (`\label{eq:deltaT_sumxi}`, `main.tex` line 728): under positive lower
density bounds `mMin ≤ f_B` on `(-U_B, 0]` and `mMin ≤ f_A` on `(0, U_A]`,
`Δ_T = |P_T^(H) - P_T^(0)| ≤ (1 / (2 * mMin)) * V_T`. -/
theorem terminalPriceDistortion_le_div_mul_volume {fB fA : ℝ → ℝ}
    {UB UA mMin η r T pTH pT0 : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hmMin : 0 < mMin)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, mMin ≤ fB u) (hfA_low : ∀ u ∈ Ioc 0 UA, mMin ≤ fA u)
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (nSell nBuy : ℕ)
    (pSell sSell ν ξMinus τ ξPlus : ℕ → ℝ)
    (hν : ∀ k < nSell, ν k ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    |pTH - pT0| ≤ (1 / (2 * mMin)) * totalTradedVolume nSell nBuy ξMinus ξPlus := by
  have hbase := terminalPriceDistortion_le_half_sum_inv fB fA hη hr nSell nBuy
    ν ξMinus τ ξPlus hν hτ hp
  have hAsk : ∑ j ∈ Finset.range nBuy, invLiquidityAsk fA (ξPlus j) ≤
      (∑ j ∈ Finset.range nBuy, ξPlus j) / mMin := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j hj ↦
      invLiquidityAsk_le_div_of_ge h hmMin hfA_low (hBuy j (Finset.mem_range.mp hj))
  have hBid : ∑ k ∈ Finset.range nSell, invLiquidityBid fB (ξMinus k) ≤
      (∑ k ∈ Finset.range nSell, ξMinus k) / mMin := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k hk ↦
      invLiquidityBid_le_div_of_ge h hmMin hfB_low (hSell k (Finset.mem_range.mp hk))
  rw [totalTradedVolume_apply]
  have hcomb : (1 / 2) * ((∑ j ∈ Finset.range nBuy, invLiquidityAsk fA (ξPlus j)) +
      (∑ k ∈ Finset.range nSell, invLiquidityBid fB (ξMinus k))) ≤
      (1 / (2 * mMin)) * ((∑ k ∈ Finset.range nSell, ξMinus k) +
        (∑ j ∈ Finset.range nBuy, ξPlus j)) := by
    calc (1 / 2) * ((∑ j ∈ Finset.range nBuy, invLiquidityAsk fA (ξPlus j)) +
            (∑ k ∈ Finset.range nSell, invLiquidityBid fB (ξMinus k))) ≤
          (1 / 2) * ((∑ j ∈ Finset.range nBuy, ξPlus j) / mMin +
            (∑ k ∈ Finset.range nSell, ξMinus k) / mMin) := by linarith
      _ = (1 / (2 * mMin)) * ((∑ k ∈ Finset.range nSell, ξMinus k) +
            (∑ j ∈ Finset.range nBuy, ξPlus j)) := by ring
  exact hbase.trans hcomb

/-- Repaired Proposition 3.3 (`\label{PROP:market_making_no_arb_coupled_cost_gain}`) under two-sided
density bounds `mMin ≤ f_B ≤ m` on `(-U_B, 0]` and `mMin ≤ f_A ≤ m` on `(0, U_A]`:
`ΔΠ̂_T ≤ -(δ * mMin - |i| * Lφ) * Δ_T - (2 * mMin ^ 2 / (m * H̄_T)) * Δ_T ^ 2 - c * H̄_T`. -/
theorem coupledTerminalPnLDiff_le_of_twoSided_density {fB fA : ℝ → ℝ}
    {UB UA mMin m δ Lφ η r T pTH pT0 : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hmMin : 0 < mMin) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, mMin ≤ fB u) (hfA_low : ∀ u ∈ Ioc 0 UA, mMin ≤ fA u)
    (hfB_up : ∀ u ≤ 0, fB u ≤ m) (hfA_up : ∀ u ≥ 0, fA u ≤ m)
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (c : ℝ) (nSell nBuy : ℕ) (hn : 0 < nSell + nBuy)
    (pSell sSell ν ξMinus pBuy sBuy τ ξPlus : ℕ → ℝ)
    (hν : ∀ k < nSell, ν k ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (i : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus i φ pTH pT0 ≤
      -(δ * mMin - |(i : ℝ)| * Lφ) * |pTH - pT0| -
        (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) * |pTH - pT0| ^ 2 -
        c * totalInterventions nSell nBuy := by
  have hpnl := pureExecPnLDiff_le_quadratic_volume h hm hfB_up hfA_up c nSell nBuy hn
    pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy hsSell hsBuy
  have hdist := terminalPriceDistortion_le_div_mul_volume h hmMin hfB_low hfA_low hη hr
    nSell nBuy pSell sSell ν ξMinus τ ξPlus hν hτ hSell hBuy hp
  have hV_ge : 2 * mMin * |pTH - pT0| ≤ totalTradedVolume nSell nBuy ξMinus ξPlus := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * mMin)
    have hne : 2 * mMin ≠ 0 := by positivity
    rwa [← mul_assoc, mul_one_div_cancel hne, one_mul] at hmul
  have hH_pos : 0 < totalInterventions nSell nBuy := by
    rw [totalInterventions_apply]; exact_mod_cast hn
  have hlin_le : (δ / 2) * (2 * mMin * |pTH - pT0|) ≤
      (δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus :=
    mul_le_mul_of_nonneg_left hV_ge (by positivity)
  have hsq_le : (2 * mMin * |pTH - pT0|) ^ 2 / (2 * m * totalInterventions nSell nBuy) ≤
      (totalTradedVolume nSell nBuy ξMinus ξPlus) ^ 2 /
        (2 * m * totalInterventions nSell nBuy) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hV_ge 2) (by positivity)
  have hopt : (i : ℝ) * (φ pTH - φ pT0) ≤ |(i : ℝ)| * Lφ * |pTH - pT0| := by
    calc (i : ℝ) * (φ pTH - φ pT0) ≤ |(i : ℝ)| * |φ pTH - φ pT0| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |(i : ℝ)| * (Lφ * |pTH - pT0|) :=
          mul_le_mul_of_nonneg_left (hφ pTH pT0) (abs_nonneg _)
      _ = |(i : ℝ)| * Lφ * |pTH - pT0| := by ring
  have hquad_eq : (2 * mMin * |pTH - pT0|) ^ 2 / (2 * m * totalInterventions nSell nBuy) =
      (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) * |pTH - pT0| ^ 2 := by ring
  rw [coupledTerminalPnLDiff_apply]; linarith

/-- Strict negativity in repaired Proposition 3.3 under two-sided density bounds when
`|i| * Lφ ≤ δ * mMin`, `0 ≤ c`, `0 < nSell + nBuy`, and `0 < |pTH - pT0| ∨ 0 < c`
(`main.tex` lines 720, 742). -/
theorem coupledTerminalPnLDiff_lt_zero_of_twoSided_density {fB fA : ℝ → ℝ}
    {UB UA mMin m δ Lφ η r T pTH pT0 : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hmMin : 0 < mMin) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, mMin ≤ fB u) (hfA_low : ∀ u ∈ Ioc 0 UA, mMin ≤ fA u)
    (hfB_up : ∀ u ≤ 0, fB u ≤ m) (hfA_up : ∀ u ≥ 0, fA u ≤ m)
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (c : ℝ) (hc : 0 ≤ c) (nSell nBuy : ℕ)
    (hn : 0 < nSell + nBuy)
    (pSell sSell ν ξMinus pBuy sBuy τ ξPlus : ℕ → ℝ)
    (hν : ∀ k < nSell, ν k ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (i : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (hcap : |(i : ℝ)| * Lφ ≤ δ * mMin)
    (hpos : 0 < |pTH - pT0| ∨ 0 < c)
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    -(δ * mMin - |(i : ℝ)| * Lφ) * |pTH - pT0| -
        (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) * |pTH - pT0| ^ 2 -
        c * totalInterventions nSell nBuy < 0 ∧
      coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
        i φ pTH pT0 < 0 := by
  have hle := coupledTerminalPnLDiff_le_of_twoSided_density h hmMin hm hδ
    hfB_low hfA_low hfB_up hfA_up hη hr c nSell nBuy hn
    pSell sSell ν ξMinus pBuy sBuy τ ξPlus hν hτ hSell hBuy hsSell hsBuy i φ hφ hp
  have hH_pos : 0 < totalInterventions nSell nBuy := by
    rw [totalInterventions_apply]; exact_mod_cast hn
  have hcoeff : 0 ≤ δ * mMin - |(i : ℝ)| * Lφ := sub_nonneg.mpr hcap
  have hlin_nn : 0 ≤ (δ * mMin - |(i : ℝ)| * Lφ) * |pTH - pT0| :=
    mul_nonneg hcoeff (abs_nonneg _)
  have hquad_coeff : 0 < 2 * mMin ^ 2 / (m * totalInterventions nSell nBuy) := by positivity
  have hrhs_lt : -(δ * mMin - |(i : ℝ)| * Lφ) * |pTH - pT0| -
      (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) * |pTH - pT0| ^ 2 -
      c * totalInterventions nSell nBuy < 0 := by
    rcases hpos with hΔ | hc_pos
    · have hquad_pos : 0 < (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) *
          |pTH - pT0| ^ 2 := mul_pos hquad_coeff (sq_pos_of_pos hΔ)
      have hc_nn : 0 ≤ c * totalInterventions nSell nBuy := mul_nonneg hc hH_pos.le
      linarith
    · have hquad_nn : 0 ≤ (2 * mMin ^ 2 / (m * totalInterventions nSell nBuy)) *
          |pTH - pT0| ^ 2 := mul_nonneg hquad_coeff.le (sq_nonneg _)
      have hc_pos_mul : 0 < c * totalInterventions nSell nBuy := mul_pos hc_pos hH_pos
      linarith
  exact ⟨hrhs_lt, hle.trans_lt hrhs_lt⟩

/-- Exact Equation (3.2) (`\label{eq:terminal_noarb}`, `main.tex` lines 680–687) for a constant
depth bound `mMin = m` on the truncated support (`f_B = m` on `(-U_B, 0]`, `f_A = m` on `(0, U_A]`):
`ΔΠ̂_T ≤ -(δ * m - |i| * Lφ) * Δ_T - (2 * m / H̄_T) * Δ_T ^ 2 - c * H̄_T`. -/
theorem coupledTerminalPnLDiff_le_of_const_density {fB fA : ℝ → ℝ}
    {UB UA m δ Lφ η r T pTH pT0 : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, m ≤ fB u) (hfA_low : ∀ u ∈ Ioc 0 UA, m ≤ fA u)
    (hfB_up : ∀ u ≤ 0, fB u ≤ m) (hfA_up : ∀ u ≥ 0, fA u ≤ m)
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (c : ℝ) (nSell nBuy : ℕ) (hn : 0 < nSell + nBuy)
    (pSell sSell ν ξMinus pBuy sBuy τ ξPlus : ℕ → ℝ)
    (hν : ∀ k < nSell, ν k ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (i : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus i φ pTH pT0 ≤
      -(δ * m - |(i : ℝ)| * Lφ) * |pTH - pT0| -
        (2 * m / totalInterventions nSell nBuy) * |pTH - pT0| ^ 2 -
        c * totalInterventions nSell nBuy := by
  have htwo := coupledTerminalPnLDiff_le_of_twoSided_density h hm hm hδ
    hfB_low hfA_low hfB_up hfA_up hη hr c nSell nBuy hn
    pSell sSell ν ξMinus pBuy sBuy τ ξPlus hν hτ hSell hBuy hsSell hsBuy i φ hφ hp
  have hsimp : 2 * m ^ 2 / (m * totalInterventions nSell nBuy) =
      2 * m / totalInterventions nSell nBuy := by
    calc 2 * m ^ 2 / (m * totalInterventions nSell nBuy) =
          (m * (2 * m)) / (m * totalInterventions nSell nBuy) := by ring
      _ = 2 * m / totalInterventions nSell nBuy :=
          mul_div_mul_left (2 * m) (totalInterventions nSell nBuy) hm.ne'
  rwa [hsimp] at htwo

/-- Strict negativity in Equation (3.2) under constant density `m` on the truncated support when
`|i| * Lφ ≤ δ * m`, `0 ≤ c`, `0 < nSell + nBuy`, and `0 < |pTH - pT0| ∨ 0 < c`
(`main.tex` lines 720, 742). -/
theorem coupledTerminalPnLDiff_lt_zero_of_const_density {fB fA : ℝ → ℝ}
    {UB UA m δ Lφ η r T pTH pT0 : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hfB_low : ∀ u ∈ Ioc (-UB) 0, m ≤ fB u) (hfA_low : ∀ u ∈ Ioc 0 UA, m ≤ fA u)
    (hfB_up : ∀ u ≤ 0, fB u ≤ m) (hfA_up : ∀ u ≥ 0, fA u ≤ m)
    (hη : η ∈ Icc 0 1) (hr : 0 ≤ r) (c : ℝ) (hc : 0 ≤ c) (nSell nBuy : ℕ)
    (hn : 0 < nSell + nBuy)
    (pSell sSell ν ξMinus pBuy sBuy τ ξPlus : ℕ → ℝ)
    (hν : ∀ k < nSell, ν k ≤ T) (hτ : ∀ j < nBuy, τ j ≤ T)
    (hSell : ∀ k < nSell,
      ξMinus k ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell k) (sSell k))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ k < nSell, δ ≤ sSell k) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (i : ℤ) (φ : ℝ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (hcap : |(i : ℝ)| * Lφ ≤ δ * m)
    (hpos : 0 < |pTH - pT0| ∨ 0 < c)
    (hp : pTH - pT0 = terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus) :
    -(δ * m - |(i : ℝ)| * Lφ) * |pTH - pT0| -
        (2 * m / totalInterventions nSell nBuy) * |pTH - pT0| ^ 2 -
        c * totalInterventions nSell nBuy < 0 ∧
      coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
        i φ pTH pT0 < 0 := by
  have htwo := coupledTerminalPnLDiff_lt_zero_of_twoSided_density h hm hm hδ
    hfB_low hfA_low hfB_up hfA_up hη hr c hc nSell nBuy hn
    pSell sSell ν ξMinus pBuy sBuy τ ξPlus hν hτ hSell hBuy hsSell hsBuy i φ hφ hcap hpos hp
  have hsimp : 2 * m ^ 2 / (m * totalInterventions nSell nBuy) =
      2 * m / totalInterventions nSell nBuy := by
    calc 2 * m ^ 2 / (m * totalInterventions nSell nBuy) =
          (m * (2 * m)) / (m * totalInterventions nSell nBuy) := by ring
      _ = 2 * m / totalInterventions nSell nBuy :=
          mul_div_mul_left (2 * m) (totalInterventions nSell nBuy) hm.ne'
  rwa [hsimp] at htwo

/-- Counterexample showing that under the upper density bound `f_B ≤ m, f_A ≤ m` alone (without a
matching lower density bound), both Eq. (3.5) (`Δ_T ≤ V_T / (2m)`) and Eq. (3.2)
(`ΔΠ̂_T ≤ -(δ m - |i| Lφ) Δ_T - (2m / H̄_T) Δ_T^2 - c H̄_T`) in Proposition 3.3 fail. -/
theorem exists_coupled_terminal_pnl_gt_rhs_of_upper_density_bound :
    let fB := linearDensityBid 1 (1 / 2)
    let fA := linearDensityAsk 1 (1 / 2)
    let m : ℝ := 100
    let δ : ℝ := 2 / 100
    let c : ℝ := 0
    let η : ℝ := 1
    let r : ℝ := 1
    let T : ℝ := 1
    let nSell : ℕ := 0
    let nBuy : ℕ := 1
    let pSell : ℕ → ℝ := fun _ ↦ 1
    let sSell : ℕ → ℝ := fun _ ↦ δ
    let ν : ℕ → ℝ := fun _ ↦ 0
    let ξMinus : ℕ → ℝ := fun _ ↦ 0
    let pBuy : ℕ → ℝ := fun _ ↦ 1
    let sBuy : ℕ → ℝ := fun _ ↦ δ
    let τ : ℕ → ℝ := fun _ ↦ 0
    let ξPlus : ℕ → ℝ := fun _ ↦ 4 / 10
    let pT0 : ℝ := 1
    let pTH : ℝ := pT0 + terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus
    let ΔT : ℝ := |pTH - pT0|
    IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) ∧
      (∀ u ≤ 0, fB u ≤ m) ∧ (∀ u ≥ 0, fA u ≤ m) ∧
      (∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA)) ∧
      (1 / (2 * m)) * totalTradedVolume nSell nBuy ξMinus ξPlus < ΔT ∧
      -(δ * m - |(0 : ℝ)| * 0) * ΔT -
        (2 * m / totalInterventions nSell nBuy) * ΔT ^ 2 -
        c * totalInterventions nSell nBuy <
      coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
        0 (fun _ ↦ 0) pTH pT0 := by
  dsimp only
  have hadm := isAdmissibleOrderBook_linearDensity
    (cB := 1) (cA := 1) (UB := 1 / 2) (UA := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfB_up : ∀ u ≤ 0, linearDensityBid 1 (1 / 2) u ≤ 100 := by
    intro u _; rw [linearDensityBid_apply]
    by_cases hu : u ∈ Icc (-(1 / 2 : ℝ)) 0
    · rw [indicator_of_mem hu]; norm_num
    · rw [indicator_of_notMem hu]; norm_num
  have hfA_up : ∀ u ≥ 0, linearDensityAsk 1 (1 / 2) u ≤ 100 := by
    intro u _; rw [linearDensityAsk_apply]
    by_cases hu : u ∈ Icc (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hu]; norm_num
    · rw [indicator_of_notMem hu]; norm_num
  have htot : totalLiquidityAsk (linearDensityAsk 1 (1 / 2)) = 1 / 2 := by
    rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
  have hinvA : invLiquidityAsk (linearDensityAsk 1 (1 / 2)) (4 / 10) = 4 / 10 := by
    rw [invLiquidityAsk_linearDensityAsk _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hshift : terminalMidPriceShift (linearDensityBid 1 (1 / 2)) (linearDensityAsk 1 (1 / 2))
      1 1 1 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 4 / 10) = 2 / 10 := by
    rw [terminalMidPriceShift_apply, Finset.sum_range_one, Finset.sum_range_zero, sub_zero,
      impulseTerminalWeight_apply, hinvA]; norm_num
  have hΔT : |1 + terminalMidPriceShift (linearDensityBid 1 (1 / 2)) (linearDensityAsk 1 (1 / 2))
      1 1 1 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 4 / 10) - 1| = 2 / 10 := by
    rw [add_sub_cancel_left, hshift, abs_of_pos (by norm_num)]
  have hcost : execCostAsk (linearDensityAsk 1 (1 / 2)) (bestAsk 1 (2 / 100)) (4 / 10) =
      (1 + 1 / 100) * (4 / 10) + (4 / 10) ^ 2 / 2 := by
    rw [execCostAsk_linearDensityAsk (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      bestAsk_apply]; ring
  have hpnl : coupledTerminalPnLDiff (linearDensityBid 1 (1 / 2)) (linearDensityAsk 1 (1 / 2))
      0 0 1 (fun _ ↦ 1) (fun _ ↦ 2 / 100) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2 / 100)
      (fun _ ↦ 4 / 10) 0 (fun _ ↦ 0)
      (1 + terminalMidPriceShift (linearDensityBid 1 (1 / 2)) (linearDensityAsk 1 (1 / 2))
        1 1 1 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 4 / 10)) 1 = -21 / 250 := by
    rw [coupledTerminalPnLDiff_apply, pureExecPnL_apply, cumUnderlyingCashFlow_apply,
      Finset.sum_range_zero, Finset.sum_range_one, hcost]; norm_num
  refine ⟨hadm, hfB_up, hfA_up, ?_, ?_, ?_⟩
  · intro j _; rw [htot]; exact ⟨by norm_num, by norm_num⟩
  · rw [hΔT, totalTradedVolume_apply, Finset.sum_range_zero, Finset.sum_range_one]; norm_num
  · rw [hΔT, hpnl, totalInterventions_apply]; norm_num

/-- Counterexample showing that strict negativity `< 0` claimed in `main.tex` lines 720 and 742
fails when `c = 0` and `Δ_T = 0` (even with `|i| * Lφ ≤ δ * m` and `H̄_T = 1 ≥ 1`): taking a
zero-size buy impulse `ξ_0^+ = 0` makes both `ΔΠ̂_T = 0` and the Eq. (3.2) right-hand side
equal to `0`. -/
theorem exists_coupled_terminal_pnl_eq_zero_of_const_density :
    let fB := linearDensityBid 100 (1 / 2)
    let fA := linearDensityAsk 100 (1 / 2)
    let m : ℝ := 100
    let δ : ℝ := 2 / 100
    let c : ℝ := 0
    let η : ℝ := 1
    let r : ℝ := 1
    let T : ℝ := 1
    let nSell : ℕ := 0
    let nBuy : ℕ := 1
    let pSell : ℕ → ℝ := fun _ ↦ 1
    let sSell : ℕ → ℝ := fun _ ↦ δ
    let ν : ℕ → ℝ := fun _ ↦ 0
    let ξMinus : ℕ → ℝ := fun _ ↦ 0
    let pBuy : ℕ → ℝ := fun _ ↦ 1
    let sBuy : ℕ → ℝ := fun _ ↦ δ
    let τ : ℕ → ℝ := fun _ ↦ 0
    let ξPlus : ℕ → ℝ := fun _ ↦ 0
    let i : ℤ := 1
    let Lφ : ℝ := 1
    let φ : ℝ → ℝ := fun p ↦ p
    let pT0 : ℝ := 1
    let pTH : ℝ := pT0 + terminalMidPriceShift fB fA η r T nSell nBuy ν ξMinus τ ξPlus
    let ΔT : ℝ := |pTH - pT0|
    IsAdmissibleOrderBook fB fA (1 / 2) (1 / 2) ∧
      (∀ u ∈ Ioc (-(1 / 2 : ℝ)) 0, m ≤ fB u) ∧ (∀ u ∈ Ioc (0 : ℝ) (1 / 2), m ≤ fA u) ∧
      |(i : ℝ)| * Lφ ≤ δ * m ∧ 1 ≤ totalInterventions nSell nBuy ∧
      (∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA)) ∧
      coupledTerminalPnLDiff fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
        i φ pTH pT0 = 0 ∧
      -(δ * m - |(i : ℝ)| * Lφ) * ΔT -
        (2 * m / totalInterventions nSell nBuy) * ΔT ^ 2 -
        c * totalInterventions nSell nBuy = 0 := by
  dsimp only
  have hadm := isAdmissibleOrderBook_linearDensity
    (cB := 100) (cA := 100) (UB := 1 / 2) (UA := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfB_low : ∀ u ∈ Ioc (-(1 / 2 : ℝ)) 0, (100 : ℝ) ≤ linearDensityBid 100 (1 / 2) u := by
    intro u hu
    rw [linearDensityBid_apply, indicator_of_mem (mem_Icc.mpr ⟨hu.1.le, hu.2⟩)]
  have hfA_low : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), (100 : ℝ) ≤ linearDensityAsk 100 (1 / 2) u := by
    intro u hu
    rw [linearDensityAsk_apply, indicator_of_mem (mem_Icc.mpr ⟨hu.1.le, hu.2⟩)]
  have htot : totalLiquidityAsk (linearDensityAsk 100 (1 / 2)) = 50 := by
    rw [totalLiquidityAsk_linearDensityAsk (by norm_num)]; norm_num
  have hinvA : invLiquidityAsk (linearDensityAsk 100 (1 / 2)) 0 = 0 := by
    rw [invLiquidityAsk_linearDensityAsk _ (by norm_num) (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hshift : terminalMidPriceShift (linearDensityBid 100 (1 / 2))
      (linearDensityAsk 100 (1 / 2)) 1 1 1 0 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    rw [terminalMidPriceShift_apply, Finset.sum_range_one, Finset.sum_range_zero, sub_zero, hinvA,
      mul_zero]
  have hΔT : |1 + terminalMidPriceShift (linearDensityBid 100 (1 / 2))
      (linearDensityAsk 100 (1 / 2)) 1 1 1 0 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) - 1| = 0 := by
    rw [add_sub_cancel_left, hshift, abs_zero]
  have hcost : execCostAsk (linearDensityAsk 100 (1 / 2)) (bestAsk 1 (2 / 100)) 0 = 0 := by
    rw [execCostAsk_linearDensityAsk (by norm_num) (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hpnl : coupledTerminalPnLDiff (linearDensityBid 100 (1 / 2))
      (linearDensityAsk 100 (1 / 2)) 0 0 1 (fun _ ↦ 1) (fun _ ↦ 2 / 100) (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 2 / 100) (fun _ ↦ 0) 1 (fun p ↦ p)
      (1 + terminalMidPriceShift (linearDensityBid 100 (1 / 2))
        (linearDensityAsk 100 (1 / 2)) 1 1 1 0 1
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 1 = 0 := by
    rw [coupledTerminalPnLDiff_apply, hshift, add_zero, sub_self, mul_zero, add_zero,
      pureExecPnL_apply, cumUnderlyingCashFlow_apply, Finset.sum_range_zero,
      Finset.sum_range_one, hcost]
    norm_num
  refine ⟨hadm, hfB_low, hfA_low, by norm_num, by rw [totalInterventions_apply]; norm_num,
    fun _ _ ↦ by rw [htot]; exact ⟨le_rfl, by norm_num⟩, hpnl, ?_⟩
  rw [hΔT]
  norm_num

end CoupledTerminalManipulation

end Papers.arxiv_2511_02518
