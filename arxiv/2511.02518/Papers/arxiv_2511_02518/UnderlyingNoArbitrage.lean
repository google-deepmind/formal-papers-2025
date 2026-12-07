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
public import Papers.arxiv_2511_02518.UnderlyingDynamics

/-!
# Underlying Market: Absence of Arbitrage and Price Manipulation

Formalization of the no-arbitrage and no-price-manipulation results on the underlying market from
Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced
market impact* (`main.tex`, `arXiv:2511.02518v2`, §3.1).

## Main declarations

- `execRevenueBid_sub_execCostAsk_eq` and `no_instantaneous_round_trip` (Lemma 3.1).
- `totalTradedVolume`, `totalInterventions`, `cumUnderlyingCashFlow`, `pureExecPnL`,
  `pureExecPnL_eq_mark_to_mid`, `no_round_trip_arbitrage_underlying`,
  `no_round_trip_arbitrage_underlying_strict`, `no_round_trip_arbitrage_underlying_of_roundTrip`
  (Proposition 3.1).
- `ttpmPnLWithPreTrade`, `ttpmPnLWithoutPreTrade`, `ttpmPnL_sub_eq`, `no_ttpm_underlying`,
  `no_ttpm_underlying_interJump` (Proposition 3.2).
- `no_arbitrage_no_manipulation_underlying` (Corollary 3.1).
- `exists_ttpm_eq_zero_when_z_c_zero`, `exists_ttpm_ne_main_tex_formula_of_pos_eta` (Proposition 3.2
  errata counterexamples).

## Source correspondence

- `\label{LEM:market_making_no_instant_rt}` (`main.tex` Lemma 3.1):
  `execRevenueBid_sub_execCostAsk_eq`, `no_instantaneous_round_trip`.
- `\label{PROP:market_making_no_dynamic_arbitrage_underlying}`,
  `\label{EQN:market_making_pnl_mark_to_mid}` (`main.tex` Proposition 3.1):
  `totalTradedVolume`, `totalInterventions`, `cumUnderlyingCashFlow`, `pureExecPnL`,
  `pureExecPnL_eq_mark_to_mid`, `no_round_trip_arbitrage_underlying`,
  `no_round_trip_arbitrage_underlying_strict`, `no_round_trip_arbitrage_underlying_of_roundTrip`.
- `\label{PROP:market_making_no_TTPM}` (`main.tex` Proposition 3.2):
  `ttpmPnLWithPreTrade`, `ttpmPnLWithoutPreTrade`, `ttpmPnL_sub_eq`, `no_ttpm_underlying`,
  `no_ttpm_underlying_interJump`, `exists_ttpm_eq_zero_when_z_c_zero`,
  `exists_ttpm_ne_main_tex_formula_of_pos_eta`.
- `\label{COR:no_arbitrage_no_manipulation}` (`main.tex` Corollary 3.1):
  `no_arbitrage_no_manipulation_underlying`.

## Formalization notes

1. **Proposition 3.2 (`\label{PROP:market_making_no_TTPM}`, `main.tex` lines 620–653)**:
   (a) The proof displays at lines 638 and 642 include extra `-(η/2) * z * Φ_A⁻¹(z)` and
   `-(η/2) * q * Φ_B⁻¹(q)` terms that are absent from Equation (3.1) (`main.tex` line 605,
   `pureExecPnL_eq_mark_to_mid`) because mid-price shifts are neutralized in pure execution P&L
   (`exists_ttpm_ne_main_tex_formula_of_pos_eta`). Using the true `pureExecPnL` removes those
   extra terms while preserving the stated difference bound `≤ -(δ/2) * z - c`.
   (b) Lines 630 and 650 state a strict inequality `< 0` for all `z ≥ 0` and `c ≥ 0`; when
   `z = 0` and `c = 0`, `Π_T^(z) - Π_T^(0) = -(δ/2) * z - c = 0`
   (`exists_ttpm_eq_zero_when_z_c_zero`). Strictness holds whenever `0 < z ∨ 0 < c`
   (`no_ttpm_underlying_interJump`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2511_02518

section UnderlyingNoArbitrage

/-- Exact integral representation of the instantaneous round-trip cash-flow difference
`P_B(p - s / 2, q) - P_A(p + s / 2, q)` (`main.tex` lines 558–562). -/
theorem execRevenueBid_sub_execCostAsk_eq {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {p s q : ℝ} (hq₀ : 0 ≤ q)
    (hqB : q ≤ cumLiquidityBid fB (bestBid p s)) (hqA : q ≤ totalLiquidityAsk fA) :
    execRevenueBid fB (bestBid p s) q - execCostAsk fA (bestAsk p s) q =
      -s * q - (∫ y in Ioc 0 q, invLiquidityBid fB y) -
        (∫ y in Ioc 0 q, invLiquidityAsk fA y) := by
  rw [execRevenueBid_eq_sub_integral_inv h.integrable ⟨hq₀, hqB⟩,
    execCostAsk_eq_add_integral_inv h ⟨hq₀, hqA⟩, bestBid_apply, bestAsk_apply]; ring

/-- Lemma 3.1 (`\label{LEM:market_making_no_instant_rt}`, no instantaneous round-trip arbitrage):
`P_B(p - s / 2, q) - P_A(p + s / 2, q) - 2c ≤ -δ q - 2c < 0`. -/
theorem no_instantaneous_round_trip {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) {p s δ c q : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ s) (hc : 0 ≤ c) (hq : 0 < q)
    (hqB : q ≤ cumLiquidityBid fB (bestBid p s)) (hqA : q ≤ totalLiquidityAsk fA) :
    execRevenueBid fB (bestBid p s) q - execCostAsk fA (bestAsk p s) q - 2 * c ≤
      -δ * q - 2 * c ∧ -δ * q - 2 * c < 0 := by
  rw [execRevenueBid_sub_execCostAsk_eq h hq.le hqB hqA]
  have hintB : 0 ≤ ∫ y in Ioc 0 q, invLiquidityBid fB y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityBid_nonneg fB y
  have hintA : 0 ≤ ∫ y in Ioc 0 q, invLiquidityAsk fA y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityAsk_nonneg fA y
  have hsq : δ * q ≤ s * q := mul_le_mul_of_nonneg_right hs hq.le
  have hpos : 0 < δ * q := mul_pos hδ hq
  exact ⟨by linarith, by linarith⟩

/-- Total traded volume `V_T = ∑_{i < nSell} ξ_i^- + ∑_{j < nBuy} ξ_j^+` (`main.tex` line 573). -/
def totalTradedVolume (nSell nBuy : ℕ) (ξMinus ξPlus : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range nSell, ξMinus i) + (∑ j ∈ Finset.range nBuy, ξPlus j)

/-- Function-level unfolding of `totalTradedVolume`. -/
theorem totalTradedVolume_def (nSell nBuy : ℕ) : totalTradedVolume nSell nBuy = fun ξMinus ξPlus ↦
    (∑ i ∈ Finset.range nSell, ξMinus i) + (∑ j ∈ Finset.range nBuy, ξPlus j) := by rfl

/-- Pointwise evaluation of `totalTradedVolume`. -/
@[simp, grind =]
theorem totalTradedVolume_apply (nSell nBuy : ℕ) (ξMinus ξPlus : ℕ → ℝ) :
    totalTradedVolume nSell nBuy ξMinus ξPlus =
      (∑ i ∈ Finset.range nSell, ξMinus i) + (∑ j ∈ Finset.range nBuy, ξPlus j) := by rfl

/-- Non-negativity of `totalTradedVolume` for non-negative trade sizes. -/
theorem totalTradedVolume_nonneg {nSell nBuy : ℕ} {ξMinus ξPlus : ℕ → ℝ}
    (hMinus : ∀ i < nSell, 0 ≤ ξMinus i) (hPlus : ∀ j < nBuy, 0 ≤ ξPlus j) :
    0 ≤ totalTradedVolume nSell nBuy ξMinus ξPlus := by
  rw [totalTradedVolume_apply]
  exact add_nonneg (Finset.sum_nonneg fun i hi ↦ hMinus i (Finset.mem_range.mp hi))
    (Finset.sum_nonneg fun j hj ↦ hPlus j (Finset.mem_range.mp hj))

/-- Total number of underlying market-maker interventions `H̄_T = nSell + nBuy`. -/
def totalInterventions (nSell nBuy : ℕ) : ℝ := (nSell : ℝ) + (nBuy : ℝ)

/-- Function-level unfolding of `totalInterventions`. -/
theorem totalInterventions_def :
    totalInterventions = fun nSell nBuy : ℕ ↦ (nSell : ℝ) + (nBuy : ℝ) := by rfl

/-- Pointwise evaluation of `totalInterventions`. -/
@[simp, grind =]
theorem totalInterventions_apply (nSell nBuy : ℕ) :
    totalInterventions nSell nBuy = (nSell : ℝ) + (nBuy : ℝ) := by rfl

/-- `totalInterventions nSell nBuy` is always non-negative. -/
theorem totalInterventions_nonneg (nSell nBuy : ℕ) : 0 ≤ totalInterventions nSell nBuy := by
  rw [totalInterventions_apply]; positivity

/-- Cumulative underlying cash flows `C_T` generated by `nSell` sales and `nBuy` purchases with
fixed transaction cost `c` per trade (`main.tex` line 585). -/
def cumUnderlyingCashFlow (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range nSell,
    (execRevenueBid fB (bestBid (pSell i) (sSell i)) (ξMinus i) - c)) +
  (∑ j ∈ Finset.range nBuy,
    (-execCostAsk fA (bestAsk (pBuy j) (sBuy j)) (ξPlus j) - c))

/-- Function-level unfolding of `cumUnderlyingCashFlow`. -/
theorem cumUnderlyingCashFlow_def (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ) :
    cumUnderlyingCashFlow fB fA c nSell nBuy = fun pSell sSell ξMinus pBuy sBuy ξPlus ↦
      (∑ i ∈ Finset.range nSell,
        (execRevenueBid fB (bestBid (pSell i) (sSell i)) (ξMinus i) - c)) +
      (∑ j ∈ Finset.range nBuy,
        (-execCostAsk fA (bestAsk (pBuy j) (sBuy j)) (ξPlus j) - c)) := by rfl

/-- Pointwise evaluation of `cumUnderlyingCashFlow`. -/
@[simp, grind =]
theorem cumUnderlyingCashFlow_apply (fB fA : ℝ → ℝ) (c : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) :
    cumUnderlyingCashFlow fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus =
      (∑ i ∈ Finset.range nSell,
        (execRevenueBid fB (bestBid (pSell i) (sSell i)) (ξMinus i) - c)) +
      (∑ j ∈ Finset.range nBuy,
        (-execCostAsk fA (bestAsk (pBuy j) (sBuy j)) (ξPlus j) - c)) := by rfl

/-- Pure execution profit and loss `Π_T = C_T + ∫_{(0, T]} P_{u-} dQ_u + Q_0 P_0`
(`main.tex` lines 593–598). -/
def pureExecPnL (fB fA : ℝ → ℝ) (c q0 p0 : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) : ℝ :=
  cumUnderlyingCashFlow fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus -
    (∑ i ∈ Finset.range nSell, pSell i * ξMinus i) +
    (∑ j ∈ Finset.range nBuy, pBuy j * ξPlus j) + q0 * p0

/-- Function-level unfolding of `pureExecPnL`. -/
theorem pureExecPnL_def (fB fA : ℝ → ℝ) (c q0 p0 : ℝ) (nSell nBuy : ℕ) :
    pureExecPnL fB fA c q0 p0 nSell nBuy = fun pSell sSell ξMinus pBuy sBuy ξPlus ↦
      cumUnderlyingCashFlow fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus -
        (∑ i ∈ Finset.range nSell, pSell i * ξMinus i) +
        (∑ j ∈ Finset.range nBuy, pBuy j * ξPlus j) + q0 * p0 := by rfl

/-- Pointwise evaluation of `pureExecPnL`. -/
@[simp, grind =]
theorem pureExecPnL_apply (fB fA : ℝ → ℝ) (c q0 p0 : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ) :
    pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus =
      cumUnderlyingCashFlow fB fA c nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus -
        (∑ i ∈ Finset.range nSell, pSell i * ξMinus i) +
        (∑ j ∈ Finset.range nBuy, pBuy j * ξPlus j) + q0 * p0 := by rfl

/-- Equation (3.1) (`\label{EQN:market_making_pnl_mark_to_mid}`, mark-to-mid decomposition of pure
execution P&L). -/
theorem pureExecPnL_eq_mark_to_mid {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (c q0 p0 : ℝ) (nSell nBuy : ℕ)
    (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ i < nSell,
      ξMinus i ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell i) (sSell i))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA)) :
    pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus =
      -(1 / 2) * (∑ i ∈ Finset.range nSell, sSell i * ξMinus i) -
        (1 / 2) * (∑ j ∈ Finset.range nBuy, sBuy j * ξPlus j) -
        (∑ i ∈ Finset.range nSell, ∫ y in Ioc 0 (ξMinus i), invLiquidityBid fB y) -
        (∑ j ∈ Finset.range nBuy, ∫ y in Ioc 0 (ξPlus j), invLiquidityAsk fA y) -
        c * totalInterventions nSell nBuy + q0 * p0 := by
  rw [pureExecPnL_apply, cumUnderlyingCashFlow_apply, totalInterventions_apply]
  have hS_eq : ∑ i ∈ Finset.range nSell,
      (execRevenueBid fB (bestBid (pSell i) (sSell i)) (ξMinus i) - c) =
      ∑ i ∈ Finset.range nSell, (pSell i * ξMinus i - (1 / 2) * (sSell i * ξMinus i) -
        (∫ y in Ioc 0 (ξMinus i), invLiquidityBid fB y) - c) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [execRevenueBid_eq_sub_integral_inv h.integrable (hSell i (Finset.mem_range.mp hi)),
      bestBid_apply]; ring
  have hB_eq : ∑ j ∈ Finset.range nBuy,
      (-execCostAsk fA (bestAsk (pBuy j) (sBuy j)) (ξPlus j) - c) =
      ∑ j ∈ Finset.range nBuy, (-(pBuy j * ξPlus j) - (1 / 2) * (sBuy j * ξPlus j) -
        (∫ y in Ioc 0 (ξPlus j), invLiquidityAsk fA y) - c) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [execCostAsk_eq_add_integral_inv h (hBuy j (Finset.mem_range.mp hj)),
      bestAsk_apply]; ring
  rw [hS_eq, hB_eq]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Proposition 3.1 (`\label{PROP:market_making_no_dynamic_arbitrage_underlying}`, no round-trip
arbitrage on the underlying): `Π_T - Π_0 ≤ -(δ / 2) * V_T - c * H̄_T ≤ 0`. -/
theorem no_round_trip_arbitrage_underlying {fB fA : ℝ → ℝ} {UB UA δ c : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (q0 p0 : ℝ)
    (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ i < nSell,
      ξMinus i ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell i) (sSell i))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ i < nSell, δ ≤ sSell i) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j) :
    pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus - q0 * p0 ≤
      -(δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus -
        c * totalInterventions nSell nBuy ∧
    -(δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus -
      c * totalInterventions nSell nBuy ≤ 0 := by
  rw [pureExecPnL_eq_mark_to_mid h c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
    hSell hBuy]
  have hsum_sSell : δ * (∑ i ∈ Finset.range nSell, ξMinus i) ≤
      ∑ i ∈ Finset.range nSell, sSell i * ξMinus i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (hsSell i (Finset.mem_range.mp hi))
        (hSell i (Finset.mem_range.mp hi)).1
  have hsum_sBuy : δ * (∑ j ∈ Finset.range nBuy, ξPlus j) ≤
      ∑ j ∈ Finset.range nBuy, sBuy j * ξPlus j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hsBuy j (Finset.mem_range.mp hj))
        (hBuy j (Finset.mem_range.mp hj)).1
  have hintSell : 0 ≤ ∑ i ∈ Finset.range nSell, ∫ y in Ioc 0 (ξMinus i), invLiquidityBid fB y :=
    Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityBid_nonneg fB y
  have hintBuy : 0 ≤ ∑ j ∈ Finset.range nBuy, ∫ y in Ioc 0 (ξPlus j), invLiquidityAsk fA y :=
    Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityAsk_nonneg fA y
  have hvol_nn : 0 ≤ totalTradedVolume nSell nBuy ξMinus ξPlus :=
    totalTradedVolume_nonneg (fun i hi ↦ (hSell i hi).1) (fun j hj ↦ (hBuy j hj).1)
  have hint_nn : 0 ≤ totalInterventions nSell nBuy := totalInterventions_nonneg nSell nBuy
  rw [totalTradedVolume_apply] at hvol_nn ⊢
  exact ⟨by linarith, by nlinarith⟩

/-- Strict inequality in Proposition 3.1 whenever `0 < δ` and either `0 < V_T` or
`0 < c ∧ 0 < nSell + nBuy`: `Π_T - Π_0 < 0`. -/
theorem no_round_trip_arbitrage_underlying_strict {fB fA : ℝ → ℝ} {UB UA δ c : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 < δ) (hc : 0 ≤ c) (q0 p0 : ℝ)
    (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ i < nSell,
      ξMinus i ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell i) (sSell i))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ i < nSell, δ ≤ sSell i) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (hpos : 0 < totalTradedVolume nSell nBuy ξMinus ξPlus ∨ (0 < c ∧ 0 < nSell + nBuy)) :
    pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus - q0 * p0 < 0 := by
  have hle := (no_round_trip_arbitrage_underlying h hδ.le hc q0 p0 nSell nBuy
    pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy hsSell hsBuy).1
  have hvol_nn : 0 ≤ totalTradedVolume nSell nBuy ξMinus ξPlus :=
    totalTradedVolume_nonneg (fun i hi ↦ (hSell i hi).1) (fun j hj ↦ (hBuy j hj).1)
  have hint_nn : 0 ≤ totalInterventions nSell nBuy := totalInterventions_nonneg nSell nBuy
  rcases hpos with hV | ⟨hc_pos, hH⟩
  · linarith [show 0 < (δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus by positivity,
      mul_nonneg hc hint_nn]
  · have hH_pos : 0 < totalInterventions nSell nBuy := by
      rw [totalInterventions_apply]; exact_mod_cast hH
    linarith [show 0 ≤ (δ / 2) * totalTradedVolume nSell nBuy ξMinus ξPlus by positivity,
      mul_pos hc_pos hH_pos]

/-- Explicit round-trip specialization (`Q_T = Q_0`) of Proposition 3.1: when total sales match
total purchases (`∑ ξMinus = ∑ ξPlus`), `V_T = 2 * ∑ ξPlus` and `Π_T - Π_0 ≤ -(δ / 2) * V_T -
c * H̄_T ≤ 0`. -/
theorem no_round_trip_arbitrage_underlying_of_roundTrip {fB fA : ℝ → ℝ} {UB UA δ c : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (q0 p0 : ℝ)
    (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ)
    (hSell : ∀ i < nSell,
      ξMinus i ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell i) (sSell i))))
    (hBuy : ∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA))
    (hsSell : ∀ i < nSell, δ ≤ sSell i) (hsBuy : ∀ j < nBuy, δ ≤ sBuy j)
    (hRT : ∑ i ∈ Finset.range nSell, ξMinus i = ∑ j ∈ Finset.range nBuy, ξPlus j) :
    totalTradedVolume nSell nBuy ξMinus ξPlus = 2 * ∑ j ∈ Finset.range nBuy, ξPlus j ∧
    pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus - q0 * p0 ≤
      -δ * (∑ j ∈ Finset.range nBuy, ξPlus j) - c * totalInterventions nSell nBuy ∧
    -δ * (∑ j ∈ Finset.range nBuy, ξPlus j) - c * totalInterventions nSell nBuy ≤ 0 := by
  have hbase := no_round_trip_arbitrage_underlying h hδ hc q0 p0 nSell nBuy
    pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy hsSell hsBuy
  have hvol : totalTradedVolume nSell nBuy ξMinus ξPlus =
      2 * ∑ j ∈ Finset.range nBuy, ξPlus j := by
    rw [totalTradedVolume_apply, hRT]; ring
  rw [hvol] at hbase
  refine ⟨hvol, ?_, ?_⟩ <;> linarith [hbase.1, hbase.2]

/-- Two-step transaction-triggered pure execution P&L `Π_T^(z)` generated by a pre-purchase of
size `z` at `(pNu, sNu)` followed by a target sale of size `q` at `(pTauZ, sTauZ)`, defined directly
via `pureExecPnL` (`main.tex` Prop. 3.2 & Eq. (3.1)). -/
def ttpmPnLWithPreTrade (fB fA : ℝ → ℝ) (c pNu sNu z pTauZ sTauZ q : ℝ) : ℝ :=
  pureExecPnL fB fA c 0 0 1 1
    (fun _ ↦ pTauZ) (fun _ ↦ sTauZ) (fun _ ↦ q)
    (fun _ ↦ pNu) (fun _ ↦ sNu) (fun _ ↦ z)

/-- Function-level unfolding of `ttpmPnLWithPreTrade`. -/
theorem ttpmPnLWithPreTrade_def (fB fA : ℝ → ℝ) : ttpmPnLWithPreTrade fB fA =
    fun c pNu sNu z pTauZ sTauZ q ↦
      pureExecPnL fB fA c 0 0 1 1
        (fun _ ↦ pTauZ) (fun _ ↦ sTauZ) (fun _ ↦ q)
        (fun _ ↦ pNu) (fun _ ↦ sNu) (fun _ ↦ z) := by rfl

/-- Pointwise evaluation of `ttpmPnLWithPreTrade`. -/
@[simp, grind =]
theorem ttpmPnLWithPreTrade_apply (fB fA : ℝ → ℝ) (c pNu sNu z pTauZ sTauZ q : ℝ) :
    ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q =
      pureExecPnL fB fA c 0 0 1 1
        (fun _ ↦ pTauZ) (fun _ ↦ sTauZ) (fun _ ↦ q)
        (fun _ ↦ pNu) (fun _ ↦ sNu) (fun _ ↦ z) := by rfl

/-- Target-trade pure execution P&L `Π_T^(0)` when the pre-purchase is omitted, defined directly
via `pureExecPnL` (`main.tex` Prop. 3.2 & Eq. (3.1)). -/
def ttpmPnLWithoutPreTrade (fB fA : ℝ → ℝ) (c pTau0 sTau0 q : ℝ) : ℝ :=
  pureExecPnL fB fA c 0 0 1 0
    (fun _ ↦ pTau0) (fun _ ↦ sTau0) (fun _ ↦ q)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)

/-- Function-level unfolding of `ttpmPnLWithoutPreTrade`. -/
theorem ttpmPnLWithoutPreTrade_def (fB fA : ℝ → ℝ) : ttpmPnLWithoutPreTrade fB fA =
    fun c pTau0 sTau0 q ↦
      pureExecPnL fB fA c 0 0 1 0
        (fun _ ↦ pTau0) (fun _ ↦ sTau0) (fun _ ↦ q)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `ttpmPnLWithoutPreTrade`. -/
@[simp, grind =]
theorem ttpmPnLWithoutPreTrade_apply (fB fA : ℝ → ℝ) (c pTau0 sTau0 q : ℝ) :
    ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q =
      pureExecPnL fB fA c 0 0 1 0
        (fun _ ↦ pTau0) (fun _ ↦ sTau0) (fun _ ↦ q)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by rfl

/-- Exact mark-to-mid formula for `ttpmPnLWithPreTrade` from Equation (3.1)
(`pureExecPnL_eq_mark_to_mid`), showing absence of extra `-(η/2)` terms. -/
theorem ttpmPnLWithPreTrade_eq_mark_to_mid {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (c pNu sNu z pTauZ sTauZ q : ℝ)
    (hz : z ∈ Icc 0 (totalLiquidityAsk fA))
    (hqZ : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTauZ sTauZ))) :
    ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q =
      -(1 / 2) * sNu * z - (∫ y in Ioc 0 z, invLiquidityAsk fA y) -
        (1 / 2) * sTauZ * q - (∫ y in Ioc 0 q, invLiquidityBid fB y) - 2 * c := by
  rw [ttpmPnLWithPreTrade_apply, pureExecPnL_eq_mark_to_mid h c 0 0 1 1
    (fun _ ↦ pTauZ) (fun _ ↦ sTauZ) (fun _ ↦ q)
    (fun _ ↦ pNu) (fun _ ↦ sNu) (fun _ ↦ z)
    (fun _ _ ↦ hqZ) (fun _ _ ↦ hz), totalInterventions_apply]
  simp only [Finset.sum_range_one, Nat.cast_one, zero_mul, add_zero]
  ring

/-- Exact mark-to-mid formula for `ttpmPnLWithoutPreTrade` from Equation (3.1)
(`pureExecPnL_eq_mark_to_mid`), showing absence of extra `-(η/2)` terms. -/
theorem ttpmPnLWithoutPreTrade_eq_mark_to_mid {fB fA : ℝ → ℝ} {UB UA : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (c pTau0 sTau0 q : ℝ)
    (hq0 : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTau0 sTau0))) :
    ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q =
      -(1 / 2) * sTau0 * q - (∫ y in Ioc 0 q, invLiquidityBid fB y) - c := by
  rw [ttpmPnLWithoutPreTrade_apply, pureExecPnL_eq_mark_to_mid h c 0 0 1 0
    (fun _ ↦ pTau0) (fun _ ↦ sTau0) (fun _ ↦ q)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ hq0) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)), totalInterventions_apply]
  simp only [Finset.sum_range_one, Finset.sum_range_zero, Nat.cast_one, Nat.cast_zero,
    add_zero, sub_zero, zero_mul]
  ring

/-- Exact incremental P&L difference `Π_T^(z) - Π_T^(0)` derived via `pureExecPnL_eq_mark_to_mid`
(`main.tex` line 646 without spurious `-(η/2)` terms). -/
theorem ttpmPnL_sub_eq {fB fA : ℝ → ℝ} {UB UA : ℝ} (h : IsAdmissibleOrderBook fB fA UB UA)
    (c pNu sNu z pTauZ sTauZ pTau0 sTau0 q : ℝ)
    (hz : z ∈ Icc 0 (totalLiquidityAsk fA))
    (hqZ : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTauZ sTauZ)))
    (hq0 : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTau0 sTau0))) :
    ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
        ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q =
      -(1 / 2) * sNu * z - (∫ y in Ioc 0 z, invLiquidityAsk fA y) -
        (1 / 2) * q * (sTauZ - sTau0) - c := by
  rw [ttpmPnLWithPreTrade_eq_mark_to_mid h c pNu sNu z pTauZ sTauZ q hz hqZ,
    ttpmPnLWithoutPreTrade_eq_mark_to_mid h c pTau0 sTau0 q hq0]
  ring

/-- Proposition 3.2 (`\label{PROP:market_making_no_TTPM}`, nonpositive incremental P&L bound):
`Π_T^(z) - Π_T^(0) ≤ -(δ / 2) * z - c`. -/
theorem no_ttpm_underlying {fB fA : ℝ → ℝ} {UB UA δ c pNu sNu z pTauZ sTauZ pTau0 sTau0 q : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA)
    (hsNu : δ ≤ sNu) (hsTau : sTau0 ≤ sTauZ)
    (hz : z ∈ Icc 0 (totalLiquidityAsk fA))
    (hqZ : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTauZ sTauZ)))
    (hq0 : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTau0 sTau0))) :
    ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
        ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q ≤
      -(δ / 2) * z - c := by
  rw [ttpmPnL_sub_eq h c pNu sNu z pTauZ sTauZ pTau0 sTau0 q hz hqZ hq0]
  have hintA : 0 ≤ ∫ y in Ioc 0 z, invLiquidityAsk fA y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityAsk_nonneg fA y
  have hspread : 0 ≤ (1 / 2) * q * (sTauZ - sTau0) :=
    mul_nonneg (mul_nonneg (by norm_num) hq0.1) (sub_nonneg.mpr hsTau)
  linarith [mul_le_mul_of_nonneg_right hsNu hz.1]

/-- Strict Proposition 3.2 (`\label{PROP:market_making_no_TTPM}`) whenever `0 < δ`, `0 ≤ c`, and
either `0 < z` or `0 < c`: `Π_T^(z) - Π_T^(0) ≤ -(δ / 2) * z - c < 0`. -/
theorem no_ttpm_underlying_strict {fB fA : ℝ → ℝ}
    {UB UA δ c pNu sNu z pTauZ sTauZ pTau0 sTau0 q : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hsNu : δ ≤ sNu) (hsTau : sTau0 ≤ sTauZ)
    (hz : z ∈ Icc 0 (totalLiquidityAsk fA))
    (hqZ : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTauZ sTauZ)))
    (hq0 : q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTau0 sTau0)))
    (hpos : 0 < z ∨ 0 < c) :
    ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
        ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q ≤ -(δ / 2) * z - c ∧
      -(δ / 2) * z - c < 0 := by
  refine ⟨no_ttpm_underlying h hsNu hsTau hz hqZ hq0, ?_⟩
  rcases hpos with hz_pos | hc_pos
  · linarith [show 0 < (δ / 2) * z by positivity]
  · have hzz : 0 ≤ (δ / 2) * z := mul_nonneg (by linarith) hz.1
    linarith

/-- Specialization of Proposition 3.2 to inter-jump evolution over `0 ≤ ν < τ ≤ T` using
`jumpMidPrice`, `jumpResilient`, `jumpSpread`, `interJumpMidPrice`, and `interJumpSpread`. -/
theorem no_ttpm_underlying_interJump {fB fA : ℝ → ℝ}
    {UB UA η r ρ δ c pNu dNu sNu ν τ T z q : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hν : 0 ≤ ν) (hντ : ν < τ) (hτT : τ ≤ T)
    (hsNu : δ ≤ sNu) (hz : z ∈ Icc 0 (totalLiquidityAsk fA))
    (hqZ : q ∈ Icc 0 (cumLiquidityBid fB
      (bestBid (interJumpMidPrice r (jumpMidPrice fB fA pNu 0 z)
        (jumpResilient fB fA η dNu 0 z) ν τ)
        (interJumpSpread ρ δ (jumpSpread fB fA sNu 0 z) ν τ))))
    (hq0 : q ∈ Icc 0 (cumLiquidityBid fB
      (bestBid (interJumpMidPrice r pNu dNu ν τ) (interJumpSpread ρ δ sNu ν τ))))
    (hpos : 0 < z ∨ 0 < c) :
    let pTauZ := interJumpMidPrice r (jumpMidPrice fB fA pNu 0 z)
      (jumpResilient fB fA η dNu 0 z) ν τ
    let sTauZ := interJumpSpread ρ δ (jumpSpread fB fA sNu 0 z) ν τ
    let pTau0 := interJumpMidPrice r pNu dNu ν τ
    let sTau0 := interJumpSpread ρ δ sNu ν τ
    ν ∈ Icc 0 T ∧ τ ∈ Icc 0 T ∧ ν < τ ∧
      ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
        ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q ≤ -(δ / 2) * z - c ∧
      -(δ / 2) * z - c < 0 := by
  dsimp only
  have hsTau := interJumpSpread_mono_initial (ρ := ρ) (δ := δ) (u := ν) (t := τ)
    (le_jumpSpread fB fA sNu 0 z)
  have hstrict := no_ttpm_underlying_strict (pNu := pNu) h hδ hc hsNu hsTau hz hqZ hq0 hpos
  exact ⟨⟨hν, hντ.le.trans hτT⟩, ⟨hν.trans hντ.le, hτT⟩, hντ, hstrict.1, hstrict.2⟩

/-- Corollary 3.1 (`\label{COR:no_arbitrage_no_manipulation}`, no arbitrage and no price
manipulation on the underlying): combines Lemma 3.1, Proposition 3.1, and Proposition 3.2. -/
theorem no_arbitrage_no_manipulation_underlying {fB fA : ℝ → ℝ} {UB UA δ c : ℝ}
    (h : IsAdmissibleOrderBook fB fA UB UA) (hδ : 0 < δ) (hc : 0 ≤ c) (q0 p0 : ℝ) :
    (∀ {p s q : ℝ}, δ ≤ s → 0 < q → q ≤ cumLiquidityBid fB (bestBid p s) →
      q ≤ totalLiquidityAsk fA →
      execRevenueBid fB (bestBid p s) q - execCostAsk fA (bestAsk p s) q - 2 * c < 0) ∧
    (∀ (nSell nBuy : ℕ) (pSell sSell ξMinus pBuy sBuy ξPlus : ℕ → ℝ),
      (∀ i < nSell,
        ξMinus i ∈ Icc 0 (cumLiquidityBid fB (bestBid (pSell i) (sSell i)))) →
      (∀ j < nBuy, ξPlus j ∈ Icc 0 (totalLiquidityAsk fA)) →
      (∀ i < nSell, δ ≤ sSell i) → (∀ j < nBuy, δ ≤ sBuy j) →
      pureExecPnL fB fA c q0 p0 nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus - q0 * p0 ≤ 0) ∧
    (∀ {pNu sNu z pTauZ sTauZ pTau0 sTau0 q : ℝ}, δ ≤ sNu → sTau0 ≤ sTauZ →
      z ∈ Icc 0 (totalLiquidityAsk fA) →
      q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTauZ sTauZ)) →
      q ∈ Icc 0 (cumLiquidityBid fB (bestBid pTau0 sTau0)) →
      ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
          ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q ≤ -(δ / 2) * z - c ∧
      ((0 < z ∨ 0 < c) →
        ttpmPnLWithPreTrade fB fA c pNu sNu z pTauZ sTauZ q -
          ttpmPnLWithoutPreTrade fB fA c pTau0 sTau0 q < 0)) := by
  refine ⟨fun hs hq hqB hqA ↦ ?_, fun nSell nBuy pSell sSell ξMinus pBuy sBuy ξPlus
      hSell hBuy hsSell hsBuy ↦ ?_, fun hsNu hsTau hz hqZ hq0 ↦ ?_⟩
  · have hrt := no_instantaneous_round_trip h hδ hs hc hq hqB hqA
    exact hrt.1.trans_lt hrt.2
  · have hnd := no_round_trip_arbitrage_underlying h hδ.le hc q0 p0 nSell nBuy
      pSell sSell ξMinus pBuy sBuy ξPlus hSell hBuy hsSell hsBuy
    exact hnd.1.trans hnd.2
  · exact ⟨no_ttpm_underlying h hsNu hsTau hz hqZ hq0, fun hpos ↦
      let hst := no_ttpm_underlying_strict h hδ hc hsNu hsTau hz hqZ hq0 hpos
      hst.1.trans_lt hst.2⟩

/-- Counterexample to the strict inequality `< 0` in Proposition 3.2 (`main.tex` lines 630, 650):
when `z = 0` and `c = 0`, all standing assumptions hold (`0 ≤ ν < τ ≤ T`, `δ > 0`) yet
`Π_T^(0) - Π_T^(0) = -(δ/2) * 0 - 0 = 0`. -/
theorem exists_ttpm_eq_zero_when_z_c_zero :
    let fB := linearDensityBid 1 1
    let fA := linearDensityAsk 1 1
    let δ : ℝ := 1 / 2
    let c : ℝ := 0
    let pNu : ℝ := 2
    let sNu : ℝ := 1 / 2
    let z : ℝ := 0
    let q : ℝ := 1 / 4
    IsAdmissibleOrderBook fB fA 1 1 ∧
      0 < δ ∧ 0 ≤ c ∧ δ ≤ sNu ∧
      z ∈ Icc 0 (totalLiquidityAsk fA) ∧
      q ∈ Icc 0 (cumLiquidityBid fB (bestBid pNu sNu)) ∧
      ttpmPnLWithPreTrade fB fA c pNu sNu z pNu sNu q -
        ttpmPnLWithoutPreTrade fB fA c pNu sNu q = 0 ∧
      -(δ / 2) * z - c = 0 := by
  dsimp only
  have hadm := isAdmissibleOrderBook_linearDensity (cB := 1) (cA := 1) (UB := 1) (UA := 1)
    one_pos one_pos one_pos one_pos
  have htot : totalLiquidityAsk (linearDensityAsk 1 1) = 1 := by
    rw [totalLiquidityAsk_linearDensityAsk one_pos.le]; norm_num
  have hcum : cumLiquidityBid (linearDensityBid 1 1) (bestBid 2 (1 / 2)) = 1 := by
    rw [cumLiquidityBid_linearDensityBid (bestBid 2 (1 / 2)) one_pos.le
      (by rw [bestBid_apply]; norm_num), bestBid_apply]
    norm_num
  have hsub := ttpmPnL_sub_eq hadm 0 2 (1 / 2) 0 2 (1 / 2) 2 (1 / 2) (1 / 4)
    (by rw [htot]; norm_num) (by rw [hcum]; norm_num) (by rw [hcum]; norm_num)
  simp only [Ioc_self, setIntegral_empty, sub_self, mul_zero] at hsub
  refine ⟨hadm, by norm_num, le_rfl, le_rfl, by rw [htot]; norm_num, by rw [hcum]; norm_num,
    hsub, by norm_num⟩

/-- Counterexample showing that for `η > 0` and `z > 0`, the true pure execution P&L from
Equation (3.1) (`ttpmPnLWithPreTrade`) strictly differs from the `main.tex:638` display containing
the extra `-(η/2) * z * Φ_A⁻¹(z)` term. -/
theorem exists_ttpm_ne_main_tex_formula_of_pos_eta :
    let fB := linearDensityBid 1 1
    let fA := linearDensityAsk 1 1
    let η : ℝ := 1
    let c : ℝ := 0
    let pNu : ℝ := 2
    let sNu : ℝ := 1 / 2
    let z : ℝ := 1 / 2
    let q : ℝ := 0
    let mainTexDisplay638 := -(1 / 2) * sNu * z - (∫ y in Ioc 0 z, invLiquidityAsk fA y) -
      (η / 2) * z * invLiquidityAsk fA z -
      (1 / 2) * sNu * q - (∫ y in Ioc 0 q, invLiquidityBid fB y) -
      (η / 2) * q * invLiquidityBid fB q - 2 * c
    IsAdmissibleOrderBook fB fA 1 1 ∧
      z ∈ Icc 0 (totalLiquidityAsk fA) ∧
      q ∈ Icc 0 (cumLiquidityBid fB (bestBid pNu sNu)) ∧
      ttpmPnLWithPreTrade fB fA c pNu sNu z pNu sNu q ≠ mainTexDisplay638 := by
  dsimp only
  have hadm := isAdmissibleOrderBook_linearDensity (cB := 1) (cA := 1) (UB := 1) (UA := 1)
    one_pos one_pos one_pos one_pos
  have htot : totalLiquidityAsk (linearDensityAsk 1 1) = 1 := by
    rw [totalLiquidityAsk_linearDensityAsk one_pos.le]; norm_num
  have hcum : cumLiquidityBid (linearDensityBid 1 1) (bestBid 2 (1 / 2)) = 1 := by
    rw [cumLiquidityBid_linearDensityBid (bestBid 2 (1 / 2)) one_pos.le
      (by rw [bestBid_apply]; norm_num), bestBid_apply]
    norm_num
  have hz_mem : (1 / 2 : ℝ) ∈ Icc 0 (totalLiquidityAsk (linearDensityAsk 1 1)) := by
    rw [htot]; norm_num
  have hq_mem : (0 : ℝ) ∈ Icc 0 (cumLiquidityBid (linearDensityBid 1 1) (bestBid 2 (1 / 2))) := by
    rw [hcum]; norm_num
  have htrue := ttpmPnLWithPreTrade_eq_mark_to_mid hadm 0 2 (1 / 2) (1 / 2) 2 (1 / 2) 0
    hz_mem hq_mem
  have hinv_half : invLiquidityAsk (linearDensityAsk 1 1) (1 / 2) = 1 / 2 := by
    rw [invLiquidityAsk_linearDensityAsk _ one_pos one_pos.le (by norm_num) (by norm_num)]
    norm_num
  have hint_pos : 0 ≤ ∫ y in Ioc (0 : ℝ) (1 / 2), invLiquidityAsk (linearDensityAsk 1 1) y :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦ invLiquidityAsk_nonneg _ y
  refine ⟨hadm, hz_mem, hq_mem, ?_⟩
  rw [htrue, hinv_half]
  simp only [Ioc_self, setIntegral_empty, mul_zero, sub_zero, zero_mul]
  intro heq
  linarith

end UnderlyingNoArbitrage

end Papers.arxiv_2511_02518
