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

public import Papers.arxiv_2511_02518.MarketMakerProblem

/-!
# Discrete-Time Simulator and Objective Decomposition (§4.1)

Formalization of the discrete-time time grid `δ_t = T / N`, coupled discrete option inventory
recursion `I_{k+1}^π = I_k^π + ΔN_k^a - ΔN_k^b`, clipped hedging inventory adjustment
`ΔQ_k^π`, discrete underlying inventory and cash recursions `(Q_k^π, X_k^π)`, discrete-time
state/control filtration `ℱ_k^π`, and the discrete-time compensated-intensity decomposition for
`J_π` and `v̂` from Paulin Aubert, Etienne Chevalier, and Vathana Ly Vath, *Option market making
with hedging-induced market impact* (`main.tex`,
`arXiv:2511.02518v2`, §4.1, lines 783–864).

## Main declarations

- `discreteTimeStep`, `discreteTimeGrid`, `discreteTimeGrid_zero`, `discreteTimeGrid_self`,
  `discreteTimeGrid_mono`, `discreteTimeGrid_mem_Icc`.
- `clippedInventoryDelta`, `clippedInventoryDelta_mem_Icc`.
- `discreteCashIncrement`, `discreteCashStep`, `discreteCashAtMaturity`,
  `discreteCashAtMaturity_succ`, `discretePathPayoff`, `discreteObjective_eq_add`,
  `discreteObjective`, `discreteValueFun_eq_add`.
- **Coupled §4.1 discrete simulator & compensator reduction (`main.tex` lines 794–864)**:
  `discreteOptionInventory`, `discreteRawDeltaQ`, `discreteClippedDeltaQ`,
  `discreteUnderlyingInventory`, `discreteCashRec`, `discreteCoupledPathPayoff`,
  `discreteCoupledReducedPayoff`, `discreteGeneratedFiltration`,
  `measurable_discreteGeneratedFiltration`, `discreteCoupledObjective_eq_add_reduced`,
  `discreteCoupledValueFun_eq_add`, `discreteCoupledObjective_eq_add_reduced_generated`.

## Source correspondence

- `\label{EQN:market_making_option_arrivals_increments}`, `\label{EQN:discretized_cash}`,
  `\label{EQN:discretized_objective_function}` (`main.tex` §4.1, lines 783–864):
  all declarations in this module.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2511_02518

section DiscreteSimulator

/-- Discrete-time step size `δ_t = T / N` (`main.tex` §4.1, line 786). -/
def discreteTimeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

/-- Function-level unfolding of `discreteTimeStep`. -/
theorem discreteTimeStep_def (T : ℝ) : discreteTimeStep T = fun N : ℕ ↦ T / (N : ℝ) := by rfl

/-- Pointwise evaluation of `discreteTimeStep`. -/
@[simp, grind =]
theorem discreteTimeStep_apply (T : ℝ) (N : ℕ) : discreteTimeStep T N = T / (N : ℝ) := by rfl

/-- Positivity of the discrete time step `δ_t = T / N` for `T > 0` and `N > 0`. -/
theorem discreteTimeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    0 < discreteTimeStep T N := div_pos hT (Nat.cast_pos.mpr hN)

/-- Discrete time grid point `t_i = i * δ_t` (`main.tex` §4.1, line 788). -/
def discreteTimeGrid (T : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * discreteTimeStep T N

/-- Function-level unfolding of `discreteTimeGrid`. -/
theorem discreteTimeGrid_def (T : ℝ) (N : ℕ) :
    discreteTimeGrid T N = fun i : ℕ ↦ (i : ℝ) * discreteTimeStep T N := by rfl

/-- Pointwise evaluation of `discreteTimeGrid`. -/
@[simp, grind =]
theorem discreteTimeGrid_apply (T : ℝ) (N i : ℕ) :
    discreteTimeGrid T N i = (i : ℝ) * discreteTimeStep T N := by rfl

/-- Initial discrete grid point `t_0 = 0`. -/
theorem discreteTimeGrid_zero (T : ℝ) (N : ℕ) : discreteTimeGrid T N 0 = 0 := by
  simp [discreteTimeGrid_apply]

/-- Terminal discrete grid point `t_N = T` for `N ≠ 0`. -/
theorem discreteTimeGrid_self (T : ℝ) {N : ℕ} (hN : N ≠ 0) : discreteTimeGrid T N N = T := by
  rw [discreteTimeGrid_apply, discreteTimeStep_apply]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)

/-- Monotonicity of the discrete time grid `i ↦ discreteTimeGrid T N i` when `0 ≤ T`. -/
theorem discreteTimeGrid_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    Monotone (discreteTimeGrid T N) := by
  intro i j hij
  rw [discreteTimeGrid_apply, discreteTimeGrid_apply, discreteTimeStep_apply]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hT (Nat.cast_nonneg N))

/-- Grid points `t_i` for `i ≤ N` lie in `[0, T]` when `0 ≤ T`. -/
theorem discreteTimeGrid_mem_Icc {T : ℝ} {N i : ℕ} (hT : 0 ≤ T) (hi : i ≤ N) :
    discreteTimeGrid T N i ∈ Icc 0 T := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [hT]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine ⟨mul_nonneg (Nat.cast_nonneg i) (div_nonneg hT hN_pos.le), ?_⟩
    rw [discreteTimeGrid_apply, discreteTimeStep_apply, mul_div_assoc', div_le_iff₀ hN_pos]
    have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
    nlinarith

/-- Clipped underlying inventory adjustment `ΔQ_{t_i}^\pi` (`main.tex` §4.1, lines 808–815). -/
def clippedInventoryDelta (fB fA : ℝ → ℝ) (p s Δq : ℝ) : ℝ :=
  if Δq < 0 then max (-cumLiquidityBid fB (bestBid p s)) Δq
  else if 0 < Δq then min (totalLiquidityAsk fA) Δq else 0

/-- Function-level unfolding of `clippedInventoryDelta`. -/
theorem clippedInventoryDelta_def (fB fA : ℝ → ℝ) :
    clippedInventoryDelta fB fA = fun p s Δq ↦
      if Δq < 0 then max (-cumLiquidityBid fB (bestBid p s)) Δq
      else if 0 < Δq then min (totalLiquidityAsk fA) Δq else 0 := by rfl

/-- Pointwise evaluation of `clippedInventoryDelta`. -/
@[simp, grind =]
theorem clippedInventoryDelta_apply (fB fA : ℝ → ℝ) (p s Δq : ℝ) :
    clippedInventoryDelta fB fA p s Δq =
      if Δq < 0 then max (-cumLiquidityBid fB (bestBid p s)) Δq
      else if 0 < Δq then min (totalLiquidityAsk fA) Δq else 0 := by rfl

/-- The clipped inventory adjustment lies in `[-Φ_B(B), Φ_A(+∞)]` (`main.tex` line 808). -/
theorem clippedInventoryDelta_mem_Icc {fB fA : ℝ → ℝ} (h : IsIntegrableOrderBook fB fA)
    (p s Δq : ℝ) :
    clippedInventoryDelta fB fA p s Δq ∈
      Icc (-cumLiquidityBid fB (bestBid p s)) (totalLiquidityAsk fA) := by
  have hB : 0 ≤ cumLiquidityBid fB (bestBid p s) := cumLiquidityBid_nonneg h (bestBid p s)
  have hA : 0 ≤ totalLiquidityAsk fA := totalLiquidityAsk_nonneg h
  rw [clippedInventoryDelta_apply]
  split_ifs with hneg hpos
  · exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  · exact ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
  · exact ⟨by linarith, hA⟩

/-- Single-step discrete cash increment (`\label{EQN:discretized_cash}`, `main.tex` Eq. 17). -/
def discreteCashIncrement (fB fA : ℝ → ℝ) (c α β ΔNa ΔNb p s Δq : ℝ) : ℝ :=
  α * ΔNa - β * ΔNb + execRevenueBid fB (bestBid p s) (max (-Δq) 0) -
    execCostAsk fA (bestAsk p s) (max Δq 0) - if Δq ≠ 0 then c else 0

/-- Function-level unfolding of `discreteCashIncrement`. -/
theorem discreteCashIncrement_def (fB fA : ℝ → ℝ) (c : ℝ) :
    discreteCashIncrement fB fA c = fun α β ΔNa ΔNb p s Δq ↦
      α * ΔNa - β * ΔNb + execRevenueBid fB (bestBid p s) (max (-Δq) 0) -
        execCostAsk fA (bestAsk p s) (max Δq 0) - if Δq ≠ 0 then c else 0 := by rfl

/-- Pointwise evaluation of `discreteCashIncrement`. -/
@[simp, grind =]
theorem discreteCashIncrement_apply (fB fA : ℝ → ℝ) (c α β ΔNa ΔNb p s Δq : ℝ) :
    discreteCashIncrement fB fA c α β ΔNa ΔNb p s Δq =
      α * ΔNa - β * ΔNb + execRevenueBid fB (bestBid p s) (max (-Δq) 0) -
        execCostAsk fA (bestAsk p s) (max Δq 0) - if Δq ≠ 0 then c else 0 := by rfl

/-- Single-step discrete cash update `X_{t_{i+1}}^\pi` (`\label{EQN:discretized_cash}`). -/
def discreteCashStep (fB fA : ℝ → ℝ) (x c α β ΔNa ΔNb p s Δq : ℝ) : ℝ :=
  x + discreteCashIncrement fB fA c α β ΔNa ΔNb p s Δq

/-- Pointwise evaluation of `discreteCashStep`. -/
@[simp, grind =]
theorem discreteCashStep_apply (fB fA : ℝ → ℝ) (x c α β ΔNa ΔNb p s Δq : ℝ) :
    discreteCashStep fB fA x c α β ΔNa ΔNb p s Δq =
      x + discreteCashIncrement fB fA c α β ΔNa ΔNb p s Δq := by rfl

/-- Discrete-time cash at maturity `X_T^\pi` after `N` steps (`\label{EQN:discretized_cash}`). -/
def discreteCashAtMaturity (fB fA : ℝ → ℝ) (x c : ℝ) (N : ℕ) (α β ΔNa ΔNb p s Δq : ℕ → ℝ) : ℝ :=
  x + ∑ k ∈ Finset.range N,
    discreteCashIncrement fB fA c (α k) (β k) (ΔNa k) (ΔNb k) (p k) (s k) (Δq k)

/-- Function-level unfolding of `discreteCashAtMaturity`. -/
theorem discreteCashAtMaturity_def (fB fA : ℝ → ℝ) (x c : ℝ) (N : ℕ) :
    discreteCashAtMaturity fB fA x c N = fun α β ΔNa ΔNb p s Δq ↦
      x + ∑ k ∈ Finset.range N,
        discreteCashIncrement fB fA c (α k) (β k) (ΔNa k) (ΔNb k) (p k) (s k) (Δq k) := by rfl

/-- Pointwise evaluation of `discreteCashAtMaturity`. -/
@[simp, grind =]
theorem discreteCashAtMaturity_apply (fB fA : ℝ → ℝ) (x c : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq : ℕ → ℝ) :
    discreteCashAtMaturity fB fA x c N α β ΔNa ΔNb p s Δq =
      x + ∑ k ∈ Finset.range N,
        discreteCashIncrement fB fA c (α k) (β k) (ΔNa k) (ΔNb k) (p k) (s k) (Δq k) := by rfl

/-- Stepwise recurrence for `discreteCashAtMaturity`. -/
theorem discreteCashAtMaturity_succ (fB fA : ℝ → ℝ) (x c : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq : ℕ → ℝ) :
    discreteCashAtMaturity fB fA x c (N + 1) α β ΔNa ΔNb p s Δq =
      discreteCashStep fB fA (discreteCashAtMaturity fB fA x c N α β ΔNa ΔNb p s Δq) c
        (α N) (β N) (ΔNa N) (ΔNb N) (p N) (s N) (Δq N) := by
  simp only [discreteCashAtMaturity_apply, discreteCashStep_apply, Finset.sum_range_succ]; ring

/-- Pathwise discrete performance criterion (`\label{EQN:discretized_objective_function}`). -/
def discretePathPayoff (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq pen : ℕ → ℝ) (qT : ℝ) (iT : ℤ) (pT sT : ℝ) : ℝ :=
  discreteCashAtMaturity fB fA x c N α β ΔNa ΔNb p s Δq -
    δt * (∑ k ∈ Finset.range N, pen k) + liquidationValue fB fA φ qT iT pT sT

/-- Function-level unfolding of `discretePathPayoff`. -/
theorem discretePathPayoff_def (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ) :
    discretePathPayoff fB fA φ x c δt N = fun α β ΔNa ΔNb p s Δq pen qT iT pT sT ↦
      discreteCashAtMaturity fB fA x c N α β ΔNa ΔNb p s Δq -
        δt * (∑ k ∈ Finset.range N, pen k) + liquidationValue fB fA φ qT iT pT sT := by rfl

/-- Pointwise evaluation of `discretePathPayoff`. -/
@[simp, grind =]
theorem discretePathPayoff_apply (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq pen : ℕ → ℝ) (qT : ℝ) (iT : ℤ) (pT sT : ℝ) :
    discretePathPayoff fB fA φ x c δt N α β ΔNa ΔNb p s Δq pen qT iT pT sT =
      discreteCashAtMaturity fB fA x c N α β ΔNa ΔNb p s Δq -
        δt * (∑ k ∈ Finset.range N, pen k) + liquidationValue fB fA φ qT iT pT sT := by rfl

/-- Discrete cash-additivity decomposition (`main.tex` lines 850–855). -/
theorem discreteObjective_eq_add (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq pen : ℕ → ℝ) (qT : ℝ) (iT : ℤ) (pT sT : ℝ) :
    discretePathPayoff fB fA φ x c δt N α β ΔNa ΔNb p s Δq pen qT iT pT sT =
      x + ((∑ k ∈ Finset.range N, (α k * ΔNa k - β k * ΔNb k)) +
        (∑ k ∈ Finset.range N,
          (execRevenueBid fB (bestBid (p k) (s k)) (max (-Δq k) 0) -
            execCostAsk fA (bestAsk (p k) (s k)) (max (Δq k) 0) - if Δq k ≠ 0 then c else 0)) -
        δt * (∑ k ∈ Finset.range N, pen k) + liquidationValue fB fA φ qT iT pT sT) := by
  simp only [discretePathPayoff_apply, discreteCashAtMaturity_apply, discreteCashIncrement_apply]
  have hsum :
      (∑ k ∈ Finset.range N,
        (α k * ΔNa k - β k * ΔNb k +
          execRevenueBid fB (bestBid (p k) (s k)) (max (-Δq k) 0) -
          execCostAsk fA (bestAsk (p k) (s k)) (max (Δq k) 0) - if Δq k ≠ 0 then c else 0)) =
      (∑ k ∈ Finset.range N, (α k * ΔNa k - β k * ΔNb k)) +
      (∑ k ∈ Finset.range N,
        (execRevenueBid fB (bestBid (p k) (s k)) (max (-Δq k) 0) -
          execCostAsk fA (bestAsk (p k) (s k)) (max (Δq k) 0) - if Δq k ≠ 0 then c else 0)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Expected discrete-time objective `J_π` (`\label{EQN:discretized_objective_function}`). -/
def discreteObjective {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (x c δt : ℝ) (N : ℕ) (α β ΔNa ΔNb p s Δq pen : ℕ → Ω → ℝ) (qT : Ω → ℝ) (iT : Ω → ℤ)
    (pT sT : Ω → ℝ) : ℝ :=
  ∫ ω, discretePathPayoff fB fA φ x c δt N (fun k ↦ α k ω) (fun k ↦ β k ω) (fun k ↦ ΔNa k ω)
    (fun k ↦ ΔNb k ω) (fun k ↦ p k ω) (fun k ↦ s k ω) (fun k ↦ Δq k ω) (fun k ↦ pen k ω)
    (qT ω) (iT ω) (pT ω) (sT ω) ∂μ

/-- Pointwise evaluation of `discreteObjective`. -/
@[simp, grind =]
theorem discreteObjective_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ) (α β ΔNa ΔNb p s Δq pen : ℕ → Ω → ℝ)
    (qT : Ω → ℝ) (iT : Ω → ℤ) (pT sT : Ω → ℝ) :
    discreteObjective μ fB fA φ x c δt N α β ΔNa ΔNb p s Δq pen qT iT pT sT =
      ∫ ω, discretePathPayoff fB fA φ x c δt N (fun k ↦ α k ω) (fun k ↦ β k ω) (fun k ↦ ΔNa k ω)
        (fun k ↦ ΔNb k ω) (fun k ↦ p k ω) (fun k ↦ s k ω) (fun k ↦ Δq k ω) (fun k ↦ pen k ω)
        (qT ω) (iT ω) (pT ω) (sT ω) ∂μ := by rfl

/-- Cash-additivity for the discrete value function (`main.tex` line 862). -/
theorem discreteValueFun_eq_add {Ω Policy : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (fB fA φ : ℝ → ℝ) (x c δt : ℝ) (N : ℕ)
    (α β ΔNa ΔNb p s Δq pen : Policy → ℕ → Ω → ℝ) (qT : Policy → Ω → ℝ) (iT : Policy → Ω → ℤ)
    (pT sT : Policy → Ω → ℝ) (Policies : Set Policy) (hPolicies_ne : Policies.Nonempty)
    (hPolicies_int : ∀ π ∈ Policies, Integrable (fun ω ↦ discretePathPayoff fB fA φ 0 c δt N
      (fun k ↦ α π k ω) (fun k ↦ β π k ω) (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω)
      (fun k ↦ p π k ω) (fun k ↦ s π k ω) (fun k ↦ Δq π k ω) (fun k ↦ pen π k ω)
      (qT π ω) (iT π ω) (pT π ω) (sT π ω)) μ)
    (hPolicies_bdd : BddAbove ((fun π ↦ discreteObjective μ fB fA φ 0 c δt N (α π) (β π) (ΔNa π)
      (ΔNb π) (p π) (s π) (Δq π) (pen π) (qT π) (iT π) (pT π) (sT π)) '' Policies)) :
    sSup ((fun π ↦ discreteObjective μ fB fA φ x c δt N (α π) (β π) (ΔNa π) (ΔNb π)
      (p π) (s π) (Δq π) (pen π) (qT π) (iT π) (pT π) (sT π)) '' Policies) =
    x + sSup ((fun π ↦ discreteObjective μ fB fA φ 0 c δt N (α π) (β π) (ΔNa π) (ΔNb π)
      (p π) (s π) (Δq π) (pen π) (qT π) (iT π) (pT π) (sT π)) '' Policies) := by
  let ψ : Policy → Ω → ℝ := fun π ω ↦ discretePathPayoff fB fA φ 0 c δt N (fun k ↦ α π k ω)
    (fun k ↦ β π k ω) (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ p π k ω)
    (fun k ↦ s π k ω) (fun k ↦ Δq π k ω) (fun k ↦ pen π k ω) (qT π ω) (iT π ω) (pT π ω) (sT π ω)
  let 𝒮 : Set (Ω → ℝ) := ψ '' Policies
  have h𝒮_ne : 𝒮.Nonempty := hPolicies_ne.image ψ
  have h𝒮_int : ∀ Y ∈ 𝒮, Integrable Y μ := by
    rintro Y ⟨π, hπ, rfl⟩; exact hPolicies_int π hπ
  have hpt (π : Policy) (ω : Ω) :
      discretePathPayoff fB fA φ x c δt N (fun k ↦ α π k ω) (fun k ↦ β π k ω)
        (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ p π k ω) (fun k ↦ s π k ω)
        (fun k ↦ Δq π k ω) (fun k ↦ pen π k ω) (qT π ω) (iT π ω) (pT π ω) (sT π ω) =
      x + ψ π ω := by
    simp only [ψ, discreteObjective_eq_add]; ring
  have himg : ((fun Y ↦ ∫ ω, Y ω ∂μ) '' 𝒮) = ((fun π ↦ discreteObjective μ fB fA φ 0 c δt N
      (α π) (β π) (ΔNa π) (ΔNb π) (p π) (s π) (Δq π) (pen π) (qT π) (iT π) (pT π) (sT π)) ''
      Policies) := by
    ext y; simp [𝒮, ψ, discreteObjective_apply]
  have himgx : (objectiveWithInitialCash μ x '' 𝒮) = ((fun π ↦ discreteObjective μ fB fA φ x
      c δt N (α π) (β π) (ΔNa π) (ΔNb π) (p π) (s π) (Δq π) (pen π) (qT π) (iT π) (pT π) (sT π))
      '' Policies) := by
    ext y; constructor
    · rintro ⟨Y, ⟨π, hπ, rfl⟩, rfl⟩
      refine ⟨π, hπ, ?_⟩
      simp only [objectiveWithInitialCash_apply, discreteObjective_apply, hpt]
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨ψ π, ⟨π, hπ, rfl⟩, ?_⟩
      simp only [objectiveWithInitialCash_apply, discreteObjective_apply, hpt]
  rw [← himgx, ← himg]
  exact reduction_by_cash_additivity_sSup μ x 𝒮 h𝒮_ne h𝒮_int (himg ▸ hPolicies_bdd)

/-! ### Coupled discrete recursion and discrete-time compensator decomposition (§4.1) -/

/-- Discretized option inventory recursion `I_{t_{k+1}}^π = I_{t_k}^π + ΔN_k^a - ΔN_k^b` with
`I_0^π = i` (`main.tex` line 800). -/
def discreteOptionInventory (i : ℤ) (ΔNa ΔNb : ℕ → ℤ) : ℕ → ℤ
  | 0 => i
  | k + 1 => discreteOptionInventory i ΔNa ΔNb k + ΔNa k - ΔNb k

/-- Initial value `I_0^π = i`. -/
@[simp, grind =]
theorem discreteOptionInventory_zero (i : ℤ) (ΔNa ΔNb : ℕ → ℤ) :
    discreteOptionInventory i ΔNa ΔNb 0 = i := by rfl

/-- Step recurrence `I_{k+1}^π = I_k^π + ΔN_k^a - ΔN_k^b`. -/
@[simp, grind =]
theorem discreteOptionInventory_succ (i : ℤ) (ΔNa ΔNb : ℕ → ℤ) (k : ℕ) :
    discreteOptionInventory i ΔNa ΔNb (k + 1) =
      discreteOptionInventory i ΔNa ΔNb k + ΔNa k - ΔNb k := by rfl

/-- Coupled discrete underlying inventory and clipped-delta recursion (`main.tex` lines 804–815):
`Q_{k+1} = Q_k + clippedInventoryDelta fB fA (p k) (s k) (Γ k * I_{k+1} - Q_k)`. -/
def discreteUnderlyingInventory (fB fA : ℝ → ℝ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (Γ p s : ℕ → ℝ) : ℕ → ℝ
  | 0 => q
  | k + 1 =>
    let qPrev := discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s k
    let rawΔq := Γ k * (discreteOptionInventory i ΔNa ΔNb (k + 1) : ℝ) - qPrev
    qPrev + clippedInventoryDelta fB fA (p k) (s k) rawΔq

/-- Unclipped target hedge adjustment `Γ_k * I_{k+1} - Q_k` (`main.tex` lines 804–806). -/
def discreteRawDeltaQ (fB fA : ℝ → ℝ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (Γ p s : ℕ → ℝ) (k : ℕ) : ℝ :=
  Γ k * (discreteOptionInventory i ΔNa ΔNb (k + 1) : ℝ) -
    discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s k

/-- Clipped discrete underlying inventory increment `ΔQ_k^π` (`main.tex` lines 808–815). -/
def discreteClippedDeltaQ (fB fA : ℝ → ℝ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (Γ p s : ℕ → ℝ) (k : ℕ) : ℝ :=
  clippedInventoryDelta fB fA (p k) (s k) (discreteRawDeltaQ fB fA q i ΔNa ΔNb Γ p s k)

/-- Initial underlying inventory `Q_0^π = q`. -/
@[simp, grind =]
theorem discreteUnderlyingInventory_zero (fB fA : ℝ → ℝ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (Γ p s : ℕ → ℝ) :
    discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s 0 = q := by rfl

/-- Step recurrence `Q_{k+1}^π = Q_k^π + ΔQ_k^π`. -/
@[simp, grind =]
theorem discreteUnderlyingInventory_succ (fB fA : ℝ → ℝ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (Γ p s : ℕ → ℝ) (k : ℕ) :
    discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s (k + 1) =
      discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s k +
        discreteClippedDeltaQ fB fA q i ΔNa ΔNb Γ p s k := by rfl

/-- Coupled discrete cash process recursion `X_{k+1}^π` (`main.tex` Eq. 17, lines 820–823). -/
def discreteCashRec (fB fA : ℝ → ℝ) (x c q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (α β Γ p s : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    discreteCashStep fB fA (discreteCashRec fB fA x c q i ΔNa ΔNb α β Γ p s k) c
      (α k) (β k) (ΔNa k : ℝ) (ΔNb k : ℝ) (p k) (s k)
      (discreteClippedDeltaQ fB fA q i ΔNa ΔNb Γ p s k)

/-- Closed-form equivalence between `discreteCashRec ... N` and `discreteCashAtMaturity`. -/
theorem discreteCashRec_eq_discreteCashAtMaturity (fB fA : ℝ → ℝ) (x c q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (α β Γ p s : ℕ → ℝ) (N : ℕ) :
    discreteCashRec fB fA x c q i ΔNa ΔNb α β Γ p s N =
      discreteCashAtMaturity fB fA x c N α β (fun k ↦ (ΔNa k : ℝ)) (fun k ↦ (ΔNb k : ℝ))
        p s (discreteClippedDeltaQ fB fA q i ΔNa ΔNb Γ p s) := by
  induction N with
  | zero => simp [discreteCashRec, discreteCashAtMaturity_apply]
  | succ N ih =>
    rw [discreteCashRec, discreteCashAtMaturity_succ, ih]

/-- Coupled pathwise discrete objective payoff (`main.tex` Eq. 18, line 844) with state/control
recursion `(I_k, Q_k, ΔQ_k, X_k)` driven by `(α, β, Γ, ΔNa, ΔNb, E)`. -/
def discreteCoupledPathPayoff (fB fA φ : ℝ → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (x c T : ℝ) (N : ℕ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (α β Γ : ℕ → ℝ) (E : ℕ → MarketState) : ℝ :=
  let δt := discreteTimeStep T N
  let p := fun k ↦ (E k).p
  let s := fun k ↦ (E k).s
  let Q := discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s
  let I := discreteOptionInventory i ΔNa ΔNb
  let pen := fun k ↦ g (discreteTimeGrid T N (k + 1)) (Q (k + 1)) (I (k + 1)) (E (k + 1)) +
    h (discreteTimeGrid T N (k + 1)) (Q (k + 1)) (I (k + 1)) (E (k + 1))
  discretePathPayoff fB fA φ x c δt N α β (fun k ↦ (ΔNa k : ℝ)) (fun k ↦ (ΔNb k : ℝ)) p s
    (discreteClippedDeltaQ fB fA q i ΔNa ΔNb Γ p s) pen (Q N) (I N) (E N).p (E N).s

/-- Coupled pathwise reduced discrete payoff obtained after replacing `α_k ΔN_k^a - β_k ΔN_k^b` by
its discrete compensator `δ_t (α_k λ^a - β_k λ^b)` (`main.tex` lines 851–855). -/
def discreteCoupledReducedPayoff (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c T : ℝ) (N : ℕ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → ℤ) (α β Γ : ℕ → ℝ) (E : ℕ → MarketState) : ℝ :=
  let δt := discreteTimeStep T N
  let p := fun k ↦ (E k).p
  let s := fun k ↦ (E k).s
  let Q := discreteUnderlyingInventory fB fA q i ΔNa ΔNb Γ p s
  let I := discreteOptionInventory i ΔNa ΔNb
  let ΔQ := discreteClippedDeltaQ fB fA q i ΔNa ΔNb Γ p s
  δt * (∑ k ∈ Finset.range N,
      (α k * lamA (discreteTimeGrid T N k) (α k) (β k) (E k) -
        β k * lamB (discreteTimeGrid T N k) (α k) (β k) (E k))) +
    (∑ k ∈ Finset.range N,
      (execRevenueBid fB (bestBid (p k) (s k)) (max (-ΔQ k) 0) -
        execCostAsk fA (bestAsk (p k) (s k)) (max (ΔQ k) 0) - if ΔQ k ≠ 0 then c else 0)) -
    δt * (∑ k ∈ Finset.range N,
      (g (discreteTimeGrid T N (k + 1)) (Q (k + 1)) (I (k + 1)) (E (k + 1)) +
        h (discreteTimeGrid T N (k + 1)) (Q (k + 1)) (I (k + 1)) (E (k + 1)))) +
    liquidationValue fB fA φ (Q N) (I N) (E N).p (E N).s

/-- Discrete-time state/control filtration `ℱ_k^π = σ(Z_0, ..., Z_k)` generated by a discrete
state sequence `Z : ℕ → Ω → α` (`main.tex` lines 827–834). -/
def discreteGeneratedFiltration {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    (Z : ℕ → Ω → α) (hZ : ∀ k, Measurable (Z k)) : Filtration ℕ mΩ where
  seq k := ⨆ j ≤ k, MeasurableSpace.comap (Z j) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun j hj ↦ ⟨j, hj.trans hmn, le_rfl⟩
  le' _ := iSup₂_le fun j _ ↦ (hZ j).comap_le

/-- At every step `j ≤ k`, `Z j` is measurable with respect to `discreteGeneratedFiltration Z hZ k`
(`main.tex` lines 835–836). -/
theorem measurable_discreteGeneratedFiltration {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (Z : ℕ → Ω → α) (hZ : ∀ k, Measurable (Z k)) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[discreteGeneratedFiltration Z hZ k] (Z j) :=
  Measurable.mono (comap_measurable (Z j))
    (le_iSup₂ (f := fun j (_ : j ≤ k) ↦ MeasurableSpace.comap (Z j) inferInstance) j hjk) le_rfl

/-- Discrete-time compensator identity and cash reduction (`main.tex` lines 832–855): under a
discrete filtration `ℱd : Filtration ℕ mΩ` for which `(α_k, β_k)` are `ℱd k`-adapted and the
option arrival increments satisfy `μ[ΔN_k^{a/b} | ℱd k] =ᵐ[μ] δ_t * λ^{a/b}(t_k, α_k, β_k, E_k)`,
the coupled discrete objective equals `x` plus the expectation of `discreteCoupledReducedPayoff`. -/
theorem discreteCoupledObjective_eq_add_reduced {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱd : Filtration ℕ mΩ)
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c T : ℝ) (N : ℕ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → Ω → ℤ) (α β Γ : ℕ → Ω → ℝ) (E : ℕ → Ω → MarketState)
    (hα_adap : ∀ k < N, StronglyMeasurable[ℱd k] (α k))
    (hβ_adap : ∀ k < N, StronglyMeasurable[ℱd k] (β k))
    (hNa_int : ∀ k < N, Integrable (fun ω ↦ (ΔNa k ω : ℝ)) μ)
    (hNb_int : ∀ k < N, Integrable (fun ω ↦ (ΔNb k ω : ℝ)) μ)
    (hCompA : ∀ k < N, μ[fun ω ↦ (ΔNa k ω : ℝ) | ℱd k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N * lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))
    (hCompB : ∀ k < N, μ[fun ω ↦ (ΔNb k ω : ℝ) | ℱd k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N * lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))
    (hFlowA_int : ∀ k < N, Integrable (fun ω ↦ α k ω * (ΔNa k ω : ℝ)) μ)
    (hFlowB_int : ∀ k < N, Integrable (fun ω ↦ β k ω * (ΔNb k ω : ℝ)) μ)
    (hRedA_int : ∀ k < N, Integrable
      (fun ω ↦ α k ω * (discreteTimeStep T N *
        lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))) μ)
    (hRedB_int : ∀ k < N, Integrable
      (fun ω ↦ β k ω * (discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))) μ)
    (hRest_int : Integrable (fun ω ↦
      (∑ k ∈ Finset.range N,
        (execRevenueBid fB (bestBid (E k ω).p (E k ω).s)
          (max (-discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
         execCostAsk fA (bestAsk (E k ω).p (E k ω).s)
          (max (discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
         if discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k ≠ 0 then c else 0)) -
      discreteTimeStep T N * (∑ k ∈ Finset.range N,
        (g (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
          (E (k + 1) ω) +
        h (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
          (E (k + 1) ω))) +
      liquidationValue fB fA φ
        (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) N)
        (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) N)
        (E N ω).p (E N ω).s) μ) :
    ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) ∂μ =
      x + ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) ∂μ := by
  have hcomp_term : ∀ (m : MeasurableSpace Ω) (_ : m ≤ mΩ) (Z r_inc r_cond : Ω → ℝ),
      StronglyMeasurable[m] Z → Integrable r_inc μ →
      μ[r_inc | m] =ᵐ[μ] r_cond →
      Integrable (fun ω ↦ Z ω * r_inc ω) μ →
      Integrable (fun ω ↦ Z ω * r_cond ω) μ →
      ∫ ω, Z ω * r_inc ω ∂μ = ∫ ω, Z ω * r_cond ω ∂μ := by
    intro m hm Z r_inc r_cond hZm hR_int hCE hZR_int _
    have hpull : μ[fun ω ↦ Z ω * r_inc ω | m] =ᵐ[μ]
        fun ω ↦ Z ω * (μ[r_inc | m] ω) :=
      condExp_mul_of_stronglyMeasurable_left hZm hZR_int hR_int
    have hce_eq : μ[fun ω ↦ Z ω * r_inc ω | m] =ᵐ[μ] fun ω ↦ Z ω * r_cond ω := by
      filter_upwards [hpull, hCE] with ω h1 h2
      rw [h1, h2]
    calc ∫ ω, Z ω * r_inc ω ∂μ
        = ∫ ω, μ[fun ω' ↦ Z ω' * r_inc ω' | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, Z ω * r_cond ω ∂μ := integral_congr_ae hce_eq
  have hA_term (k : ℕ) (hk : k ∈ Finset.range N) :
      ∫ ω, α k ω * (ΔNa k ω : ℝ) ∂μ =
        ∫ ω, α k ω * (discreteTimeStep T N *
          lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)) ∂μ :=
    hcomp_term (ℱd k) (ℱd.le k) (α k) (fun ω ↦ (ΔNa k ω : ℝ))
      (fun ω ↦ discreteTimeStep T N * lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))
      (hα_adap k (Finset.mem_range.mp hk))
      (hNa_int k (Finset.mem_range.mp hk)) (hCompA k (Finset.mem_range.mp hk))
      (hFlowA_int k (Finset.mem_range.mp hk)) (hRedA_int k (Finset.mem_range.mp hk))
  have hB_term (k : ℕ) (hk : k ∈ Finset.range N) :
      ∫ ω, β k ω * (ΔNb k ω : ℝ) ∂μ =
        ∫ ω, β k ω * (discreteTimeStep T N *
          lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)) ∂μ :=
    hcomp_term (ℱd k) (ℱd.le k) (β k) (fun ω ↦ (ΔNb k ω : ℝ))
      (fun ω ↦ discreteTimeStep T N * lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))
      (hβ_adap k (Finset.mem_range.mp hk))
      (hNb_int k (Finset.mem_range.mp hk)) (hCompB k (Finset.mem_range.mp hk))
      (hFlowB_int k (Finset.mem_range.mp hk)) (hRedB_int k (Finset.mem_range.mp hk))
  have hAB_term (k : ℕ) (hk : k ∈ Finset.range N) :
      ∫ ω, (α k ω * (ΔNa k ω : ℝ) - β k ω * (ΔNb k ω : ℝ)) ∂μ =
        ∫ ω, (α k ω * (discreteTimeStep T N *
          lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)) -
          β k ω * (discreteTimeStep T N *
            lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))) ∂μ := by
    have hk' := Finset.mem_range.mp hk
    rw [integral_sub (hFlowA_int k hk') (hFlowB_int k hk'), hA_term k hk, hB_term k hk,
      ← integral_sub (hRedA_int k hk') (hRedB_int k hk')]
  let rawFlow : Ω → ℝ := fun ω ↦
    ∑ k ∈ Finset.range N, (α k ω * (ΔNa k ω : ℝ) - β k ω * (ΔNb k ω : ℝ))
  let compSum : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N,
    (α k ω * (discreteTimeStep T N *
      lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)) -
      β k ω * (discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)))
  let compFlow : Ω → ℝ := fun ω ↦ discreteTimeStep T N * ∑ k ∈ Finset.range N,
    (α k ω * lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω) -
      β k ω * lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω))
  have hcomp_eq_fun : compSum = compFlow := by
    ext ω
    dsimp only [compSum, compFlow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrawFlow_int : Integrable rawFlow μ :=
    integrable_finsetSum (Finset.range N) fun k hk ↦
      (hFlowA_int k (Finset.mem_range.mp hk)).sub (hFlowB_int k (Finset.mem_range.mp hk))
  have hcompSum_int : Integrable compSum μ :=
    integrable_finsetSum (Finset.range N) fun k hk ↦
      (hRedA_int k (Finset.mem_range.mp hk)).sub (hRedB_int k (Finset.mem_range.mp hk))
  have hcompFlow_int : Integrable compFlow μ := hcomp_eq_fun ▸ hcompSum_int
  have hflow_eq : ∫ ω, rawFlow ω ∂μ = ∫ ω, compFlow ω ∂μ := by
    dsimp only [rawFlow]
    rw [integral_finsetSum (Finset.range N)
      (f := fun k ω ↦ α k ω * (ΔNa k ω : ℝ) - β k ω * (ΔNb k ω : ℝ))
      (fun k hk ↦ (hFlowA_int k (Finset.mem_range.mp hk)).sub
        (hFlowB_int k (Finset.mem_range.mp hk))),
      Finset.sum_congr rfl fun k hk ↦ hAB_term k hk,
      ← integral_finsetSum (Finset.range N)
        (f := fun k ω ↦ α k ω * (discreteTimeStep T N *
          lamA (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)) -
          β k ω * (discreteTimeStep T N *
            lamB (discreteTimeGrid T N k) (α k ω) (β k ω) (E k ω)))
        (fun k hk ↦ (hRedA_int k (Finset.mem_range.mp hk)).sub
          (hRedB_int k (Finset.mem_range.mp hk)))]
    change ∫ ω, compSum ω ∂μ = ∫ ω, compFlow ω ∂μ
    rw [hcomp_eq_fun]
  let rest : Ω → ℝ := fun ω ↦
    (∑ k ∈ Finset.range N,
      (execRevenueBid fB (bestBid (E k ω).p (E k ω).s)
        (max (-discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
       execCostAsk fA (bestAsk (E k ω).p (E k ω).s)
        (max (discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
       if discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k ≠ 0 then c else 0)) -
    discreteTimeStep T N * (∑ k ∈ Finset.range N,
      (g (discreteTimeGrid T N (k + 1))
        (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
        (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
        (E (k + 1) ω) +
      h (discreteTimeGrid T N (k + 1))
        (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
        (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
        (E (k + 1) ω))) +
    liquidationValue fB fA φ
      (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
        (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) N)
      (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) N)
      (E N ω).p (E N ω).s
  have hraw_pt (ω : Ω) :
      discreteCoupledPathPayoff fB fA φ g h x c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) =
      x + (rawFlow ω + rest ω) := by
    simp only [discreteCoupledPathPayoff, discreteObjective_eq_add, rawFlow, rest]
    ring
  have hred_pt (ω : Ω) :
      discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) =
      compFlow ω + rest ω := by
    simp only [discreteCoupledReducedPayoff, compFlow, rest]
    ring
  have hcongr_lhs : (fun ω ↦ discreteCoupledPathPayoff fB fA φ g h x c T N q i
      (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
      (fun k ↦ Γ k ω) (fun k ↦ E k ω)) = fun ω ↦ x + (rawFlow ω + rest ω) :=
    funext hraw_pt
  have hcongr_rhs : (fun ω ↦ discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
      (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω) (fun k ↦ α k ω) (fun k ↦ β k ω)
      (fun k ↦ Γ k ω) (fun k ↦ E k ω)) = fun ω ↦ compFlow ω + rest ω :=
    funext hred_pt
  rw [hcongr_lhs, hcongr_rhs,
    integral_add (f := fun _ ↦ x) (g := fun ω ↦ rawFlow ω + rest ω)
      (integrable_const x) (hrawFlow_int.add hRest_int),
    integral_const, probReal_univ, one_smul,
    integral_add (f := rawFlow) (g := rest) hrawFlow_int hRest_int,
    integral_add (f := compFlow) (g := rest) hcompFlow_int hRest_int, hflow_eq]

/-- Value-function cash-additivity and compensator reduction `sup J_π = x + sup J_π^(red)` for
the coupled §4.1 discrete-time simulator (`main.tex` lines 849–864), derived via
`discreteCoupledObjective_eq_add_reduced` without an objective-equality oracle. -/
theorem discreteCoupledValueFun_eq_add {Ω Policy : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c T : ℝ) (N : ℕ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : Policy → ℕ → Ω → ℤ) (α β Γ : Policy → ℕ → Ω → ℝ) (E : Policy → ℕ → Ω → MarketState)
    (ℱd : Policy → Filtration ℕ mΩ) (Policies : Set Policy) (hPolicies_ne : Policies.Nonempty)
    (hα_adap : ∀ π ∈ Policies, ∀ k < N, StronglyMeasurable[ℱd π k] (α π k))
    (hβ_adap : ∀ π ∈ Policies, ∀ k < N, StronglyMeasurable[ℱd π k] (β π k))
    (hNa_int : ∀ π ∈ Policies, ∀ k < N, Integrable (fun ω ↦ (ΔNa π k ω : ℝ)) μ)
    (hNb_int : ∀ π ∈ Policies, ∀ k < N, Integrable (fun ω ↦ (ΔNb π k ω : ℝ)) μ)
    (hCompA : ∀ π ∈ Policies, ∀ k < N, μ[fun ω ↦ (ΔNa π k ω : ℝ) | ℱd π k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N *
        lamA (discreteTimeGrid T N k) (α π k ω) (β π k ω) (E π k ω))
    (hCompB : ∀ π ∈ Policies, ∀ k < N, μ[fun ω ↦ (ΔNb π k ω : ℝ) | ℱd π k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (α π k ω) (β π k ω) (E π k ω))
    (hFlowA_int : ∀ π ∈ Policies, ∀ k < N, Integrable (fun ω ↦ α π k ω * (ΔNa π k ω : ℝ)) μ)
    (hFlowB_int : ∀ π ∈ Policies, ∀ k < N, Integrable (fun ω ↦ β π k ω * (ΔNb π k ω : ℝ)) μ)
    (hRedA_int : ∀ π ∈ Policies, ∀ k < N, Integrable
      (fun ω ↦ α π k ω * (discreteTimeStep T N *
        lamA (discreteTimeGrid T N k) (α π k ω) (β π k ω) (E π k ω))) μ)
    (hRedB_int : ∀ π ∈ Policies, ∀ k < N, Integrable
      (fun ω ↦ β π k ω * (discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (α π k ω) (β π k ω) (E π k ω))) μ)
    (hRest_int : ∀ π ∈ Policies, Integrable (fun ω ↦
      (∑ k ∈ Finset.range N,
        (execRevenueBid fB (bestBid (E π k ω).p (E π k ω).s)
          (max (-discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
            (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) k) 0) -
         execCostAsk fA (bestAsk (E π k ω).p (E π k ω).s)
          (max (discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
            (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) k) 0) -
         if discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
            (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) k ≠ 0 then c else 0)) -
      discreteTimeStep T N * (∑ k ∈ Finset.range N,
        (g (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
            (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω) (k + 1))
          (E π (k + 1) ω) +
        h (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
            (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω) (k + 1))
          (E π (k + 1) ω))) +
      liquidationValue fB fA φ
        (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω)
          (fun j ↦ Γ π j ω) (fun j ↦ (E π j ω).p) (fun j ↦ (E π j ω).s) N)
        (discreteOptionInventory i (fun j ↦ ΔNa π j ω) (fun j ↦ ΔNb π j ω) N)
        (E π N ω).p (E π N ω).s) μ)
    (hPolicies_bdd : BddAbove ((fun π ↦ ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T
      N q i (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
      (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies)) :
    sSup ((fun π ↦ ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
      (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
      (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies) =
    x + sSup ((fun π ↦ ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
      (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
      (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies) := by
  have hPolicies_eq : ∀ π ∈ Policies,
      ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
        (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
        (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ =
      x + ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
        (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
        (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ := fun π hπ ↦
    discreteCoupledObjective_eq_add_reduced (ℱd π) fB fA φ lamB lamA g h x c T N q i
      (ΔNa π) (ΔNb π) (α π) (β π) (Γ π) (E π)
      (hα_adap π hπ) (hβ_adap π hπ) (hNa_int π hπ) (hNb_int π hπ)
      (hCompA π hπ) (hCompB π hπ) (hFlowA_int π hπ) (hFlowB_int π hπ)
      (hRedA_int π hπ) (hRedB_int π hπ) (hRest_int π hπ)
  have himg_ne : ((fun π ↦ ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
      (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
      (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies).Nonempty := hPolicies_ne.image _
  have himg_ne' : ((fun π ↦ ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
      (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
      (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies).Nonempty := hPolicies_ne.image _
  refine le_antisymm ?_ ?_
  · refine csSup_le himg_ne ?_
    rintro y ⟨π, hπ, rfl⟩
    dsimp only
    rw [hPolicies_eq π hπ]
    exact add_le_add_right (le_csSup hPolicies_bdd ⟨π, hπ, rfl⟩) x
  · have hbdd_x : BddAbove ((fun π ↦ ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
        (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
        (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies) := by
      rcases hPolicies_bdd with ⟨M, hM⟩
      refine ⟨x + M, ?_⟩
      rintro y ⟨π, hπ, rfl⟩
      dsimp only
      rw [hPolicies_eq π hπ]
      exact add_le_add_right (hM ⟨π, hπ, rfl⟩) x
    have hle_sub : sSup ((fun π ↦ ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
        (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
        (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies) ≤
        sSup ((fun π ↦ ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
          (fun k ↦ ΔNa π k ω) (fun k ↦ ΔNb π k ω) (fun k ↦ α π k ω) (fun k ↦ β π k ω)
          (fun k ↦ Γ π k ω) (fun k ↦ E π k ω) ∂μ) '' Policies) - x := by
      refine csSup_le himg_ne' ?_
      rintro y ⟨π, hπ, rfl⟩
      dsimp only
      refine le_sub_iff_add_le'.mpr ?_
      rw [← hPolicies_eq π hπ]
      exact le_csSup hbdd_x ⟨π, hπ, rfl⟩
    linarith

/-- Specialization of `discreteCoupledObjective_eq_add_reduced` directly to the generated discrete
state/control filtration `ℱ_k^π = σ(Z_0, ..., Z_k)` (`discreteGeneratedFiltration Z hZ`,
`main.tex` lines 831–855) when the agent's option quotes `(α_k, β_k)` are Borel feedback maps of
the discrete state vector `Z_k`. -/
theorem discreteCoupledObjective_eq_add_reduced_generated {Ω αS : Type*} [MeasurableSpace Ω]
    [MeasurableSpace αS] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → αS) (hZ : ∀ k, Measurable (Z k))
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c T : ℝ) (N : ℕ) (q : ℝ) (i : ℤ)
    (ΔNa ΔNb : ℕ → Ω → ℤ) (αPolicy βPolicy : ℕ → αS → ℝ) (Γ : ℕ → Ω → ℝ)
    (E : ℕ → Ω → MarketState)
    (hα_meas : ∀ k < N, StronglyMeasurable (αPolicy k))
    (hβ_meas : ∀ k < N, StronglyMeasurable (βPolicy k))
    (hNa_int : ∀ k < N, Integrable (fun ω ↦ (ΔNa k ω : ℝ)) μ)
    (hNb_int : ∀ k < N, Integrable (fun ω ↦ (ΔNb k ω : ℝ)) μ)
    (hCompA : ∀ k < N, μ[fun ω ↦ (ΔNa k ω : ℝ) | discreteGeneratedFiltration Z hZ k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N *
        lamA (discreteTimeGrid T N k) (αPolicy k (Z k ω)) (βPolicy k (Z k ω)) (E k ω))
    (hCompB : ∀ k < N, μ[fun ω ↦ (ΔNb k ω : ℝ) | discreteGeneratedFiltration Z hZ k] =ᵐ[μ]
      fun ω ↦ discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (αPolicy k (Z k ω)) (βPolicy k (Z k ω)) (E k ω))
    (hFlowA_int : ∀ k < N, Integrable (fun ω ↦ αPolicy k (Z k ω) * (ΔNa k ω : ℝ)) μ)
    (hFlowB_int : ∀ k < N, Integrable (fun ω ↦ βPolicy k (Z k ω) * (ΔNb k ω : ℝ)) μ)
    (hRedA_int : ∀ k < N, Integrable
      (fun ω ↦ αPolicy k (Z k ω) * (discreteTimeStep T N *
        lamA (discreteTimeGrid T N k) (αPolicy k (Z k ω)) (βPolicy k (Z k ω)) (E k ω))) μ)
    (hRedB_int : ∀ k < N, Integrable
      (fun ω ↦ βPolicy k (Z k ω) * (discreteTimeStep T N *
        lamB (discreteTimeGrid T N k) (αPolicy k (Z k ω)) (βPolicy k (Z k ω)) (E k ω))) μ)
    (hRest_int : Integrable (fun ω ↦
      (∑ k ∈ Finset.range N,
        (execRevenueBid fB (bestBid (E k ω).p (E k ω).s)
          (max (-discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
         execCostAsk fA (bestAsk (E k ω).p (E k ω).s)
          (max (discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k) 0) -
         if discreteClippedDeltaQ fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) k ≠ 0 then c else 0)) -
      discreteTimeStep T N * (∑ k ∈ Finset.range N,
        (g (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
          (E (k + 1) ω) +
        h (discreteTimeGrid T N (k + 1))
          (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
            (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) (k + 1))
          (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) (k + 1))
          (E (k + 1) ω))) +
      liquidationValue fB fA φ
        (discreteUnderlyingInventory fB fA q i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω)
          (fun j ↦ Γ j ω) (fun j ↦ (E j ω).p) (fun j ↦ (E j ω).s) N)
        (discreteOptionInventory i (fun j ↦ ΔNa j ω) (fun j ↦ ΔNb j ω) N)
        (E N ω).p (E N ω).s) μ) :
    ∫ ω, discreteCoupledPathPayoff fB fA φ g h x c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω)
        (fun k ↦ αPolicy k (Z k ω)) (fun k ↦ βPolicy k (Z k ω))
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) ∂μ =
      x + ∫ ω, discreteCoupledReducedPayoff fB fA φ lamB lamA g h c T N q i
        (fun k ↦ ΔNa k ω) (fun k ↦ ΔNb k ω)
        (fun k ↦ αPolicy k (Z k ω)) (fun k ↦ βPolicy k (Z k ω))
        (fun k ↦ Γ k ω) (fun k ↦ E k ω) ∂μ :=
  discreteCoupledObjective_eq_add_reduced (discreteGeneratedFiltration Z hZ) fB fA φ lamB lamA g h
    x c T N q i ΔNa ΔNb (fun k ω ↦ αPolicy k (Z k ω)) (fun k ω ↦ βPolicy k (Z k ω)) Γ E
    (fun k hk ↦ (hα_meas k hk).comp_measurable (measurable_discreteGeneratedFiltration Z hZ le_rfl))
    (fun k hk ↦ (hβ_meas k hk).comp_measurable (measurable_discreteGeneratedFiltration Z hZ le_rfl))
    hNa_int hNb_int hCompA hCompB hFlowA_int hFlowB_int hRedA_int hRedB_int hRest_int

end DiscreteSimulator

end Papers.arxiv_2511_02518
