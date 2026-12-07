module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.Process.Filtration

/-!
# Discrete-Time Transient Price Impact Market Setup

Formalizes Section 2 (market primitives, trading strategies, half-spread and cash-account
dynamics, utility integrability, and depth lower bound) and the Section 3 innovation /
market-bound estimates of Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market
where price impact is transient"* (`arXiv:2511.12093v2`).

## Main declarations

* `Papers.arxiv_2511_12093.TransientMarket`: discrete-time market with horizon $T \ge 2$,
  adapted mid-price $P_t$, nonnegative adapted resilience $r_t$, positive adapted depth
  $\delta_t$, initial half-spread $\zeta_0 \ge 0$, and $\mathcal{F}_T$-measurable obligation $B$.
* `Papers.arxiv_2511_12093.IsTrivialSigmaAlgebra`: $P$-triviality predicate on a
  sub-$\sigma$-algebra.
* `Papers.arxiv_2511_12093.IsAdmissibleStrategy`,
  `Papers.arxiv_2511_12093.IsLiquidatingStrategy`,
  `Papers.arxiv_2511_12093.strategyIncrement`,
  `Papers.arxiv_2511_12093.strategyFromIncrements`: predictable trading strategies
  $\mathcal{A}$, liquidating strategies $\mathcal{A}_0$, and increment-sum parameterization.
* `Papers.arxiv_2511_12093.discount`, `Papers.arxiv_2511_12093.spread`,
  `Papers.arxiv_2511_12093.cashAccount`, `Papers.arxiv_2511_12093.innovation`,
  `Papers.arxiv_2511_12093.lambdaBound`: resilience discount factors $\rho_{j,t}$, recursive
  half-spread $\zeta_t^X$, cash account $\xi_t^X$, step innovation $\kappa_{d+1}(\omega, v)$,
  explicit terminal wealth formula, and quadratic upper bound $\lambda_t(\omega, h)$.
* `Papers.arxiv_2511_12093.expectedUtility`: extended-real expectation guarding totalized
  Bochner integrals on strategies with infinite negative-part expectation.
* `Papers.arxiv_2511_12093.IsAdmissibleUtility`,
  `Papers.arxiv_2511_12093.isAdmissibleUtility_of_concave`,
  `Papers.arxiv_2511_12093.HasDepthLowerBound`: utility and uniform depth assumptions.

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 2
(`\label{setup}`, lines 122–283) and Section 3 (`\label{poof}`, lines 443–470):
* `\label{setup}`: `TransientMarket`, `IsTrivialSigmaAlgebra`, `IsAdmissibleStrategy`,
  `IsLiquidatingStrategy`, `strategyIncrement`, `strategyFromIncrements`,
  `measurable_strategyIncrement_terminal`.
* `\label{spred}`, `\label{baccount}`: `spread`, `cashAccount`, `discount`.
* `\label{expli}`: `cashAccount_eq_sum_innovation`, `cashAccount_eq_explicit`,
  `cashAccount_terminal_eq_explicit`.
* `\label{uint}`, Remark (lines 220–229): `IsAdmissibleUtility`,
  `concave_utility_midpoint_integral`, `isAdmissibleUtility_of_concave`.
* `\label{deltacska}`: `HasDepthLowerBound`.
* `\label{kappafg}`, `\label{lambda}`: `innovation`, `concaveOn_innovation_snoc`, `lambdaBound`,
  `innovation_le_lambda`, `lambdaBound_le_max`, `lambdaBound_le_quad_split`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### 1. Market Primitives and Initial Triviality -/

section MarketPrimitives

/-- Discrete-time financial market with transient price impact on a filtered probability space
`(Ω, mΩ, P, ℱ)`, comprising a time horizon `T ≥ 2`, an adapted mid-price process `price`, a
nonnegative adapted resilience process `resilience`, a positive adapted market-depth process
`depth`, a nonnegative initial half-spread `initSpread`, and an `ℱ T`-measurable terminal payment
obligation `obligation`. -/
structure TransientMarket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) where
  /-- Trading horizon $T \ge 2$. -/
  T : ℕ
  /-- Horizon lower bound $2 \le T$. -/
  two_le_T : 2 ≤ T
  /-- Mid-price process $P_t$, $t = 0, \ldots, T$. -/
  price : ℕ → Ω → ℝ
  /-- Adaptedness of `price t` to `ℱ t` for `t ≤ T`. -/
  price_adapted : ∀ t ≤ T, Measurable[ℱ t] (price t)
  /-- Resilience rate process $r_t$, $t = 0, \ldots, T - 1$. -/
  resilience : ℕ → Ω → ℝ
  /-- Adaptedness of `resilience t` to `ℱ t` for `t < T`. -/
  resilience_adapted : ∀ t < T, Measurable[ℱ t] (resilience t)
  /-- Nonnegativity of `resilience t` for `t < T`. -/
  resilience_nonneg : ∀ t < T, ∀ ω, 0 ≤ resilience t ω
  /-- Market depth process $\delta_t$, $t = 1, \ldots, T$. -/
  depth : ℕ → Ω → ℝ
  /-- Adaptedness of `depth t` to `ℱ t` for `1 ≤ t ≤ T`. -/
  depth_adapted : ∀ t, 1 ≤ t → t ≤ T → Measurable[ℱ t] (depth t)
  /-- Positivity of `depth t` for `1 ≤ t ≤ T`. -/
  depth_pos : ∀ t, 1 ≤ t → t ≤ T → ∀ ω, 0 < depth t ω
  /-- Initial half-spread $\zeta_0 \ge 0$. -/
  initSpread : ℝ
  /-- Nonnegativity of the initial half-spread $\zeta_0 \ge 0$. -/
  initSpread_nonneg : 0 ≤ initSpread
  /-- Terminal random payment obligation $B$. -/
  obligation : Ω → ℝ
  /-- $\mathcal{F}_T$-measurability of the terminal payment obligation $B$. -/
  obligation_measurable : Measurable[ℱ T] obligation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

namespace TransientMarket

/-- The trading horizon satisfies `1 ≤ M.T`. -/
theorem one_le_T (M : TransientMarket P ℱ) : 1 ≤ M.T :=
  Nat.le_trans (by decide) M.two_le_T

/-- The trading horizon satisfies `1 < M.T`. -/
theorem one_lt_T (M : TransientMarket P ℱ) : 1 < M.T :=
  M.two_le_T

/-- The mid-price `M.price t` is measurable with respect to the ambient `σ`-algebra for
`t ≤ M.T`. -/
theorem price_measurable (M : TransientMarket P ℱ) {t : ℕ} (ht : t ≤ M.T) :
    Measurable (M.price t) :=
  (M.price_adapted t ht).mono (ℱ.le t) le_rfl

/-- The resilience `M.resilience t` is measurable with respect to the ambient `σ`-algebra for
`t < M.T`. -/
theorem resilience_measurable (M : TransientMarket P ℱ) {t : ℕ} (ht : t < M.T) :
    Measurable (M.resilience t) :=
  (M.resilience_adapted t ht).mono (ℱ.le t) le_rfl

/-- The market depth `M.depth t` is measurable with respect to the ambient `σ`-algebra for
`1 ≤ t ≤ M.T`. -/
theorem depth_measurable (M : TransientMarket P ℱ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T) :
    Measurable (M.depth t) :=
  (M.depth_adapted t ht1 ht2).mono (ℱ.le t) le_rfl

/-- Market depth `M.depth t ω` is nonzero for `1 ≤ t ≤ M.T`. -/
theorem depth_ne_zero (M : TransientMarket P ℱ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T)
    (ω : Ω) : M.depth t ω ≠ 0 :=
  (M.depth_pos t ht1 ht2 ω).ne'

/-- The terminal obligation `M.obligation` is measurable with respect to the ambient
`σ`-algebra. -/
theorem obligation_measurable_ambient (M : TransientMarket P ℱ) : Measurable M.obligation :=
  M.obligation_measurable.mono (ℱ.le M.T) le_rfl

end TransientMarket

/-- A sub-`σ`-algebra `m` is `P`-trivial when every `m`-measurable set has measure `0` or `1`. -/
def IsTrivialSigmaAlgebra (P : Measure Ω) (m : MeasurableSpace Ω) : Prop :=
  ∀ s, MeasurableSet[m] s → P s = 0 ∨ P s = 1

/-- Unfolding characterization of `IsTrivialSigmaAlgebra`. -/
theorem isTrivialSigmaAlgebra_iff (P : Measure Ω) (m : MeasurableSpace Ω) :
    IsTrivialSigmaAlgebra P m ↔ ∀ s, MeasurableSet[m] s → P s = 0 ∨ P s = 1 :=
  Iff.rfl

end MarketPrimitives

/-! ### 2. Admissible Strategies and Increment Parameterization -/

section Strategies

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Predictable trading strategies `𝒜`: processes `X : ℕ → Ω → ℝ` starting at `X 0 = 0` such
that `X t` is `ℱ (t - 1)`-measurable for all `1 ≤ t ≤ M.T`. -/
def IsAdmissibleStrategy (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) : Prop :=
  X 0 = 0 ∧ ∀ t, 1 ≤ t → t ≤ M.T → Measurable[ℱ (t - 1)] (X t)

/-- Unfolding characterization of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_iff (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) :
    IsAdmissibleStrategy M X ↔
      X 0 = 0 ∧ ∀ t, 1 ≤ t → t ≤ M.T → Measurable[ℱ (t - 1)] (X t) :=
  Iff.rfl

/-- An admissible strategy vanishes at time `0`. -/
theorem IsAdmissibleStrategy.zero {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) : X 0 = 0 :=
  hX.1

/-- Pointwise vanishing at time `0` of an admissible strategy. -/
theorem IsAdmissibleStrategy.zero_apply {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) (ω : Ω) : X 0 ω = 0 :=
  congrFun hX.1 ω

/-- Measurability of `X t` with respect to `ℱ (t - 1)` for `1 ≤ t ≤ M.T`. -/
theorem IsAdmissibleStrategy.measurable {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T) :
    Measurable[ℱ (t - 1)] (X t) :=
  hX.2 t ht1 ht2

/-- Ambient measurability of `X t` for `t ≤ M.T` when `X` is admissible. -/
theorem IsAdmissibleStrategy.measurable_ambient {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht : t ≤ M.T) : Measurable (X t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [hX.zero]
    exact measurable_const
  · exact (hX.measurable ht_pos ht).mono (ℱ.le (t - 1)) le_rfl

/-- Liquidating admissible strategies `𝒜₀`: admissible strategies `X` satisfying `X M.T = 0`. -/
def IsLiquidatingStrategy (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) : Prop :=
  IsAdmissibleStrategy M X ∧ X M.T = 0

/-- Unfolding characterization of `IsLiquidatingStrategy`. -/
theorem isLiquidatingStrategy_iff (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) :
    IsLiquidatingStrategy M X ↔ IsAdmissibleStrategy M X ∧ X M.T = 0 :=
  Iff.rfl

/-- A liquidating strategy is admissible. -/
theorem IsLiquidatingStrategy.admissible {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) : IsAdmissibleStrategy M X :=
  hX.1

/-- A liquidating strategy vanishes at terminal time `M.T`. -/
theorem IsLiquidatingStrategy.terminal {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) : X M.T = 0 :=
  hX.2

/-- Pointwise terminal liquidation of a liquidating strategy. -/
theorem IsLiquidatingStrategy.terminal_apply {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) (ω : Ω) : X M.T ω = 0 :=
  congrFun hX.2 ω

/-- The identically zero process is an admissible strategy. -/
theorem isAdmissibleStrategy_zero (M : TransientMarket P ℱ) :
    IsAdmissibleStrategy M 0 :=
  ⟨rfl, fun _ _ _ ↦ measurable_const⟩

/-- The identically zero process is a liquidating strategy. -/
theorem isLiquidatingStrategy_zero (M : TransientMarket P ℱ) :
    IsLiquidatingStrategy M 0 :=
  ⟨isAdmissibleStrategy_zero M, rfl⟩

/-- Increment process `ΔX_t = X_t - X_{t-1}` for `t ≥ 1` and `0` at `t = 0`. -/
def strategyIncrement (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0 else X t ω - X (t - 1) ω

/-- Definitional unfolding of `strategyIncrement`. -/
theorem strategyIncrement_def (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    strategyIncrement X t ω = if t = 0 then 0 else X t ω - X (t - 1) ω := by
  rfl

/-- Evaluation of `strategyIncrement` at `t = 0`. -/
@[simp]
theorem strategyIncrement_zero (X : ℕ → Ω → ℝ) (ω : Ω) : strategyIncrement X 0 ω = 0 := by
  simp [strategyIncrement_def]

/-- Evaluation of `strategyIncrement` at `t + 1`. -/
@[simp]
theorem strategyIncrement_succ (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    strategyIncrement X (t + 1) ω = X (t + 1) ω - X t ω := by
  simp [strategyIncrement_def]

/-- Evaluation of `strategyIncrement` for positive `t`. -/
theorem strategyIncrement_of_pos {X : ℕ → Ω → ℝ} {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    strategyIncrement X t ω = X t ω - X (t - 1) ω := by
  have hne : t ≠ 0 := Nat.ne_of_gt ht
  simp [strategyIncrement_def, hne]

/-- Position process reconstructed by summing increments `H_1 + ... + H_t`. -/
def strategyFromIncrements (H : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, H j ω

/-- Definitional unfolding of `strategyFromIncrements`. -/
theorem strategyFromIncrements_def (H : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    strategyFromIncrements H t ω = ∑ j ∈ Finset.Icc 1 t, H j ω := by
  rfl

/-- Evaluation of `strategyFromIncrements` at `t = 0`. -/
@[simp]
theorem strategyFromIncrements_zero (H : ℕ → Ω → ℝ) (ω : Ω) :
    strategyFromIncrements H 0 ω = 0 := by
  simp [strategyFromIncrements_def]

/-- Step recurrence for `strategyFromIncrements`. -/
theorem strategyFromIncrements_succ (H : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    strategyFromIncrements H (t + 1) ω = strategyFromIncrements H t ω + H (t + 1) ω := by
  simp only [strategyFromIncrements_def]
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- Recovering increments from `strategyFromIncrements`. -/
@[simp]
theorem strategyIncrement_strategyFromIncrements (H : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    strategyIncrement (strategyFromIncrements H) t ω = if t = 0 then 0 else H t ω := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    simp [strategyFromIncrements_succ]

/-- Recovering increments at positive times from `strategyFromIncrements`. -/
theorem strategyIncrement_strategyFromIncrements_of_pos (H : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : strategyIncrement (strategyFromIncrements H) t ω = H t ω := by
  have hne : t ≠ 0 := Nat.ne_of_gt ht
  simp [hne]

/-- Recovering a process starting at `0` from its increments. -/
theorem strategyFromIncrements_strategyIncrement {X : ℕ → Ω → ℝ} (hX0 : X 0 = 0)
    (t : ℕ) (ω : Ω) : strategyFromIncrements (strategyIncrement X) t ω = X t ω := by
  induction t with
  | zero => simp [congrFun hX0 ω]
  | succ k ih =>
    rw [strategyFromIncrements_succ, ih, strategyIncrement_succ]
    ring

/-- If increments `H t` are `ℱ (t - 1)`-measurable for `1 ≤ t ≤ M.T`, then
`strategyFromIncrements H` is an admissible strategy. -/
theorem isAdmissibleStrategy_strategyFromIncrements (M : TransientMarket P ℱ)
    {H : ℕ → Ω → ℝ} (hH : ∀ t, 1 ≤ t → t ≤ M.T → Measurable[ℱ (t - 1)] (H t)) :
    IsAdmissibleStrategy M (strategyFromIncrements H) := by
  refine ⟨by ext ω; simp, fun t ht1 ht2 ↦ ?_⟩
  have h_eq : strategyFromIncrements H t = fun ω ↦ ∑ j ∈ Finset.Icc 1 t, H j ω := by
    ext ω
    exact strategyFromIncrements_def H t ω
  rw [h_eq]
  refine Finset.measurable_sum (Finset.Icc 1 t) fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact (hH j hj.1 (hj.2.trans ht2)).mono (ℱ.mono (Nat.sub_le_sub_right hj.2 1)) le_rfl

/-- For an admissible strategy `X`, the increment `strategyIncrement X t` is
`ℱ (t - 1)`-measurable for all `1 ≤ t ≤ M.T`. -/
theorem measurable_strategyIncrement {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T) :
    Measurable[ℱ (t - 1)] (strategyIncrement X t) := by
  have h_eq : strategyIncrement X t = fun ω ↦ X t ω - X (t - 1) ω := by
    ext ω
    exact strategyIncrement_of_pos ht1 ω
  rw [h_eq]
  refine (hX.measurable ht1 ht2).sub ?_
  rcases eq_or_lt_of_le ht1 with rfl | ht_gt
  · have h_zero : X (1 - 1) = fun _ ↦ 0 := hX.zero
    rw [h_zero]
    exact measurable_const
  · have h_prev : 1 ≤ t - 1 := Nat.le_sub_one_of_lt ht_gt
    exact (hX.measurable h_prev (Nat.sub_le t 1 |>.trans ht2)).mono
      (ℱ.mono (Nat.sub_le (t - 1) 1)) le_rfl

/-- Ambient measurability of `strategyIncrement X t` for `t ≤ M.T` when `X` is admissible. -/
theorem measurable_strategyIncrement_ambient {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht : t ≤ M.T) :
    Measurable (strategyIncrement X t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have h_eq : strategyIncrement X 0 = fun _ ↦ 0 := by
      ext ω
      exact strategyIncrement_zero X ω
    rw [h_eq]
    exact measurable_const
  · exact (measurable_strategyIncrement hX ht_pos ht).mono (ℱ.le (t - 1)) le_rfl

/-- For a liquidating strategy `X ∈ 𝒜₀`, the final increment satisfies
`H_T = -∑_{j=1}^{T-1} H_j`. -/
theorem strategyIncrement_terminal_eq_neg_sum {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) (ω : Ω) :
    strategyIncrement X M.T ω =
      -∑ j ∈ Finset.Icc 1 (M.T - 1), strategyIncrement X j ω := by
  have h_pos : 1 ≤ M.T := M.one_le_T
  rw [strategyIncrement_of_pos h_pos, hX.terminal_apply, zero_sub,
    ← strategyFromIncrements_strategyIncrement hX.admissible.zero (M.T - 1) ω,
    strategyFromIncrements_def]

/-- For a liquidating strategy `X ∈ 𝒜₀`, the final increment `H_T` is `ℱ (T - 2)`-measurable. -/
theorem measurable_strategyIncrement_terminal {M : TransientMarket P ℱ} {X : ℕ → Ω → ℝ}
    (hX : IsLiquidatingStrategy M X) :
    Measurable[ℱ (M.T - 2)] (strategyIncrement X M.T) := by
  have h_eq : strategyIncrement X M.T =
      fun ω ↦ -∑ j ∈ Finset.Icc 1 (M.T - 1), strategyIncrement X j ω := by
    ext ω
    exact strategyIncrement_terminal_eq_neg_sum hX ω
  rw [h_eq]
  refine Measurable.neg (Finset.measurable_sum (Finset.Icc 1 (M.T - 1)) fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj
  have hjT : j ≤ M.T := hj.2.trans (Nat.sub_le M.T 1)
  have h_le : j - 1 ≤ M.T - 2 := by omega
  exact (measurable_strategyIncrement hX.admissible hj.1 hjT).mono (ℱ.mono h_le) le_rfl

/-- Constructing a liquidating strategy `X ∈ 𝒜₀` from predictable increments `H_1, ..., H_{T-1}`
and `H_T = -∑_{j=1}^{T-1} H_j`. -/
theorem isLiquidatingStrategy_strategyFromIncrements (M : TransientMarket P ℱ)
    {H : ℕ → Ω → ℝ}
    (hH : ∀ t, 1 ≤ t → t < M.T → Measurable[ℱ (t - 1)] (H t))
    (hHT : ∀ ω, H M.T ω = -∑ j ∈ Finset.Icc 1 (M.T - 1), H j ω) :
    IsLiquidatingStrategy M (strategyFromIncrements H) := by
  have h_two : 2 ≤ M.T := M.two_le_T
  have h_adm : IsAdmissibleStrategy M (strategyFromIncrements H) := by
    refine isAdmissibleStrategy_strategyFromIncrements M fun t ht1 ht2 ↦ ?_
    rcases lt_or_eq_of_le ht2 with ht_lt | rfl
    · exact hH t ht1 ht_lt
    · have h_eq : H M.T = fun ω ↦ -∑ j ∈ Finset.Icc 1 (M.T - 1), H j ω := funext hHT
      rw [h_eq]
      refine Measurable.neg (Finset.measurable_sum (Finset.Icc 1 (M.T - 1)) fun j hj ↦ ?_)
      rw [Finset.mem_Icc] at hj
      have hj_lt : j < M.T := by omega
      exact (hH j hj.1 hj_lt).mono (ℱ.mono (by omega)) le_rfl
  refine ⟨h_adm, ?_⟩
  ext ω
  simp only [Pi.zero_apply, strategyFromIncrements_def]
  have hT_split : Finset.Icc 1 M.T = insert M.T (Finset.Icc 1 (M.T - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hT_split, Finset.sum_insert (by simp; omega), hHT ω]
  ring

end Strategies

/-! ### 3. Discount, Half-Spread, Cash Account, Innovation, and Market Bound -/

section Dynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Resilience discount factor $\rho_{j,t}(\omega) = \exp(-\sum_{i=j}^{t-1} r_i(\omega))$. -/
noncomputable def discount (M : TransientMarket P ℱ) (j t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-∑ i ∈ Finset.Ico j t, M.resilience i ω)

/-- Definitional unfolding of `discount`. -/
theorem discount_def (M : TransientMarket P ℱ) (j t : ℕ) (ω : Ω) :
    discount M j t ω = Real.exp (-∑ i ∈ Finset.Ico j t, M.resilience i ω) := by
  rfl

/-- Diagonal discount factor satisfies $\rho_{t,t} = 1$. -/
@[simp]
theorem discount_self (M : TransientMarket P ℱ) (t : ℕ) (ω : Ω) :
    discount M t t ω = 1 := by
  simp [discount_def]

/-- Discount factor equals `1` whenever `t ≤ j`. -/
theorem discount_of_le (M : TransientMarket P ℱ) {j t : ℕ} (h : t ≤ j) (ω : Ω) :
    discount M j t ω = 1 := by
  simp [discount_def, Finset.Ico_eq_empty_of_le h]

/-- Discount factors are strictly positive everywhere. -/
theorem discount_pos (M : TransientMarket P ℱ) (j t : ℕ) (ω : Ω) :
    0 < discount M j t ω := by
  rw [discount_def]
  exact Real.exp_pos _

/-- Discount factors are nonnegative everywhere. -/
theorem discount_nonneg (M : TransientMarket P ℱ) (j t : ℕ) (ω : Ω) :
    0 ≤ discount M j t ω :=
  (discount_pos M j t ω).le

/-- Discount factors satisfy $\rho_{j,t} \le 1$ for `t ≤ M.T`. -/
theorem discount_le_one (M : TransientMarket P ℱ) {j t : ℕ} (ht : t ≤ M.T) (ω : Ω) :
    discount M j t ω ≤ 1 := by
  rw [discount_def, Real.exp_le_one_iff, neg_nonpos]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  exact M.resilience_nonneg i (hi.2.trans_le ht) ω

/-- Multiplicative one-step transition $\rho_{j,t} e^{-r_t} = \rho_{j,t+1}$ for `j ≤ t`. -/
theorem discount_mul_exp_neg (M : TransientMarket P ℱ) {j t : ℕ} (hjt : j ≤ t) (ω : Ω) :
    discount M j t ω * Real.exp (-M.resilience t ω) = discount M j (t + 1) ω := by
  simp only [discount_def, ← Real.exp_add]
  congr 1
  rw [Finset.sum_Ico_succ_top hjt]
  ring

/-- Multiplicative cocycle property $\rho_{i,j} \rho_{j,k} = \rho_{i,k}$ for `i ≤ j ≤ k`. -/
theorem discount_mul_discount (M : TransientMarket P ℱ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (ω : Ω) : discount M i j ω * discount M j k ω = discount M i k ω := by
  simp only [discount_def, ← Real.exp_add]
  congr 1
  rw [← neg_add, Finset.sum_Ico_consecutive _ hij hjk]

/-- Measurability of `discount M j t` with respect to `ℱ (t - 1)` for `t ≤ M.T`. -/
theorem measurable_discount (M : TransientMarket P ℱ) {j t : ℕ} (ht : t ≤ M.T) :
    Measurable[ℱ (t - 1)] (discount M j t) := by
  have h_eq : discount M j t = fun ω ↦ Real.exp (-∑ i ∈ Finset.Ico j t, M.resilience i ω) := by
    ext ω
    exact discount_def M j t ω
  rw [h_eq]
  refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
  refine Finset.measurable_sum (Finset.Ico j t) fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  exact (M.resilience_adapted i (hi.2.trans_le ht)).mono
    (ℱ.mono (Nat.le_sub_one_of_lt hi.2)) le_rfl

/-- Ambient measurability of `discount M j t` for `t ≤ M.T`. -/
theorem measurable_discount_ambient (M : TransientMarket P ℱ) {j t : ℕ} (ht : t ≤ M.T) :
    Measurable (discount M j t) :=
  (measurable_discount M ht).mono (ℱ.le (t - 1)) le_rfl

/-- Half-spread process $\zeta^X_t$ defined recursively by $\zeta^X_0 = \zeta_0$ and
$\zeta^X_{t+1} = e^{-r_t} \zeta^X_t + |X_{t+1} - X_t| / \delta_{t+1}$. -/
noncomputable def spread (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => M.initSpread
  | t + 1, ω =>
    Real.exp (-M.resilience t ω) * spread M X t ω +
      |X (t + 1) ω - X t ω| / M.depth (t + 1) ω

/-- Initial value of the half-spread process. -/
@[simp]
theorem spread_zero (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    spread M X 0 ω = M.initSpread := by
  rfl

/-- Recursive step of the half-spread process. -/
@[simp]
theorem spread_succ (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    spread M X (t + 1) ω =
      Real.exp (-M.resilience t ω) * spread M X t ω +
        |X (t + 1) ω - X t ω| / M.depth (t + 1) ω := by
  rfl

/-- Nonnegativity of the half-spread process for `t ≤ M.T`. -/
theorem spread_nonneg (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) {t : ℕ} (ht : t ≤ M.T)
    (ω : Ω) : 0 ≤ spread M X t ω := by
  induction t with
  | zero => exact M.initSpread_nonneg
  | succ k ih =>
    rw [spread_succ]
    refine add_nonneg (mul_nonneg (Real.exp_pos _).le (ih (Nat.le_of_succ_le ht))) ?_
    exact div_nonneg (abs_nonneg _) (M.depth_pos (k + 1) (Nat.le_add_left 1 k) ht ω).le

/-- Explicit sum representation of the half-spread process:
$\zeta^X_t = \rho_{0,t}\zeta_0 + \sum_{j=1}^t (\rho_{j,t}/\delta_j)|\Delta X_j|$. -/
theorem spread_eq_sum (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    spread M X t ω =
      discount M 0 t ω * M.initSpread +
        ∑ j ∈ Finset.Icc 1 t, (discount M j t ω / M.depth j ω) * |strategyIncrement X j ω| := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [spread_succ, ih, mul_add, ← mul_assoc, mul_comm (Real.exp (-M.resilience k ω)),
      discount_mul_exp_neg M (Nat.zero_le k), Finset.mul_sum]
    have h_sum :
        (∑ j ∈ Finset.Icc 1 k,
          Real.exp (-M.resilience k ω) *
            ((discount M j k ω / M.depth j ω) * |strategyIncrement X j ω|)) =
          ∑ j ∈ Finset.Icc 1 k,
            (discount M j (k + 1) ω / M.depth j ω) * |strategyIncrement X j ω| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h_mul : Real.exp (-M.resilience k ω) * (discount M j k ω / M.depth j ω) =
          discount M j (k + 1) ω / M.depth j ω := by
        rw [mul_div_assoc', mul_comm (Real.exp (-M.resilience k ω)),
          discount_mul_exp_neg M hj.2]
      rw [← mul_assoc, h_mul]
    rw [h_sum, add_assoc, Finset.sum_Icc_succ_top (by omega)]
    simp only [discount_self, one_div, strategyIncrement_succ]
    ring

/-- Measurability of `spread M X t` with respect to `ℱ t` for `t ≤ M.T` when `X` is
admissible. -/
theorem measurable_spread (M : TransientMarket P ℱ) {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht : t ≤ M.T) :
    Measurable[ℱ t] (spread M X t) := by
  have h_eq : spread M X t = fun ω ↦
      discount M 0 t ω * M.initSpread +
        ∑ j ∈ Finset.Icc 1 t,
          (discount M j t ω / M.depth j ω) * |strategyIncrement X j ω| := by
    ext ω
    exact spread_eq_sum M X t ω
  rw [h_eq]
  refine ((measurable_discount M ht).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
    |>.mul measurable_const).add ?_
  refine Finset.measurable_sum (Finset.Icc 1 t) fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjT : j ≤ M.T := hj.2.trans ht
  have h_disc : Measurable[ℱ t] (discount M j t) :=
    (measurable_discount M ht).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
  have h_depth : Measurable[ℱ t] (M.depth j) :=
    (M.depth_adapted j hj.1 hjT).mono (ℱ.mono hj.2) le_rfl
  have h_inc : Measurable[ℱ t] (strategyIncrement X j) :=
    (measurable_strategyIncrement hX hj.1 hjT).mono
      (ℱ.mono ((Nat.sub_le j 1).trans hj.2)) le_rfl
  exact (h_disc.div h_depth).mul (continuous_abs.measurable.comp h_inc)

/-- Cash account process $\xi^X_t$ defined recursively by $\xi^X_0 = 0$ and
$\xi^X_{t+1} = \xi^X_t - P_{t+1}(X_{t+1} - X_t) - \zeta^X_{t+1}|X_{t+1} - X_t|$. -/
noncomputable def cashAccount (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | t + 1, ω =>
    cashAccount M X t ω - M.price (t + 1) ω * (X (t + 1) ω - X t ω) -
      spread M X (t + 1) ω * |X (t + 1) ω - X t ω|

/-- Initial value of the cash account process. -/
@[simp]
theorem cashAccount_zero (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cashAccount M X 0 ω = 0 := by
  rfl

/-- Recursive step of the cash account process. -/
@[simp]
theorem cashAccount_succ (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    cashAccount M X (t + 1) ω =
      cashAccount M X t ω - M.price (t + 1) ω * (X (t + 1) ω - X t ω) -
        spread M X (t + 1) ω * |X (t + 1) ω - X t ω| := by
  rfl

/-- Step innovation functional $\kappa_{d+1}(\omega, v)$ for $v \in \mathbb{R}^{d+1}$
representing increments $(h_1, \ldots, h_{d+1})$. -/
noncomputable def innovation (M : TransientMarket P ℱ) (d : ℕ) (ω : Ω)
    (v : Fin (d + 1) → ℝ) : ℝ :=
  -M.price (d + 1) ω * v (Fin.last d) -
    |v (Fin.last d)| *
      (discount M 0 (d + 1) ω * M.initSpread +
        ∑ j : Fin (d + 1),
          (discount M ((j : ℕ) + 1) (d + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|)

/-- Definitional unfolding of `innovation`. -/
theorem innovation_def (M : TransientMarket P ℱ) (d : ℕ) (ω : Ω) (v : Fin (d + 1) → ℝ) :
    innovation M d ω v =
      -M.price (d + 1) ω * v (Fin.last d) -
        |v (Fin.last d)| *
          (discount M 0 (d + 1) ω * M.initSpread +
            ∑ j : Fin (d + 1),
              (discount M ((j : ℕ) + 1) (d + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|) := by
  rfl

/-- Evaluation of `innovation M d ω` on `Fin.snoc j h`. -/
theorem innovation_snoc (M : TransientMarket P ℱ) (d : ℕ) (ω : Ω) (j : Fin d → ℝ) (h : ℝ) :
    innovation M d ω (Fin.snoc j h) =
      -M.price (d + 1) ω * h -
        |h| *
          (discount M 0 (d + 1) ω * M.initSpread +
            (∑ i : Fin d,
              (discount M ((i : ℕ) + 1) (d + 1) ω / M.depth ((i : ℕ) + 1) ω) * |j i|) +
            |h| / M.depth (d + 1) ω) := by
  simp only [innovation_def, Fin.snoc_last, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.snoc_castSucc, Fin.val_last, discount_self, one_div, inv_mul_eq_div, add_assoc]

/-- No-trade action `h = 0` yields zero innovation. -/
@[simp]
theorem innovation_snoc_zero (M : TransientMarket P ℱ) (d : ℕ) (ω : Ω) (j : Fin d → ℝ) :
    innovation M d ω (Fin.snoc j 0) = 0 := by
  simp [innovation_snoc]

/-- Continuity of `innovation M d ω` in the increment vector `v : Fin (d + 1) → ℝ`. -/
theorem continuous_innovation (M : TransientMarket P ℱ) (d : ℕ) (ω : Ω) :
    Continuous (innovation M d ω) := by
  have h_eq : innovation M d ω = fun v ↦
      -M.price (d + 1) ω * v (Fin.last d) -
        |v (Fin.last d)| *
          (discount M 0 (d + 1) ω * M.initSpread +
            ∑ j : Fin (d + 1),
              (discount M ((j : ℕ) + 1) (d + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|) := by
    ext v
    exact innovation_def M d ω v
  rw [h_eq]
  fun_prop

/-- Measurability of `fun ω ↦ innovation M d ω v` with respect to `ℱ (d + 1)` for `d < M.T`. -/
theorem measurable_innovation (M : TransientMarket P ℱ) {d : ℕ} (hd : d < M.T)
    (v : Fin (d + 1) → ℝ) :
    Measurable[ℱ (d + 1)] (fun ω ↦ innovation M d ω v) := by
  have hd1 : d + 1 ≤ M.T := hd
  have h_eq : (fun ω ↦ innovation M d ω v) = fun ω ↦
      -M.price (d + 1) ω * v (Fin.last d) -
        |v (Fin.last d)| *
          (discount M 0 (d + 1) ω * M.initSpread +
            ∑ j : Fin (d + 1),
              (discount M ((j : ℕ) + 1) (d + 1) ω / M.depth ((j : ℕ) + 1) ω) * |v j|) := by
    ext ω
    exact innovation_def M d ω v
  rw [h_eq]
  refine ((M.price_adapted (d + 1) hd1).neg.mul measurable_const).sub ?_
  refine measurable_const.mul ?_
  refine (((measurable_discount M hd1).mono (ℱ.mono (Nat.sub_le (d + 1) 1)) le_rfl).mul
    measurable_const).add ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hj_le : (j : ℕ) + 1 ≤ d + 1 := j.isLt
  have h_disc : Measurable[ℱ (d + 1)] (discount M ((j : ℕ) + 1) (d + 1)) :=
    (measurable_discount M hd1).mono (ℱ.mono (Nat.sub_le (d + 1) 1)) le_rfl
  have h_depth : Measurable[ℱ (d + 1)] (M.depth ((j : ℕ) + 1)) :=
    (M.depth_adapted ((j : ℕ) + 1) (Nat.le_add_left 1 _) (hj_le.trans hd1)).mono
      (ℱ.mono hj_le) le_rfl
  exact (h_disc.div h_depth).mul measurable_const

/-- Ambient measurability of `fun ω ↦ innovation M d ω v` for `d < M.T`. -/
theorem measurable_innovation_ambient (M : TransientMarket P ℱ) {d : ℕ} (hd : d < M.T)
    (v : Fin (d + 1) → ℝ) : Measurable (fun ω ↦ innovation M d ω v) :=
  (measurable_innovation M hd v).mono (ℱ.le (d + 1)) le_rfl

/-- Concavity of the innovation `h ↦ innovation M d ω (Fin.snoc j h)` in the current action `h`
for fixed past increments `j` when `d < M.T`. -/
theorem concaveOn_innovation_snoc (M : TransientMarket P ℱ) {d : ℕ} (hd : d < M.T) (ω : Ω)
    (j : Fin d → ℝ) :
    ConcaveOn ℝ Set.univ (fun h : ℝ ↦ innovation M d ω (Fin.snoc j h)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [innovation_snoc, smul_eq_mul]
  set p := M.price (d + 1) ω
  set c := discount M 0 (d + 1) ω * M.initSpread +
    ∑ i : Fin d, (discount M ((i : ℕ) + 1) (d + 1) ω / M.depth ((i : ℕ) + 1) ω) * |j i|
  set q := M.depth (d + 1) ω
  have hc : 0 ≤ c := by
    refine add_nonneg (mul_nonneg (discount_nonneg M 0 (d + 1) ω) M.initSpread_nonneg) ?_
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (abs_nonneg _)
    have hiT : (i : ℕ) + 1 ≤ M.T := (Nat.succ_le_succ i.isLt.le).trans hd
    exact div_nonneg (discount_nonneg M _ _ ω)
      (M.depth_pos ((i : ℕ) + 1) (Nat.le_add_left 1 _) hiT ω).le
  have hq : 0 < q := M.depth_pos (d + 1) (Nat.le_add_left 1 d) hd ω
  have h_abs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h_sq_num : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have h_diff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have h1 : (1 : ℝ) = a + b := hab.symm
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        _ = a * 1 * x ^ 2 + b * 1 * y ^ 2 - (a * x + b * y) ^ 2 := by ring
        _ = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by rw [← h1]
        _ = a * b * (x - y) ^ 2 := by ring
    have h_nn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  have h_abs_sq : |a * x + b * y| * |a * x + b * y| ≤ a * (|x| * |x|) + b * (|y| * |y|) := by
    simpa only [← sq, sq_abs] using h_sq_num
  have h_c_term : |a * x + b * y| * c ≤ a * (|x| * c) + b * (|y| * c) := by
    calc |a * x + b * y| * c ≤ (a * |x| + b * |y|) * c := mul_le_mul_of_nonneg_right h_abs hc
    _ = a * (|x| * c) + b * (|y| * c) := by ring
  have h_q_term : |a * x + b * y| * (|a * x + b * y| / q) ≤
      a * (|x| * (|x| / q)) + b * (|y| * (|y| / q)) := by
    have h_lhs : |a * x + b * y| * (|a * x + b * y| / q) =
        (|a * x + b * y| * |a * x + b * y|) / q := by ring
    have h_rhs : a * (|x| * (|x| / q)) + b * (|y| * (|y| / q)) =
        (a * (|x| * |x|) + b * (|y| * |y|)) / q := by ring
    rw [h_lhs, h_rhs]
    exact div_le_div_of_nonneg_right h_abs_sq hq.le
  have h_lin : -p * (a * x + b * y) = a * (-p * x) + b * (-p * y) := by ring
  calc a * (-p * x - |x| * (c + |x| / q)) + b * (-p * y - |y| * (c + |y| / q))
    _ = (a * (-p * x) + b * (-p * y)) - (a * (|x| * c) + b * (|y| * c)) -
          (a * (|x| * (|x| / q)) + b * (|y| * (|y| / q))) := by ring
    _ ≤ -p * (a * x + b * y) - |a * x + b * y| * c -
          |a * x + b * y| * (|a * x + b * y| / q) := by linarith
    _ = -p * (a * x + b * y) - |a * x + b * y| * (c + |a * x + b * y| / q) := by ring

/-- One-step cash-account increment equals `innovation`. -/
theorem cashAccount_succ_eq_add_innovation (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    cashAccount M X (k + 1) ω =
      cashAccount M X k ω +
        innovation M k ω (fun j : Fin (k + 1) ↦ strategyIncrement X ((j : ℕ) + 1) ω) := by
  rw [cashAccount_succ, spread_eq_sum, innovation_def]
  have h_last : strategyIncrement X ((Fin.last k : ℕ) + 1) ω = X (k + 1) ω - X k ω := by
    simp
  have h_sum :
      (∑ j : Fin (k + 1),
        (discount M ((j : ℕ) + 1) (k + 1) ω / M.depth ((j : ℕ) + 1) ω) *
          |strategyIncrement X ((j : ℕ) + 1) ω|) =
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (discount M j (k + 1) ω / M.depth j ω) * |strategyIncrement X j ω| := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.add_comm 1 (j : ℕ)]
  rw [h_last, h_sum]
  ring

/-- Cash account $\xi^X_t$ expressed as the sum of step innovations $\kappa_1, \ldots,
\kappa_t$. -/
theorem cashAccount_eq_sum_innovation (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (t : ℕ)
    (ω : Ω) :
    cashAccount M X t ω =
      ∑ k ∈ Finset.range t,
        innovation M k ω (fun j : Fin (k + 1) ↦ strategyIncrement X ((j : ℕ) + 1) ω) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cashAccount_succ_eq_add_innovation, ih, Finset.sum_range_succ]

/-- The zero strategy incurs zero cash-account change at every time `t`. -/
@[simp]
theorem cashAccount_zero_strategy (M : TransientMarket P ℱ) (t : ℕ) (ω : Ω) :
    cashAccount M 0 t ω = 0 := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp [cashAccount_succ, ih]

/-- Explicit double-sum formula for the cash account process $\xi^X_t$ (`\eqref{expli}`). -/
theorem cashAccount_eq_explicit (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    cashAccount M X t ω =
      -(∑ k ∈ Finset.Icc 1 t, M.price k ω * strategyIncrement X k ω) -
        ∑ k ∈ Finset.Icc 1 t,
          |strategyIncrement X k ω| *
            (discount M 0 k ω * M.initSpread +
              ∑ j ∈ Finset.Icc 1 k,
                (discount M j k ω / M.depth j ω) * |strategyIncrement X j ω|) := by
  rw [cashAccount_eq_sum_innovation]
  have h_inn : ∀ k : ℕ,
      innovation M k ω (fun j : Fin (k + 1) ↦ strategyIncrement X ((j : ℕ) + 1) ω) =
        -(M.price (k + 1) ω * strategyIncrement X (k + 1) ω) -
          |strategyIncrement X (k + 1) ω| *
            (discount M 0 (k + 1) ω * M.initSpread +
              ∑ j ∈ Finset.Icc 1 (k + 1),
                (discount M j (k + 1) ω / M.depth j ω) * |strategyIncrement X j ω|) := by
    intro k
    rw [innovation_def]
    have h_last :
        strategyIncrement X ((Fin.last k : ℕ) + 1) ω = strategyIncrement X (k + 1) ω := rfl
    have h_sum :
        (∑ j : Fin (k + 1),
          (discount M ((j : ℕ) + 1) (k + 1) ω / M.depth ((j : ℕ) + 1) ω) *
            |strategyIncrement X ((j : ℕ) + 1) ω|) =
          ∑ j ∈ Finset.Icc 1 (k + 1),
            (discount M j (k + 1) ω / M.depth j ω) * |strategyIncrement X j ω| := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.add_comm 1 (j : ℕ)]
    rw [h_last, h_sum]
    ring
  simp_rw [h_inn, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h_shift (f : ℕ → ℝ) :
      (∑ k ∈ Finset.range t, f (k + 1)) = ∑ k ∈ Finset.Icc 1 t, f k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm 1 k]
  have h1 := h_shift fun k ↦ M.price k ω * strategyIncrement X k ω
  have h2 := h_shift fun k ↦ |strategyIncrement X k ω| *
    (discount M 0 k ω * M.initSpread +
      ∑ j ∈ Finset.Icc 1 k, (discount M j k ω / M.depth j ω) * |strategyIncrement X j ω|)
  rw [h1, h2]

/-- Explicit double-sum formula for terminal wealth $\xi^X_T$ (`\eqref{expli}`). -/
theorem cashAccount_terminal_eq_explicit (M : TransientMarket P ℱ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cashAccount M X M.T ω =
      -(∑ t ∈ Finset.Icc 1 M.T, M.price t ω * strategyIncrement X t ω) -
        ∑ t ∈ Finset.Icc 1 M.T,
          |strategyIncrement X t ω| *
            (discount M 0 t ω * M.initSpread +
              ∑ j ∈ Finset.Icc 1 t,
                (discount M j t ω / M.depth j ω) * |strategyIncrement X j ω|) :=
  cashAccount_eq_explicit M X M.T ω

/-- Measurability of `cashAccount M X t` with respect to `ℱ t` for `t ≤ M.T` when `X` is
admissible. -/
theorem measurable_cashAccount (M : TransientMarket P ℱ) {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht : t ≤ M.T) :
    Measurable[ℱ t] (cashAccount M X t) := by
  induction t with
  | zero =>
    have h_eq : cashAccount M X 0 = fun _ ↦ 0 := by
      ext ω
      exact cashAccount_zero M X ω
    rw [h_eq]
    exact measurable_const
  | succ k ih =>
    have hk : k ≤ M.T := Nat.le_of_succ_le ht
    have h_eq : cashAccount M X (k + 1) = fun ω ↦
        cashAccount M X k ω - M.price (k + 1) ω * (X (k + 1) ω - X k ω) -
          spread M X (k + 1) ω * |X (k + 1) ω - X k ω| := by
      ext ω
      exact cashAccount_succ M X k ω
    rw [h_eq]
    have h_ca_k : Measurable[ℱ (k + 1)] (cashAccount M X k) :=
      (ih hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have h_diff : Measurable[ℱ (k + 1)] (fun ω ↦ X (k + 1) ω - X k ω) := by
      have h_inc : (fun ω ↦ X (k + 1) ω - X k ω) = strategyIncrement X (k + 1) := by
        ext ω
        exact (strategyIncrement_succ X k ω).symm
      rw [h_inc]
      exact (measurable_strategyIncrement hX (Nat.le_add_left 1 k) ht).mono
        (ℱ.mono (Nat.sub_le (k + 1) 1)) le_rfl
    exact (h_ca_k.sub ((M.price_adapted (k + 1) ht).mul h_diff)).sub
      ((measurable_spread M hX ht).mul (continuous_abs.measurable.comp h_diff))

/-- Ambient measurability of `cashAccount M X t` for `t ≤ M.T` when `X` is admissible. -/
theorem measurable_cashAccount_ambient (M : TransientMarket P ℱ) {X : ℕ → Ω → ℝ}
    (hX : IsAdmissibleStrategy M X) {t : ℕ} (ht : t ≤ M.T) :
    Measurable (cashAccount M X t) :=
  (measurable_cashAccount M hX ht).mono (ℱ.le t) le_rfl

/-- Action-independent quadratic market bound $\lambda_t(\omega, h) = -P_t(\omega) h -
h^2 / \delta_t(\omega)$. -/
noncomputable def lambdaBound (M : TransientMarket P ℱ) (t : ℕ) (ω : Ω) (h : ℝ) : ℝ :=
  -M.price t ω * h - h ^ 2 / M.depth t ω

/-- Definitional unfolding of `lambdaBound`. -/
theorem lambdaBound_def (M : TransientMarket P ℱ) (t : ℕ) (ω : Ω) (h : ℝ) :
    lambdaBound M t ω h = -M.price t ω * h - h ^ 2 / M.depth t ω := by
  rfl

/-- Market bound vanishes at action `h = 0`. -/
@[simp]
theorem lambdaBound_zero (M : TransientMarket P ℱ) (t : ℕ) (ω : Ω) :
    lambdaBound M t ω 0 = 0 := by
  simp [lambdaBound_def]

/-- Measurability of `fun ω ↦ lambdaBound M t ω h` with respect to `ℱ t` for `1 ≤ t ≤ M.T`. -/
theorem measurable_lambdaBound (M : TransientMarket P ℱ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T)
    (h : ℝ) : Measurable[ℱ t] (fun ω ↦ lambdaBound M t ω h) := by
  have h_eq : (fun ω ↦ lambdaBound M t ω h) =
      fun ω ↦ -M.price t ω * h - h ^ 2 / M.depth t ω := by
    ext ω
    exact lambdaBound_def M t ω h
  rw [h_eq]
  exact ((M.price_adapted t ht2).neg.mul measurable_const).sub
    (measurable_const.div (M.depth_adapted t ht1 ht2))

/-- First inequality of `\eqref{lambda}`: $\kappa_{d+1}(\omega, (j, h)) \le
\lambda_{d+1}(\omega, h)$ for `d < M.T`. -/
theorem innovation_le_lambda (M : TransientMarket P ℱ) {d : ℕ} (hd : d < M.T) (ω : Ω)
    (j : Fin d → ℝ) (h : ℝ) :
    innovation M d ω (Fin.snoc j h) ≤ lambdaBound M (d + 1) ω h := by
  rw [innovation_snoc, lambdaBound_def]
  have h_rest_nonneg : 0 ≤ discount M 0 (d + 1) ω * M.initSpread +
      ∑ i : Fin d,
        (discount M ((i : ℕ) + 1) (d + 1) ω / M.depth ((i : ℕ) + 1) ω) * |j i| := by
    refine add_nonneg (mul_nonneg (discount_nonneg M 0 (d + 1) ω) M.initSpread_nonneg) ?_
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (abs_nonneg _)
    have hiT : (i : ℕ) + 1 ≤ M.T := (Nat.succ_le_succ i.isLt.le).trans hd
    exact div_nonneg (discount_nonneg M _ _ ω)
      (M.depth_pos ((i : ℕ) + 1) (Nat.le_add_left 1 _) hiT ω).le
  have h_mul_nonneg : 0 ≤ |h| * (discount M 0 (d + 1) ω * M.initSpread +
      ∑ i : Fin d,
        (discount M ((i : ℕ) + 1) (d + 1) ω / M.depth ((i : ℕ) + 1) ω) * |j i|) :=
    mul_nonneg (abs_nonneg h) h_rest_nonneg
  have h_sq : |h| * (|h| / M.depth (d + 1) ω) = h ^ 2 / M.depth (d + 1) ω := by
    rw [← mul_div_assoc, ← sq, sq_abs]
  linarith

/-- Second inequality of `\eqref{lambda}`: $\lambda_t(\omega, h) \le
P_t(\omega)^2 \delta_t(\omega) / 4$ for `1 ≤ t ≤ M.T`. -/
theorem lambdaBound_le_max (M : TransientMarket P ℱ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T)
    (ω : Ω) (h : ℝ) :
    lambdaBound M t ω h ≤ (M.price t ω) ^ 2 * M.depth t ω / 4 := by
  rw [lambdaBound_def]
  have hδ : 0 < M.depth t ω := M.depth_pos t ht1 ht2 ω
  have h_sq : 0 ≤ (2 * h + M.price t ω * M.depth t ω) ^ 2 / (4 * M.depth t ω) := by
    positivity
  have h_id : (M.price t ω) ^ 2 * M.depth t ω / 4 - (-M.price t ω * h - h ^ 2 / M.depth t ω) =
      (2 * h + M.price t ω * M.depth t ω) ^ 2 / (4 * M.depth t ω) := by
    field_simp
    ring
  linarith

/-- Quadratic splitting bound for `\eqref{lambda}`: when `1 ≤ t ≤ M.T` and `(n : ℝ) ≤ |h|`,
$\lambda_t(\omega, h) \le P_t(\omega)^2 \delta_t(\omega) / 2 - n^2 / (2 \delta_t(\omega))$. -/
theorem lambdaBound_le_quad_split (M : TransientMarket P ℱ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ M.T)
    (ω : Ω) {n : ℕ} {h : ℝ} (hnh : (n : ℝ) ≤ |h|) :
    lambdaBound M t ω h ≤
      (M.price t ω) ^ 2 * M.depth t ω / 2 - (n : ℝ) ^ 2 / (2 * M.depth t ω) := by
  rw [lambdaBound_def]
  have hδ : 0 < M.depth t ω := M.depth_pos t ht1 ht2 ω
  have h_half_sq : 0 ≤ (h + M.price t ω * M.depth t ω) ^ 2 / (2 * M.depth t ω) := by
    positivity
  have h_half_id :
      (M.price t ω) ^ 2 * M.depth t ω / 2 - (-M.price t ω * h - h ^ 2 / (2 * M.depth t ω)) =
        (h + M.price t ω * M.depth t ω) ^ 2 / (2 * M.depth t ω) := by
    field_simp
    ring
  have h_first : -M.price t ω * h - h ^ 2 / (2 * M.depth t ω) ≤
      (M.price t ω) ^ 2 * M.depth t ω / 2 := by
    linarith
  have hn_sq : (n : ℝ) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs h]
    exact sq_le_sq' (by linarith [abs_nonneg h, Nat.cast_nonneg (α := ℝ) n]) hnh
  have h_second : (n : ℝ) ^ 2 / (2 * M.depth t ω) ≤ h ^ 2 / (2 * M.depth t ω) :=
    div_le_div_of_nonneg_right hn_sq (by positivity)
  have h_split : h ^ 2 / M.depth t ω = h ^ 2 / (2 * M.depth t ω) + h ^ 2 / (2 * M.depth t ω) := by
    ring
  linarith

end Dynamics

/-! ### 4. Extended Utility Expectation and Market Assumptions -/

section UtilityAndAssumptions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Extended-real utility expectation `∫⁺ Y⁺ - ∫⁻ Y⁻` taking values in `EReal`, preventing
Mathlib's zero-default Bochner integral from masking `-∞` expected utility. -/
noncomputable def expectedUtility (P : Measure Ω) (Y : Ω → ℝ) : EReal :=
  ((∫ ω, max (Y ω) 0 ∂P : ℝ) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂P).toEReal)

/-- Definitional unfolding of `expectedUtility`. -/
theorem expectedUtility_def (P : Measure Ω) (Y : Ω → ℝ) :
    expectedUtility P Y =
      ((∫ ω, max (Y ω) 0 ∂P : ℝ) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂P).toEReal) := by
  rfl

/-- Almost-everywhere invariance of `expectedUtility`. -/
theorem expectedUtility_congr_ae {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} (h : Y₁ =ᵐ[P] Y₂) :
    expectedUtility P Y₁ = expectedUtility P Y₂ := by
  rw [expectedUtility_def, expectedUtility_def]
  have h_pos : (fun ω ↦ max (Y₁ ω) 0) =ᵐ[P] fun ω ↦ max (Y₂ ω) 0 :=
    h.mono fun ω hω ↦ by simp [hω]
  have h_neg : (fun ω ↦ ENNReal.ofReal (max (-Y₁ ω) 0)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (max (-Y₂ ω) 0) :=
    h.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae h_pos, lintegral_congr_ae h_neg]

/-- When `Y` is `P`-integrable, `expectedUtility P Y` equals the Bochner integral coerced to
`EReal`. -/
theorem expectedUtility_eq_integral {P : Measure Ω} {Y : Ω → ℝ} (hY : Integrable Y P) :
    expectedUtility P Y = ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  rw [expectedUtility_def]
  have h_pos : Integrable (fun ω ↦ max (Y ω) 0) P := hY.pos_part
  have h_neg : Integrable (fun ω ↦ max (-Y ω) 0) P := hY.neg_part
  have h_lint : ∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂P =
      ENNReal.ofReal (∫ ω, max (-Y ω) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal h_neg
      (Eventually.of_forall fun ω ↦ le_max_right _ _)).symm
  have h_int_neg_nn : 0 ≤ ∫ ω, max (-Y ω) 0 ∂P :=
    integral_nonneg fun ω ↦ le_max_right _ _
  have h_toEReal : ((∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂P).toEReal) =
      ((∫ ω, max (-Y ω) 0 ∂P : ℝ) : EReal) := by
    rw [h_lint, EReal.coe_ennreal_ofReal, max_eq_left h_int_neg_nn]
  have h_split : (fun ω ↦ max (Y ω) 0 - max (-Y ω) 0) = Y := by
    ext ω
    rcases le_total (Y ω) 0 with hω | hω
    · simp [max_eq_right hω, max_eq_left (neg_nonneg.mpr hω)]
    · simp [max_eq_left hω, max_eq_right (neg_nonpos.mpr hω)]
  rw [h_toEReal, ← EReal.coe_sub, ← integral_sub h_pos h_neg, h_split]

private lemma integrable_posPart_of_le_const [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) {C : ℝ} (hC : ∀ᵐ ω ∂P, Y ω ≤ C) :
    Integrable (fun ω ↦ max (Y ω) 0) P := by
  refine integrable_of_le_of_le (hY.max measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ le_max_right (Y ω) 0) ?_ (integrable_zero Ω ℝ P)
    (integrable_const (max C 0))
  exact hC.mono fun ω hω ↦ max_le_max_right 0 hω

/-- On a finite measure space, a measurable upper-bounded random variable that is not integrable
has `expectedUtility P Y = ⊥`. -/
theorem expectedUtility_eq_bot [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, Y ω ≤ C) (hn : ¬Integrable Y P) :
    expectedUtility P Y = ⊥ := by
  have h_pos : Integrable (fun ω ↦ max (Y ω) 0) P := integrable_posPart_of_le_const hY hC
  have h_lint_top : ∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂P = ⊤ := by
    by_contra hne
    have h_neg : Integrable (fun ω ↦ max (-Y ω) 0) P :=
      (lintegral_ofReal_ne_top_iff_integrable
        (hY.neg.max measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ le_max_right _ _)).1 hne
    have h_split : (fun ω ↦ max (Y ω) 0 - max (-Y ω) 0) = Y := by
      ext ω
      rcases le_total (Y ω) 0 with hω | hω
      · simp [max_eq_right hω, max_eq_left (neg_nonneg.mpr hω)]
      · simp [max_eq_left hω, max_eq_right (neg_nonpos.mpr hω)]
    exact hn (h_split ▸ h_pos.sub h_neg)
  rw [expectedUtility_def, h_lint_top, EReal.coe_ennreal_top, EReal.sub_top]

/-- On a finite measure space, an upper-bounded measurable random variable satisfies
`⊥ < expectedUtility P Y` if and only if it is integrable. -/
theorem expectedUtility_gt_bot_iff_integrable [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, Y ω ≤ C) :
    ⊥ < expectedUtility P Y ↔ Integrable Y P := by
  constructor
  · intro hgt
    by_contra hn
    rw [expectedUtility_eq_bot hY hC hn] at hgt
    exact lt_irrefl _ hgt
  · intro hInt
    rw [expectedUtility_eq_integral hInt]
    exact EReal.bot_lt_coe _

/-- Almost-everywhere monotonicity of `expectedUtility` for measurable random variables bounded
above a.e. on a finite measure space. -/
theorem expectedUtility_mono_ae [IsFiniteMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) {C : ℝ} (hC : ∀ᵐ ω ∂P, Y₂ ω ≤ C)
    (hle : Y₁ ≤ᵐ[P] Y₂) :
    expectedUtility P Y₁ ≤ expectedUtility P Y₂ := by
  have hC₁ : ∀ᵐ ω ∂P, Y₁ ω ≤ C := by
    filter_upwards [hle, hC] with ω h₁ h₂
    exact h₁.trans h₂
  have h_pos₁ : Integrable (fun ω ↦ max (Y₁ ω) 0) P := integrable_posPart_of_le_const hY₁ hC₁
  have h_pos₂ : Integrable (fun ω ↦ max (Y₂ ω) 0) P := integrable_posPart_of_le_const hY₂ hC
  have h_pos_le : ∫ ω, max (Y₁ ω) 0 ∂P ≤ ∫ ω, max (Y₂ ω) 0 ∂P := by
    refine integral_mono_ae h_pos₁ h_pos₂ ?_
    exact hle.mono fun ω hω ↦ max_le_max_right 0 hω
  have h_neg_le : ∫⁻ ω, ENNReal.ofReal (max (-Y₂ ω) 0) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (max (-Y₁ ω) 0) ∂P := by
    refine lintegral_mono_ae ?_
    exact hle.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (max_le_max_right 0 (neg_le_neg hω))
  rw [expectedUtility_def, expectedUtility_def]
  exact EReal.sub_le_sub (EReal.coe_le_coe h_pos_le)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_neg_le)

/-- On a probability space, a measurable random variable bounded above `P`-a.e. by `C` satisfies
`expectedUtility P Y ≤ C`. -/
theorem expectedUtility_le_coe [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, Y ω ≤ C) :
    expectedUtility P Y ≤ (C : EReal) := by
  by_cases hInt : Integrable Y P
  · rw [expectedUtility_eq_integral hInt, EReal.coe_le_coe_iff]
    have h_int_le : ∫ ω, Y ω ∂P ≤ ∫ _ : Ω, C ∂P :=
      integral_mono_ae hInt (integrable_const C) hC
    simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul] using h_int_le
  · rw [expectedUtility_eq_bot hY hC hInt]
    exact bot_le

/-- Admissible utility functions (`Assumption \ref{uint}` together with `\eqref{inti}`):
nondecreasing, continuous, tending to `-∞` at `-∞`, bounded from above, and satisfying
integrability of `u(x + y P_t + z P_T - B)` for all `1 ≤ t < M.T` and `x, y, z ∈ ℝ`. -/
def IsAdmissibleUtility (M : TransientMarket P ℱ) (u : ℝ → ℝ) : Prop :=
  Monotone u ∧ Continuous u ∧ Tendsto u atBot atBot ∧ BddAbove (Set.range u) ∧
    ∀ t, 1 ≤ t → t < M.T → ∀ x y z : ℝ,
      Integrable (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) P

/-- Unfolding characterization of `IsAdmissibleUtility`. -/
theorem isAdmissibleUtility_iff (M : TransientMarket P ℱ) (u : ℝ → ℝ) :
    IsAdmissibleUtility M u ↔
      Monotone u ∧ Continuous u ∧ Tendsto u atBot atBot ∧ BddAbove (Set.range u) ∧
        ∀ t, 1 ≤ t → t < M.T → ∀ x y z : ℝ,
          Integrable (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) P :=
  Iff.rfl

/-- An admissible utility function is nondecreasing. -/
theorem IsAdmissibleUtility.monotone {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) : Monotone u :=
  hu.1

/-- An admissible utility function is continuous. -/
theorem IsAdmissibleUtility.continuous {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) : Continuous u :=
  hu.2.1

/-- An admissible utility function tends to `-∞` as its argument tends to `-∞`. -/
theorem IsAdmissibleUtility.tendsto_atBot {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) : Tendsto u atBot atBot :=
  hu.2.2.1

/-- An admissible utility function is bounded from above. -/
theorem IsAdmissibleUtility.bddAbove {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) : BddAbove (Set.range u) :=
  hu.2.2.2.1

/-- An admissible utility function admits a nonnegative global upper bound `C ≥ 0`. -/
theorem IsAdmissibleUtility.exists_nonneg_upper_bound {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, u x ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hu.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  exact (hC₀ (Set.mem_range_self x)).trans (le_max_left _ _)

/-- Integrability property `\eqref{inti}` for an admissible utility function. -/
theorem IsAdmissibleUtility.integrable {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < M.T) (x y z : ℝ) :
    Integrable (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) P :=
  hu.2.2.2.2 t ht1 ht2 x y z

/-- Integrability of `u(x - B)` for any `x : ℝ` under `IsAdmissibleUtility`. -/
theorem IsAdmissibleUtility.integrable_const_sub {M : TransientMarket P ℱ} {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility M u) (x : ℝ) :
    Integrable (fun ω ↦ u (x - M.obligation ω)) P := by
  have h_int := hu.integrable (t := 1) le_rfl M.one_lt_T x 0 0
  simpa only [zero_mul, add_zero] using h_int

/-- Equivalent `EReal` lower bound `⊥ < expectedUtility` for `\eqref{inti}`. -/
theorem IsAdmissibleUtility.expectedUtility_gt_bot
    {M : TransientMarket P ℱ} {u : ℝ → ℝ} (hu : IsAdmissibleUtility M u)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < M.T) (x y z : ℝ) :
    ⊥ < expectedUtility P
      (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) := by
  rw [expectedUtility_eq_integral (hu.integrable ht1 ht2 x y z)]
  exact EReal.bot_lt_coe _

/-- Uniform positive lower bound on market depth (`Assumption \ref{deltacska}`): there exists
`δ > 0` such that `δ ≤ M.depth t ω` almost surely for every `1 ≤ t ≤ M.T`. -/
def HasDepthLowerBound (M : TransientMarket P ℱ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t, 1 ≤ t → t ≤ M.T → ∀ᵐ ω ∂P, δ ≤ M.depth t ω

/-- Unfolding characterization of `HasDepthLowerBound`. -/
theorem hasDepthLowerBound_iff (M : TransientMarket P ℱ) :
    HasDepthLowerBound M ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ t, 1 ≤ t → t ≤ M.T → ∀ᵐ ω ∂P, δ ≤ M.depth t ω :=
  Iff.rfl

/-- Simultaneous almost-sure uniform depth lower bound across all trading dates `1 ≤ t ≤ M.T`. -/
theorem HasDepthLowerBound.ae_forall {M : TransientMarket P ℱ} (hδ : HasDepthLowerBound M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂P, ∀ t, 1 ≤ t → t ≤ M.T → δ ≤ M.depth t ω := by
  obtain ⟨δ, hδ_pos, hδ_ae⟩ := hδ
  refine ⟨δ, hδ_pos, ?_⟩
  have h_fin : ∀ᵐ ω ∂P, ∀ t ∈ (Finset.Icc 1 M.T : Set ℕ), δ ≤ M.depth t ω :=
    (ae_ball_iff (Finset.Icc 1 M.T).countable_toSet).2 fun t ht ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at ht
      exact hδ_ae t ht.1 ht.2
  exact h_fin.mono fun ω hω t ht1 ht2 ↦ hω t (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ht1, ht2⟩))

private lemma concave_pointwise_midpoint {u : ℝ → ℝ} (hu_conc : ConcaveOn ℝ Set.univ u)
    (a b : ℝ) :
    (1 / 2 : ℝ) * u a + (1 / 2 : ℝ) * u b ≤ u ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  simpa only [smul_eq_mul] using hu_conc.2 (Set.mem_univ a) (Set.mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)

/-- Remark after `Assumption \ref{uint}`: midpoint expectation lower bound for concave utility
functions. -/
theorem concave_utility_midpoint_integral [IsFiniteMeasure P] (M : TransientMarket P ℱ)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_bdd : BddAbove (Set.range u))
    (hu_conc : ConcaveOn ℝ Set.univ u)
    (hu_int : ∀ t ∈ Finset.Icc 1 M.T, ∀ x y : ℝ,
      Integrable (fun ω ↦ u (x + y * M.price t ω - M.obligation ω)) P)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < M.T) (x y z : ℝ) :
    ((∫ ω, u (x + 2 * y * M.price t ω - M.obligation ω) ∂P +
        ∫ ω, u (x + 2 * z * M.price M.T ω - M.obligation ω) ∂P) / 2) ≤
      ∫ ω, u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω) ∂P := by
  have htT : t ≤ M.T := ht2.le
  have h1 : Integrable (fun ω ↦ u (x + 2 * y * M.price t ω - M.obligation ω)) P :=
    hu_int t (Finset.mem_Icc.mpr ⟨ht1, htT⟩) x (2 * y)
  have h2 : Integrable (fun ω ↦ u (x + 2 * z * M.price M.T ω - M.obligation ω)) P :=
    hu_int M.T (Finset.mem_Icc.mpr ⟨M.one_le_T, le_rfl⟩) x (2 * z)
  have h_mid : ∀ ω,
      (1 / 2 : ℝ) * u (x + 2 * y * M.price t ω - M.obligation ω) +
          (1 / 2 : ℝ) * u (x + 2 * z * M.price M.T ω - M.obligation ω) ≤
        u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω) := by
    intro ω
    have h_arg :
        (1 / 2 : ℝ) * (x + 2 * y * M.price t ω - M.obligation ω) +
            (1 / 2 : ℝ) * (x + 2 * z * M.price M.T ω - M.obligation ω) =
          x + y * M.price t ω + z * M.price M.T ω - M.obligation ω := by
      ring
    simpa only [h_arg] using concave_pointwise_midpoint hu_conc
      (x + 2 * y * M.price t ω - M.obligation ω)
      (x + 2 * z * M.price M.T ω - M.obligation ω)
  obtain ⟨C, hC⟩ := hu_bdd
  have h_meas :
      Measurable (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) :=
    hu_cont.measurable.comp
      (((measurable_const.add (measurable_const.mul (M.price_measurable htT))).add
        (measurable_const.mul (M.price_measurable le_rfl))).sub M.obligation_measurable_ambient)
  have h_int_mid : Integrable
      (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) P :=
    integrable_of_le_of_le h_meas.aestronglyMeasurable
      (Eventually.of_forall h_mid)
      (Eventually.of_forall fun ω ↦ hC (Set.mem_range_self _))
      ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ)))
      (integrable_const C)
  have h_int_mono :
      ∫ ω, ((1 / 2 : ℝ) * u (x + 2 * y * M.price t ω - M.obligation ω) +
          (1 / 2 : ℝ) * u (x + 2 * z * M.price M.T ω - M.obligation ω)) ∂P ≤
        ∫ ω, u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω) ∂P :=
    integral_mono ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))) h_int_mid h_mid
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul] at h_int_mono
  linarith

/-- Remark after `Assumption \ref{uint}`: a concave utility function satisfying the single-price
integrability condition for all `t ∈ {1, ..., T}` is admissible (`IsAdmissibleUtility M u`). -/
theorem isAdmissibleUtility_of_concave [IsFiniteMeasure P] (M : TransientMarket P ℱ)
    {u : ℝ → ℝ} (hu_mono : Monotone u) (hu_cont : Continuous u)
    (hu_bot : Tendsto u atBot atBot) (hu_bdd : BddAbove (Set.range u))
    (hu_conc : ConcaveOn ℝ Set.univ u)
    (hu_int : ∀ t ∈ Finset.Icc 1 M.T, ∀ x y : ℝ,
      Integrable (fun ω ↦ u (x + y * M.price t ω - M.obligation ω)) P) :
    IsAdmissibleUtility M u := by
  refine ⟨hu_mono, hu_cont, hu_bot, hu_bdd, fun t ht1 ht2 x y z ↦ ?_⟩
  have htT : t ≤ M.T := ht2.le
  have h1 : Integrable (fun ω ↦ u (x + 2 * y * M.price t ω - M.obligation ω)) P :=
    hu_int t (Finset.mem_Icc.mpr ⟨ht1, htT⟩) x (2 * y)
  have h2 : Integrable (fun ω ↦ u (x + 2 * z * M.price M.T ω - M.obligation ω)) P :=
    hu_int M.T (Finset.mem_Icc.mpr ⟨M.one_le_T, le_rfl⟩) x (2 * z)
  obtain ⟨C, hC⟩ := hu_bdd
  have h_meas :
      Measurable (fun ω ↦ u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)) :=
    hu_cont.measurable.comp
      (((measurable_const.add (measurable_const.mul (M.price_measurable htT))).add
        (measurable_const.mul (M.price_measurable le_rfl))).sub M.obligation_measurable_ambient)
  refine integrable_of_le_of_le h_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ hC (Set.mem_range_self _))
    ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ)))
    (integrable_const C)
  have h_arg :
      (1 / 2 : ℝ) * (x + 2 * y * M.price t ω - M.obligation ω) +
          (1 / 2 : ℝ) * (x + 2 * z * M.price M.T ω - M.obligation ω) =
        x + y * M.price t ω + z * M.price M.T ω - M.obligation ω := by
    ring
  change (1 / 2 : ℝ) * u (x + 2 * y * M.price t ω - M.obligation ω) +
      (1 / 2 : ℝ) * u (x + 2 * z * M.price M.T ω - M.obligation ω) ≤
    u (x + y * M.price t ω + z * M.price M.T ω - M.obligation ω)
  simpa only [h_arg] using concave_pointwise_midpoint hu_conc
    (x + 2 * y * M.price t ω - M.obligation ω)
    (x + 2 * z * M.price M.T ω - M.obligation ω)

end UtilityAndAssumptions

end Papers.arxiv_2511_12093
