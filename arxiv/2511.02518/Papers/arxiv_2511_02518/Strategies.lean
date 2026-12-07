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

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import PaperLib.Probability.PointProcess.HawkesCluster.OrderlyBridge
public import PaperLib.Probability.StochasticProcess.Optional.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Papers.arxiv_2511_02518.Defs

/-!
# Continuous-Time Filtered Strategies, Controlled Processes, and Value Functions

Formalization of Definition 2.2 (admissible continuous-time quoting and impulse hedging
strategies `γ ∈ 𝒜(p, s, q)`), the intervention counting processes `H_t^±`, the controlled option
and underlying inventory and cash processes `(I_t, Q_t, X_t)`, pre-jump underlying quotes and
dynamic bid-depth admissibility, the full performance criterion `J_γ` and value function `ṽ`, and
the intensity-drift reduced criterion and value function `v` from Paulin Aubert, Etienne Chevalier,
and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.3).

## Main declarations

- **Strategies & counting processes (Def. 2.2, Eq. 8)**: `stoppingCountingProcess`,
  `stoppingSumFrom`, `IsAdmissibleStrategy`, `preJumpBestBid`, `preJumpBestAsk`,
  `IsDynamicallyAdmissibleBidSizes`, plus truncation, non-negativity, monotonicity, and
  extraction helpers (`OptionUnderlyingStrategy` is defined in `Defs.lean`).
- **Controlled processes & objectives (§2.3)**: `optionInventoryInt`, `optionInventoryProcess`,
  `underlyingInventoryProcess`, `underlyingImpulseCash`, `processCountingIntegral`,
  `optionCashFlow`, `cashProcess`, `cashProcess_eq_add`, `controlledPathPayoff`,
  `controlledPathPayoff_eq_add`, `controlledObjective`, `reducedPathPayoff`, `reducedObjective`,
  `fullValueFun`, `reducedValueFun`.

## Source correspondence

- `\label{EQN:market_making_impulse_counting_process}` (`main.tex` Eq. 8):
  `stoppingCountingProcess`.
- `\label{EQN:market_maker_option_inventory_dynamics}`,
  `\label{EQN:market_maker_underlying_inventory_dynamics}`,
  `\label{EQN:market_maker_cash_dynamics}` (`main.tex` §2.3.1): `optionInventoryInt`,
  `optionInventoryProcess`, `underlyingInventoryProcess`, `preJumpBestBid`, `preJumpBestAsk`,
  `underlyingImpulseCash`, `processCountingIntegral`, `optionCashFlow`, `cashProcess`.
- `\label{DEF:admissible_strategies}` (`main.tex` Definition 2.2): `IsAdmissibleStrategy`,
  `IsDynamicallyAdmissibleBidSizes`.
- `\label{EQN:objective_function}`, `\label{EQN:market_making_value_function}` (`main.tex` §2.3.3):
  `controlledPathPayoff`, `controlledObjective`, `reducedPathPayoff`, `reducedObjective`,
  `fullValueFun`, `reducedValueFun`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### Admissible strategies and intervention counting processes (§2.3.1–§2.3.2) -/

section StrategiesAndCounting

/-- Counting process `H_t = ∑_{i ≥ 0} 1_{τ_i ≤ t}` associated with stopping-time sequence `τ`
(`\label{EQN:market_making_impulse_counting_process}`). -/
def stoppingCountingProcess {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' i : ℕ, if τ i ω ≤ (t : WithTop ℝ) then (1 : ℝ) else 0

/-- Function-level unfolding of `stoppingCountingProcess`. -/
theorem stoppingCountingProcess_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) :
    stoppingCountingProcess τ =
      fun (t : ℝ) ω ↦ ∑' i : ℕ, if τ i ω ≤ (t : WithTop ℝ) then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `stoppingCountingProcess`. -/
@[simp, grind =]
theorem stoppingCountingProcess_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (t : ℝ) (ω : Ω) :
    stoppingCountingProcess τ t ω =
      ∑' i : ℕ, if τ i ω ≤ (t : WithTop ℝ) then (1 : ℝ) else 0 := by rfl

/-- Non-negativity of `stoppingCountingProcess`. -/
theorem stoppingCountingProcess_nonneg {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ stoppingCountingProcess τ t ω := by
  rw [stoppingCountingProcess_apply]
  exact tsum_nonneg fun _ ↦ by split_ifs <;> norm_num

/-- When `τ i ω > t` for all `i ≥ M`, `stoppingCountingProcess τ t ω` reduces to a finite sum. -/
theorem stoppingCountingProcess_eq_sum_range_of_gt {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {t : ℝ} {ω : Ω} {M : ℕ} (hM : ∀ i ≥ M, (t : WithTop ℝ) < τ i ω) :
    stoppingCountingProcess τ t ω =
      ∑ i ∈ Finset.range M, if τ i ω ≤ (t : WithTop ℝ) then (1 : ℝ) else 0 := by
  rw [stoppingCountingProcess_apply]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hlt := hM i (Finset.mem_range.not.mp hi |> not_lt.mp)
  simp [hlt.not_ge]

/-- Monotonicity of `stoppingCountingProcess τ · ω` when `τ` does not accumulate in finite time. -/
theorem stoppingCountingProcess_mono_time {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < τ i ω)
    (ω : Ω) {s t : ℝ} (hst : s ≤ t) :
    stoppingCountingProcess τ s ω ≤ stoppingCountingProcess τ t ω := by
  obtain ⟨M, hM⟩ := hfin t ω
  have hMs : ∀ i ≥ M, (s : WithTop ℝ) < τ i ω := fun i hi ↦
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr hst) (hM i hi)
  rw [stoppingCountingProcess_eq_sum_range_of_gt hMs,
    stoppingCountingProcess_eq_sum_range_of_gt hM]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hs ht
  · exact le_rfl
  · exact absurd (hs.trans (WithTop.coe_le_coe.mpr hst)) ht
  · norm_num
  · exact le_rfl

/-- Zero initial count `H_0 = 0` when all intervention times satisfy `0 < τ i ω`. -/
theorem stoppingCountingProcess_zero_eq_zero_of_pos {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {ω : Ω} (hpos : ∀ i, (0 : WithTop ℝ) < τ i ω) :
    stoppingCountingProcess τ 0 ω = 0 := by
  rw [stoppingCountingProcess_eq_sum_range_of_gt (M := 0) (fun i _ ↦ by simpa using hpos i)]
  simp

/-- Finite-horizon impulse sum `∑_{i ≥ 0} 1_{t ≤ τ_i ≤ T} g_i(ω)` over `[t, T]`. -/
def stoppingSumFrom {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (g : ℕ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) : ℝ :=
  ∑' i : ℕ, if (t : WithTop ℝ) ≤ τ i ω ∧ τ i ω ≤ (T : WithTop ℝ) then g i ω else 0

/-- Function-level unfolding of `stoppingSumFrom`. -/
theorem stoppingSumFrom_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (g : ℕ → Ω → ℝ) :
    stoppingSumFrom τ g =
      fun (t T : ℝ) ω ↦ ∑' i : ℕ,
        if (t : WithTop ℝ) ≤ τ i ω ∧ τ i ω ≤ (T : WithTop ℝ) then g i ω else 0 := by rfl

/-- Pointwise evaluation of `stoppingSumFrom`. -/
@[simp, grind =]
theorem stoppingSumFrom_apply {Ω : Type*} (τ : ℕ → Ω → WithTop ℝ) (g : ℕ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) :
    stoppingSumFrom τ g t T ω =
      ∑' i : ℕ, if (t : WithTop ℝ) ≤ τ i ω ∧ τ i ω ≤ (T : WithTop ℝ) then g i ω else 0 := by
  rfl

/-- When `τ i ω > T` for all `i ≥ M`, `stoppingSumFrom τ g t T ω` reduces to a finite sum. -/
theorem stoppingSumFrom_eq_sum_range_of_gt {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {g : ℕ → Ω → ℝ} {t T : ℝ} {ω : Ω} {M : ℕ} (hM : ∀ i ≥ M, (T : WithTop ℝ) < τ i ω) :
    stoppingSumFrom τ g t T ω =
      ∑ i ∈ Finset.range M,
        if (t : WithTop ℝ) ≤ τ i ω ∧ τ i ω ≤ (T : WithTop ℝ) then g i ω else 0 := by
  rw [stoppingSumFrom_apply]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hlt := hM i (Finset.mem_range.not.mp hi |> not_lt.mp)
  simp [hlt.not_ge]

/-- Uniform bound on `stoppingSumFrom` when summands satisfy `g i ω ≤ B` (`0 ≤ B`). -/
theorem stoppingSumFrom_le_mul_counting {Ω : Type*} {τ : ℕ → Ω → WithTop ℝ}
    {g : ℕ → Ω → ℝ} (hfin : ∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < τ i ω)
    (t T : ℝ) {ω : Ω} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, 0 ≤ g i ω ∧ g i ω ≤ B) :
    stoppingSumFrom τ g t T ω ≤ B * stoppingCountingProcess τ T ω := by
  obtain ⟨M, hM⟩ := hfin T ω
  rw [stoppingSumFrom_eq_sum_range_of_gt hM, stoppingCountingProcess_eq_sum_range_of_gt hM,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hle : τ i ω ≤ (T : WithTop ℝ)
  · simp only [hle, and_true, ↓reduceIte, mul_one]
    split_ifs
    · exact (hg i).2
    · exact hB
  · simp [hle]

/-- Admissible strategy predicate `γ ∈ 𝒜(p, s, q)` (`\label{DEF:admissible_strategies}`,
`main.tex` lines 226, 395, 398–415): requires predictable quotes `0 ≤ β ≤ α`, strictly positive
(`0 < ν_i, 0 < τ_j`, matching `H_0^± = 0`) and strictly increasing finite stopping times (`ν_i < ⊤ →
ν_i < ν_{i+1}`, `τ_j < ⊤ → τ_j < τ_{j+1}`), non-accumulation in finite time, adapted sizes,
static depth/coverability bounds, and `L¹`/`L²` intervention counts `H_T^±`. -/
def IsAdmissibleStrategy {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) (fB fA : ℝ → ℝ) (T p s q : ℝ) (γ : OptionUnderlyingStrategy Ω) : Prop :=
  (filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.alpha (t : ℝ)) ∧
  (filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.beta (t : ℝ)) ∧
  (∀ t ≥ 0, ∀ ω, IsAdmissibleQuotePair (γ.beta t ω) (γ.alpha t ω)) ∧
  (∀ i, ∃ hν : IsStoppingTime ℱ (γ.sellTimes i),
    Measurable[hν.measurableSpace] (γ.sellSizes i)) ∧
  (∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
    Measurable[hτ.measurableSpace] (γ.buySizes j)) ∧
  (∀ i ω, (0 : WithTop ℝ) < γ.sellTimes i ω ∧ γ.sellTimes i ω ≤ γ.sellTimes (i + 1) ω ∧
    (γ.sellTimes i ω < ⊤ → γ.sellTimes i ω < γ.sellTimes (i + 1) ω)) ∧
  (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < γ.sellTimes i ω) ∧
  (∀ j ω, (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ γ.buyTimes (j + 1) ω ∧
    (γ.buyTimes j ω < ⊤ → γ.buyTimes j ω < γ.buyTimes (j + 1) ω)) ∧
  (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ j ≥ M, (u : WithTop ℝ) < γ.buyTimes j ω) ∧
  (∀ i ω, 0 ≤ γ.sellSizes i ω ∧ γ.sellSizes i ω ≤ cumLiquidityBid fB (bestBid p s) ∧
    -totalLiquidityAsk fA < q - γ.sellSizes i ω) ∧
  (∀ j ω, 0 ≤ γ.buySizes j ω ∧ γ.buySizes j ω ≤ totalLiquidityAsk fA) ∧
  Integrable (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) P ∧
  MemLp (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) 2 P ∧
  Integrable (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) P ∧
  MemLp (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) 2 P

/-- Definitional unfolding of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) (fB fA : ℝ → ℝ) (T p s q : ℝ) (γ : OptionUnderlyingStrategy Ω) :
    IsAdmissibleStrategy ℱ P fB fA T p s q γ =
      ((filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.alpha (t : ℝ)) ∧
      (filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.beta (t : ℝ)) ∧
      (∀ t ≥ 0, ∀ ω, IsAdmissibleQuotePair (γ.beta t ω) (γ.alpha t ω)) ∧
      (∀ i, ∃ hν : IsStoppingTime ℱ (γ.sellTimes i),
        Measurable[hν.measurableSpace] (γ.sellSizes i)) ∧
      (∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
        Measurable[hτ.measurableSpace] (γ.buySizes j)) ∧
      (∀ i ω, (0 : WithTop ℝ) < γ.sellTimes i ω ∧ γ.sellTimes i ω ≤ γ.sellTimes (i + 1) ω ∧
        (γ.sellTimes i ω < ⊤ → γ.sellTimes i ω < γ.sellTimes (i + 1) ω)) ∧
      (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < γ.sellTimes i ω) ∧
      (∀ j ω, (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ γ.buyTimes (j + 1) ω ∧
        (γ.buyTimes j ω < ⊤ → γ.buyTimes j ω < γ.buyTimes (j + 1) ω)) ∧
      (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ j ≥ M, (u : WithTop ℝ) < γ.buyTimes j ω) ∧
      (∀ i ω, 0 ≤ γ.sellSizes i ω ∧ γ.sellSizes i ω ≤ cumLiquidityBid fB (bestBid p s) ∧
        -totalLiquidityAsk fA < q - γ.sellSizes i ω) ∧
      (∀ j ω, 0 ≤ γ.buySizes j ω ∧ γ.buySizes j ω ≤ totalLiquidityAsk fA) ∧
      Integrable (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) P ∧
      MemLp (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) 2 P ∧
      Integrable (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) P ∧
      MemLp (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) 2 P) := by rfl

/-- Characterization of `IsAdmissibleStrategy`. -/
@[grind =]
theorem isAdmissibleStrategy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ}
    {P : Measure Ω} {fB fA : ℝ → ℝ} {T p s q : ℝ} {γ : OptionUnderlyingStrategy Ω} :
    IsAdmissibleStrategy ℱ P fB fA T p s q γ ↔
      (filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.alpha (t : ℝ)) ∧
      (filtrationNNReal ℱ).IsPredictable (fun t : ℝ≥0 ↦ γ.beta (t : ℝ)) ∧
      (∀ t ≥ 0, ∀ ω, IsAdmissibleQuotePair (γ.beta t ω) (γ.alpha t ω)) ∧
      (∀ i, ∃ hν : IsStoppingTime ℱ (γ.sellTimes i),
        Measurable[hν.measurableSpace] (γ.sellSizes i)) ∧
      (∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
        Measurable[hτ.measurableSpace] (γ.buySizes j)) ∧
      (∀ i ω, (0 : WithTop ℝ) < γ.sellTimes i ω ∧ γ.sellTimes i ω ≤ γ.sellTimes (i + 1) ω ∧
        (γ.sellTimes i ω < ⊤ → γ.sellTimes i ω < γ.sellTimes (i + 1) ω)) ∧
      (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ i ≥ M, (u : WithTop ℝ) < γ.sellTimes i ω) ∧
      (∀ j ω, (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ γ.buyTimes (j + 1) ω ∧
        (γ.buyTimes j ω < ⊤ → γ.buyTimes j ω < γ.buyTimes (j + 1) ω)) ∧
      (∀ (u : ℝ) ω, ∃ M : ℕ, ∀ j ≥ M, (u : WithTop ℝ) < γ.buyTimes j ω) ∧
      (∀ i ω, 0 ≤ γ.sellSizes i ω ∧ γ.sellSizes i ω ≤ cumLiquidityBid fB (bestBid p s) ∧
        -totalLiquidityAsk fA < q - γ.sellSizes i ω) ∧
      (∀ j ω, 0 ≤ γ.buySizes j ω ∧ γ.buySizes j ω ≤ totalLiquidityAsk fA) ∧
      Integrable (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) P ∧
      MemLp (fun ω ↦ stoppingCountingProcess γ.sellTimes T ω) 2 P ∧
      Integrable (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) P ∧
      MemLp (fun ω ↦ stoppingCountingProcess γ.buyTimes T ω) 2 P :=
  Iff.rfl

/-- Quote non-negativity and ordering extracted from `IsAdmissibleStrategy`. -/
theorem IsAdmissibleStrategy.quotes_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {fB fA : ℝ → ℝ} {T p s q : ℝ}
    {γ : OptionUnderlyingStrategy Ω} (hγ : IsAdmissibleStrategy ℱ P fB fA T p s q γ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : 0 ≤ γ.beta t ω ∧ 0 ≤ γ.alpha t ω :=
  let hp := (isAdmissibleStrategy_iff.mp hγ).2.2.1 t ht ω
  ⟨(isAdmissibleQuotePair_iff.mp hp).1, hp.ask_nonneg⟩

/-- Zero initial intervention counts `H_0^- = 0` and `H_0^+ = 0` extracted from
`IsAdmissibleStrategy` (`main.tex` line 226). -/
theorem IsAdmissibleStrategy.counting_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {fB fA : ℝ → ℝ} {T p s q : ℝ}
    {γ : OptionUnderlyingStrategy Ω} (hγ : IsAdmissibleStrategy ℱ P fB fA T p s q γ) (ω : Ω) :
    stoppingCountingProcess γ.sellTimes 0 ω = 0 ∧
      stoppingCountingProcess γ.buyTimes 0 ω = 0 := by
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨_, _, _, _, _, hs, _, hb, _⟩
  exact ⟨stoppingCountingProcess_zero_eq_zero_of_pos fun i ↦ (hs i ω).1,
    stoppingCountingProcess_zero_eq_zero_of_pos fun j ↦ (hb j ω).1⟩

/-- Pre-jump best bid price `B_{t^-} = P_{t^-} - S_{t^-} / 2` evaluated via strict left limits
(`Function.leftLim`) (`main.tex` line 381, 438). -/
def preJumpBestBid {Ω : Type*} (P S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  bestBid (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t)

/-- Function-level unfolding of `preJumpBestBid`. -/
theorem preJumpBestBid_def {Ω : Type*} (P S : ℝ → Ω → ℝ) :
    preJumpBestBid P S = fun t ω ↦
      bestBid (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t) := by
  rfl

/-- Pointwise evaluation of `preJumpBestBid`. -/
@[simp, grind =]
theorem preJumpBestBid_apply {Ω : Type*} (P S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    preJumpBestBid P S t ω =
      bestBid (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t) := by
  rfl

/-- Pre-jump best ask price `A_{t^-} = P_{t^-} + S_{t^-} / 2` evaluated via strict left limits
(`Function.leftLim`) (`main.tex` line 382). -/
def preJumpBestAsk {Ω : Type*} (P S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  bestAsk (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t)

/-- Function-level unfolding of `preJumpBestAsk`. -/
theorem preJumpBestAsk_def {Ω : Type*} (P S : ℝ → Ω → ℝ) :
    preJumpBestAsk P S = fun t ω ↦
      bestAsk (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t) := by
  rfl

/-- Pointwise evaluation of `preJumpBestAsk`. -/
@[simp, grind =]
theorem preJumpBestAsk_apply {Ω : Type*} (P S : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    preJumpBestAsk P S t ω =
      bestAsk (Function.leftLim (fun u ↦ P u ω) t) (Function.leftLim (fun u ↦ S u ω) t) := by
  rfl

/-- At any continuity point on `Iic t` of `P · ω` and `S · ω`, `preJumpBestBid` coincides with
`bestBid (P t ω) (S t ω)`. -/
theorem preJumpBestBid_eq_of_continuousWithinAt {Ω : Type*} {P S : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hP : ContinuousWithinAt (fun u ↦ P u ω) (Iic t) t)
    (hS : ContinuousWithinAt (fun u ↦ S u ω) (Iic t) t) :
    preJumpBestBid P S t ω = bestBid (P t ω) (S t ω) := by
  rw [preJumpBestBid_apply, hP.leftLim_eq, hS.leftLim_eq]

/-- At any continuity point on `Iic t` of `P · ω` and `S · ω`, `preJumpBestAsk` coincides with
`bestAsk (P t ω) (S t ω)`. -/
theorem preJumpBestAsk_eq_of_continuousWithinAt {Ω : Type*} {P S : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hP : ContinuousWithinAt (fun u ↦ P u ω) (Iic t) t)
    (hS : ContinuousWithinAt (fun u ↦ S u ω) (Iic t) t) :
    preJumpBestAsk P S t ω = bestAsk (P t ω) (S t ω) := by
  rw [preJumpBestAsk_apply, hP.leftLim_eq, hS.leftLim_eq]

/-- Dynamic pathwise bid-depth admissibility (`main.tex` lines 438–442): every active sell
intervention on `[t, T]` respects the available pre-trade bid liquidity
`ξ_k^- ≤ Φ_B(B_{ν_k^-})`. -/
def IsDynamicallyAdmissibleBidSizes {Ω : Type*} (fB : ℝ → ℝ) (P S : ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) : Prop :=
  ∀ k ω, (t : WithTop ℝ) ≤ γ.sellTimes k ω → γ.sellTimes k ω ≤ (T : WithTop ℝ) →
    γ.sellSizes k ω ≤ cumLiquidityBid fB (preJumpBestBid P S (γ.sellTimes k ω).untopA ω)

/-- Definitional unfolding of `IsDynamicallyAdmissibleBidSizes`. -/
theorem isDynamicallyAdmissibleBidSizes_def {Ω : Type*} (fB : ℝ → ℝ) (P S : ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) :
    IsDynamicallyAdmissibleBidSizes fB P S γ t T =
      (∀ k ω, (t : WithTop ℝ) ≤ γ.sellTimes k ω → γ.sellTimes k ω ≤ (T : WithTop ℝ) →
        γ.sellSizes k ω ≤ cumLiquidityBid fB (preJumpBestBid P S (γ.sellTimes k ω).untopA ω)) := by
  rfl

/-- Characterization of `IsDynamicallyAdmissibleBidSizes`. -/
@[simp, grind =]
theorem isDynamicallyAdmissibleBidSizes_iff {Ω : Type*} {fB : ℝ → ℝ} {P S : ℝ → Ω → ℝ}
    {γ : OptionUnderlyingStrategy Ω} {t T : ℝ} :
    IsDynamicallyAdmissibleBidSizes fB P S γ t T ↔
      ∀ k ω, (t : WithTop ℝ) ≤ γ.sellTimes k ω → γ.sellTimes k ω ≤ (T : WithTop ℝ) →
        γ.sellSizes k ω ≤ cumLiquidityBid fB (preJumpBestBid P S (γ.sellTimes k ω).untopA ω) :=
  Iff.rfl

end StrategiesAndCounting

/-! ### Continuous-time controlled processes and optimization objectives (§2.3.1, §2.3.3) -/

section ControlledProcesses

/-- Integer-valued option inventory `I_u = i + ⌊N_u^b - N_t^b⌋ - ⌊N_u^a - N_t^a⌋` over `[t, u]`. -/
def optionInventoryInt {Ω : Type*} (i : ℤ) (Nb Na : ℝ → Ω → ℝ) (t u : ℝ) (ω : Ω) : ℤ :=
  i + ⌊Nb u ω - Nb t ω⌋ - ⌊Na u ω - Na t ω⌋

/-- Pointwise evaluation of `optionInventoryInt`. -/
@[simp, grind =]
theorem optionInventoryInt_apply {Ω : Type*} (i : ℤ) (Nb Na : ℝ → Ω → ℝ) (t u : ℝ) (ω : Ω) :
    optionInventoryInt i Nb Na t u ω = i + ⌊Nb u ω - Nb t ω⌋ - ⌊Na u ω - Na t ω⌋ := by rfl

/-- Continuous-time real-valued option inventory process `I_u = i + (N_u^b - N_t^b) -
(N_u^a - N_t^a)` over `[t, u]` (`\label{EQN:market_maker_option_inventory_dynamics}`). -/
def optionInventoryProcess {Ω : Type*} (i : ℤ) (Nb Na : ℝ → Ω → ℝ) (t u : ℝ) (ω : Ω) : ℝ :=
  optionInventoryAt i (Nb u ω - Nb t ω) (Na u ω - Na t ω)

/-- Pointwise evaluation of `optionInventoryProcess`. -/
@[simp, grind =]
theorem optionInventoryProcess_apply {Ω : Type*} (i : ℤ) (Nb Na : ℝ → Ω → ℝ) (t u : ℝ)
    (ω : Ω) :
    optionInventoryProcess i Nb Na t u ω =
      (i : ℝ) + (Nb u ω - Nb t ω) - (Na u ω - Na t ω) := by
  change optionInventoryAt i (Nb u ω - Nb t ω) (Na u ω - Na t ω) = _
  rw [optionInventoryAt_apply]

/-- When `Nb` and `Na` have integer increments on `[t, u]`, `(optionInventoryInt ... : ℝ)`
agrees with `optionInventoryProcess`. -/
theorem optionInventoryInt_coe_eq {Ω : Type*} (i : ℤ) {Nb Na : ℝ → Ω → ℝ} {t u : ℝ} {ω : Ω}
    {nb na : ℤ} (hnb : Nb u ω - Nb t ω = (nb : ℝ)) (hna : Na u ω - Na t ω = (na : ℝ)) :
    (optionInventoryInt i Nb Na t u ω : ℝ) = optionInventoryProcess i Nb Na t u ω := by
  simp only [optionInventoryInt_apply, optionInventoryProcess_apply, hnb, hna, Int.floor_intCast,
    Int.cast_sub, Int.cast_add]

/-- Continuous-time underlying inventory process `Q_u` generated on `[t, u]` from initial
position `q` by impulse trades `γ` (`\label{EQN:market_maker_underlying_inventory_dynamics}`). -/
def underlyingInventoryProcess {Ω : Type*} (q : ℝ) (γ : OptionUnderlyingStrategy Ω)
    (t u : ℝ) (ω : Ω) : ℝ :=
  q - stoppingSumFrom γ.sellTimes γ.sellSizes t u ω +
    stoppingSumFrom γ.buyTimes γ.buySizes t u ω

/-- Pointwise evaluation of `underlyingInventoryProcess`. -/
@[simp, grind =]
theorem underlyingInventoryProcess_apply {Ω : Type*} (q : ℝ) (γ : OptionUnderlyingStrategy Ω)
    (t u : ℝ) (ω : Ω) :
    underlyingInventoryProcess q γ t u ω =
      q - stoppingSumFrom γ.sellTimes γ.sellSizes t u ω +
        stoppingSumFrom γ.buyTimes γ.buySizes t u ω := by rfl

/-- Continuous-time underlying cash contribution on `[t, T]` from sell and buy impulses of `γ`,
executed against pre-jump best quotes `preJumpBestBid` and `preJumpBestAsk`
(`\label{EQN:market_maker_cash_dynamics}`, `main.tex` Eqs. 13–14). -/
def underlyingImpulseCash {Ω : Type*} (fB fA : ℝ → ℝ) (c : ℝ) (P S : ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) : ℝ :=
  stoppingSumFrom γ.sellTimes
    (fun k ω' ↦ execRevenueBid fB (preJumpBestBid P S (γ.sellTimes k ω').untopA ω')
      (γ.sellSizes k ω') - c) t T ω +
  stoppingSumFrom γ.buyTimes
    (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk P S (γ.buyTimes j ω').untopA ω')
      (γ.buySizes j ω') - c) t T ω

/-- Pointwise evaluation of `underlyingImpulseCash`. -/
@[simp, grind =]
theorem underlyingImpulseCash_apply {Ω : Type*} (fB fA : ℝ → ℝ) (c : ℝ) (P S : ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    underlyingImpulseCash fB fA c P S γ t T ω =
      stoppingSumFrom γ.sellTimes
        (fun k ω' ↦ execRevenueBid fB (preJumpBestBid P S (γ.sellTimes k ω').untopA ω')
          (γ.sellSizes k ω') - c) t T ω +
      stoppingSumFrom γ.buyTimes
        (fun j ω' ↦ -execCostAsk fA (preJumpBestAsk P S (γ.buyTimes j ω').untopA ω')
          (γ.buySizes j ω') - c) t T ω := by rfl

/-- Pathwise Lebesgue–Stieltjes integral `∫_{(t, T]} H_u dN_u(ω) = ∑_{t < τ_j(ω) ≤ T} H_{τ_j(ω)}(ω)`
of a stochastic process `H : ℝ → Ω → ℝ` against the jump epochs `τ` of an orderly counting process
(`main.tex` line 380). -/
def processCountingIntegral {Ω : Type*} (H : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    ℝ :=
  ∑' j : ℕ, if t < τ j ω ∧ τ j ω ≤ T then H (τ j ω) ω else 0

/-- Function-level unfolding of `processCountingIntegral`. -/
theorem processCountingIntegral_def {Ω : Type*} (H : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (t T : ℝ) :
    processCountingIntegral H τ t T =
      fun ω ↦ ∑' j : ℕ, if t < τ j ω ∧ τ j ω ≤ T then H (τ j ω) ω else 0 := by rfl

/-- Pointwise evaluation of `processCountingIntegral`. -/
@[simp, grind =]
theorem processCountingIntegral_apply {Ω : Type*} (H : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) :
    processCountingIntegral H τ t T ω =
      ∑' j : ℕ, if t < τ j ω ∧ τ j ω ≤ T then H (τ j ω) ω else 0 := by rfl

/-- When `τ` is orderly (`∀ j ≥ M, T < τ j ω`), `processCountingIntegral H τ t T ω` reduces to
a finite sum over `Finset.range M`. -/
theorem processCountingIntegral_eq_sum_range_of_gt {Ω : Type*} (H : ℝ → Ω → ℝ)
    {τ : ℕ → Ω → ℝ} {t T : ℝ} {ω : Ω} {M : ℕ} (hM : ∀ j ≥ M, T < τ j ω) :
    processCountingIntegral H τ t T ω =
      ∑ j ∈ Finset.range M, if t < τ j ω ∧ τ j ω ≤ T then H (τ j ω) ω else 0 := by
  rw [processCountingIntegral_apply]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hlt := hM j (not_lt.mp (Finset.mem_range.not.mp hj))
  simp [hlt.not_ge]

/-- Non-negativity of `processCountingIntegral` for non-negative processes `H`. -/
theorem processCountingIntegral_nonneg {Ω : Type*} {H : ℝ → Ω → ℝ} (τ : ℕ → Ω → ℝ)
    {t T : ℝ} {ω : Ω} (hH : ∀ u, t < u → u ≤ T → 0 ≤ H u ω) :
    0 ≤ processCountingIntegral H τ t T ω := by
  rw [processCountingIntegral_apply]
  exact tsum_nonneg fun j ↦ by
    split_ifs with h
    · exact hH _ h.1 h.2
    · exact le_rfl

/-- Pathwise option-market cash contribution `∫_{(t, T]} α_u dN_u^a - ∫_{(t, T]} β_u dN_u^b`
determined by option quotes `(α, β)` and option jump-time sequences `(τb, τa)`
(`\label{EQN:market_maker_cash_dynamics}`, `main.tex` line 380). -/
def optionCashFlow {Ω : Type*} (α β : ℝ → Ω → ℝ) (τb τa : ℕ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) : ℝ :=
  processCountingIntegral α τa t T ω - processCountingIntegral β τb t T ω

/-- Function-level unfolding of `optionCashFlow`. -/
theorem optionCashFlow_def {Ω : Type*} (α β : ℝ → Ω → ℝ) (τb τa : ℕ → Ω → ℝ) (t T : ℝ) :
    optionCashFlow α β τb τa t T =
      fun ω ↦ processCountingIntegral α τa t T ω - processCountingIntegral β τb t T ω := by rfl

/-- Pointwise evaluation of `optionCashFlow`. -/
@[simp, grind =]
theorem optionCashFlow_apply {Ω : Type*} (α β : ℝ → Ω → ℝ) (τb τa : ℕ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) :
    optionCashFlow α β τb τa t T ω =
      processCountingIntegral α τa t T ω - processCountingIntegral β τb t T ω := by rfl

/-- Continuous-time terminal cash balance `X_T` from initial cash `x`, option cash flow
`optionCashFlow γ.alpha γ.beta τb τa t T`, and underlying impulse cash
(`\label{EQN:market_maker_cash_dynamics}`). -/
def cashProcess {Ω : Type*} (fB fA : ℝ → ℝ) (x c : ℝ) (τb τa : ℕ → Ω → ℝ)
    (P S : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) : ℝ :=
  x + optionCashFlow γ.alpha γ.beta τb τa t T ω + underlyingImpulseCash fB fA c P S γ t T ω

/-- Pointwise evaluation of `cashProcess`. -/
@[simp, grind =]
theorem cashProcess_apply {Ω : Type*} (fB fA : ℝ → ℝ) (x c : ℝ) (τb τa : ℕ → Ω → ℝ)
    (P S : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    cashProcess fB fA x c τb τa P S γ t T ω =
      x + optionCashFlow γ.alpha γ.beta τb τa t T ω +
        underlyingImpulseCash fB fA c P S γ t T ω := by rfl

/-- Cash-additivity of `cashProcess`: `X_T^(x) = x + X_T^(0)`. -/
theorem cashProcess_eq_add {Ω : Type*} (fB fA : ℝ → ℝ) (x c : ℝ) (τb τa : ℕ → Ω → ℝ)
    (P S : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    cashProcess fB fA x c τb τa P S γ t T ω =
      x + cashProcess fB fA 0 c τb τa P S γ t T ω := by
  simp only [cashProcess_apply]; ring

/-- Pathwise objective payoff before taking expectations (`\label{EQN:objective_function}`). -/
def controlledPathPayoff {Ω : Type*} (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : ℕ → Ω → ℝ) (P S : ℝ → Ω → ℝ) (E : ℝ → Ω → MarketState)
    (Nb Na : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) : ℝ :=
  cashProcess fB fA x c τb τa P S γ t T ω +
    liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i Nb Na t T ω) (P T ω) (S T ω) -
    ∫ u in Ioc t T, (g u (underlyingInventoryProcess q γ t u ω)
      (optionInventoryInt i Nb Na t u ω) (E u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i Nb Na t u ω) (E u ω))

/-- Pointwise evaluation of `controlledPathPayoff`. -/
@[simp, grind =]
theorem controlledPathPayoff_apply {Ω : Type*} (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : ℕ → Ω → ℝ) (P S : ℝ → Ω → ℝ) (E : ℝ → Ω → MarketState)
    (Nb Na : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    controlledPathPayoff fB fA φ g h x c q i τb τa P S E Nb Na γ t T ω =
      cashProcess fB fA x c τb τa P S γ t T ω +
        liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
          (optionInventoryInt i Nb Na t T ω) (P T ω) (S T ω) -
        ∫ u in Ioc t T, (g u (underlyingInventoryProcess q γ t u ω)
          (optionInventoryInt i Nb Na t u ω) (E u ω) +
          h u (underlyingInventoryProcess q γ t u ω)
            (optionInventoryInt i Nb Na t u ω) (E u ω)) := by rfl

/-- Additive separation of `x` in `controlledPathPayoff`. -/
theorem controlledPathPayoff_eq_add {Ω : Type*} (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : ℕ → Ω → ℝ) (P S : ℝ → Ω → ℝ) (E : ℝ → Ω → MarketState)
    (Nb Na : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    controlledPathPayoff fB fA φ g h x c q i τb τa P S E Nb Na γ t T ω =
      x + controlledPathPayoff fB fA φ g h 0 c q i τb τa P S E Nb Na γ t T ω := by
  rw [controlledPathPayoff_apply, controlledPathPayoff_apply, cashProcess_eq_add]; ring

/-- Controlled objective `J_γ(t, x, q, i, e) = 𝔼[controlledPathPayoff]`
(`\label{EQN:objective_function}`). -/
def controlledObjective {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) : ℝ :=
  ∫ ω, controlledPathPayoff fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ) (E γ) (Nb γ) (Na γ)
    γ t T ω ∂μ

/-- Pointwise evaluation of `controlledObjective`. -/
@[simp, grind =]
theorem controlledObjective_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fB fA φ : ℝ → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) :
    controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
      ∫ ω, controlledPathPayoff fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ) (E γ)
        (Nb γ) (Na γ) γ t T ω ∂μ := by rfl

/-- Intensity-drift pathwise objective payoff appearing in Proposition 2.1
(`\label{EQN:market_making_value_function}`). -/
def reducedPathPayoff {Ω : Type*} (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c q : ℝ) (i : ℤ) (P S : ℝ → Ω → ℝ) (E : ℝ → Ω → MarketState)
    (Nb Na : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) : ℝ :=
  (∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
      γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))) +
    underlyingImpulseCash fB fA c P S γ t T ω +
    liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i Nb Na t T ω) (P T ω) (S T ω) -
    ∫ u in Ioc t T, (g u (underlyingInventoryProcess q γ t u ω)
      (optionInventoryInt i Nb Na t u ω) (E u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i Nb Na t u ω) (E u ω))

/-- Pointwise evaluation of `reducedPathPayoff`. -/
@[simp, grind =]
theorem reducedPathPayoff_apply {Ω : Type*} (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c q : ℝ) (i : ℤ) (P S : ℝ → Ω → ℝ) (E : ℝ → Ω → MarketState)
    (Nb Na : ℝ → Ω → ℝ) (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) (ω : Ω) :
    reducedPathPayoff fB fA φ lamB lamA g h c q i P S E Nb Na γ t T ω =
      (∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E u ω) -
          γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E u ω))) +
        underlyingImpulseCash fB fA c P S γ t T ω +
        liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
          (optionInventoryInt i Nb Na t T ω) (P T ω) (S T ω) -
        ∫ u in Ioc t T, (g u (underlyingInventoryProcess q γ t u ω)
          (optionInventoryInt i Nb Na t u ω) (E u ω) +
          h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i Nb Na t u ω)
            (E u ω)) := by rfl

/-- Expected reduced objective for strategy `γ` (`\label{EQN:market_making_value_function}`). -/
def reducedObjective {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c q : ℝ) (i : ℤ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) : ℝ :=
  ∫ ω, reducedPathPayoff fB fA φ lamB lamA g h c q i (P γ) (S γ) (E γ) (Nb γ) (Na γ)
    γ t T ω ∂μ

/-- Pointwise evaluation of `reducedObjective`. -/
@[simp, grind =]
theorem reducedObjective_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (c q : ℝ) (i : ℤ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ) :
    reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T =
      ∫ ω, reducedPathPayoff fB fA φ lamB lamA g h c q i (P γ) (S γ) (E γ) (Nb γ) (Na γ)
        γ t T ω ∂μ := by rfl

/-- Full value function `ṽ(t, x, q, i, e) = sup_{γ ∈ 𝒜'} J_γ(t, x, q, i, e)`
(`main.tex` line 509). -/
def fullValueFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) (t T : ℝ) : ℝ :=
  sSup ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T) '' 𝒜)

/-- Pointwise evaluation of `fullValueFun`. -/
@[simp, grind =]
theorem fullValueFun_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c : ℝ) (q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) (t T : ℝ) :
    fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T =
      sSup ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i
        τb τa P S E Nb Na γ t T) '' 𝒜) := by rfl

/-- Reduced value function `v(t, q, i, e)` (`\label{EQN:market_making_value_function}`). -/
def reducedValueFun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c q : ℝ) (i : ℤ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) (t T : ℝ) : ℝ :=
  sSup ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T) '' 𝒜)

/-- Pointwise evaluation of `reducedValueFun`. -/
@[simp, grind =]
theorem reducedValueFun_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fB fA φ : ℝ → ℝ)
    (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ)
    (c q : ℝ) (i : ℤ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) (t T : ℝ) :
    reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T =
      sSup ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i
        P S E Nb Na γ t T) '' 𝒜) := by rfl

end ControlledProcesses

end Papers.arxiv_2511_02518
