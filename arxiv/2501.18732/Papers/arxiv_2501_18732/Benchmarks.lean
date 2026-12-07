module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dongwei Zhao, Stefanos Delikaraoglou, Vladimir Dvorkin, Alberto J. Lamadrid L., and Audun
   Botterud, "Optimizing Bidding Curves for Renewable Energy in Two-Settlement Electricity
   Markets", arXiv:2501.18732 (v2), https://arxiv.org/abs/2501.18732, DOI:
   10.1109/PMAPS70385.2026.11762301. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_18732.SingleSegmentEquiv

import Mathlib.Tactic.Linarith

/-!
# Market Coordination Benchmarks: Myopic and Stochastic Dispatch (`arXiv:2501.18732v2`, Sec. 5.3)

Formalizes the two benchmark market-clearing formulations from Section 5.3 of Zhao,
Delikaraoglou, Dvorkin, Lamadrid L., and Botterud (`arXiv:2501.18732v2`) and proves the universal
system-cost ordering `S^{StD} ≤ S^{BiD} ≤ S^{MyD}`:

1. **Myopic Dispatch (`MyD`, Section 5.3)**: each VRE producer submits a single-segment bidding
   curve whose quantity equals the expected real-time VRE forecast
   `W_{k,t} = \mathbb{E}_{\omega \in \Omega}[\widetilde{W}_{k,t,\omega}]` (`expectedVreForecast`),
   with either zero bidding price (`IsMyDFeasible`, `mydCostSet`, `mydOptVal`, `IsMyDOptimal`) or a
   given nonnegative bidding price (`IsMyDFeasibleWithPrice`, `mydCostSetWithPrice`,
   `mydOptValWithPrice`).
2. **Stochastic Dispatch (`StD`, Section 5.3)**: ideal two-stage stochastic co-optimization
   jointly choosing the day-ahead schedule `\Phi^{DA}` (subject to physical VRE capacities) and
   scenario-contingent real-time re-dispatch `\Phi_\omega^{RT}` without the deterministic
   lower-level market-clearing constraint (`IsStDFeasible`, `stdCostSet`, `stdOptVal`,
   `IsStDOptimal`).
3. **Boundedness below under physical market parameters (`bddBelow_stdCostSet`)**: under
   `M.IsPhysical` (in particular `0 ≤ C_i^D ≤ C_i^U` and `0 ≤ \widetilde{W}_{k,t,\omega} ≤
   \overline{W}_k`), the expected system cost is uniformly bounded below across all `StD`-feasible
   schedules, guaranteeing `BddBelow` for `stdCostSet`, `bidCostSet`, `bidQCostSet`,
   `fixedPriceBidCostSet`, `zeroSegBidCostSet`, and `mydCostSet`.
4. **Benchmark system-cost ordering (`stdOptVal_le_bidOptVal_le_mydOptVal`)**:
   `S^{StD} ≤ S^{BiD} ≤ S^{MyD}` (and `S^{BiD} ≤ S^{MyD}(C^W)` for any nonnegative bidding price).

## Main declarations

- `Papers.arxiv_2501_18732.expectedVreForecast`,
  `Papers.arxiv_2501_18732.expectedVreForecast_nonneg`,
  `Papers.arxiv_2501_18732.expectedVreForecast_le_capacity`.
- `Papers.arxiv_2501_18732.IsMyDFeasibleWithPrice`,
  `Papers.arxiv_2501_18732.mydCostSetWithPrice`,
  `Papers.arxiv_2501_18732.mydOptValWithPrice`, `Papers.arxiv_2501_18732.IsMyDFeasible`,
  `Papers.arxiv_2501_18732.mydCostSet`, `Papers.arxiv_2501_18732.mydOptVal`,
  `Papers.arxiv_2501_18732.IsMyDOptimal`.
- `Papers.arxiv_2501_18732.IsStDFeasible`,
  `Papers.arxiv_2501_18732.isStDFeasible_iff_exists_qty`,
  `Papers.arxiv_2501_18732.stdCostSet`, `Papers.arxiv_2501_18732.stdOptVal`,
  `Papers.arxiv_2501_18732.IsStDOptimal`, `Papers.arxiv_2501_18732.stdOptVal_eq_single`.
- `Papers.arxiv_2501_18732.bddBelow_stdCostSet`, `Papers.arxiv_2501_18732.bddBelow_bidCostSet`,
  `Papers.arxiv_2501_18732.bddBelow_bidQCostSet`,
  `Papers.arxiv_2501_18732.bddBelow_fixedPriceBidCostSet`,
  `Papers.arxiv_2501_18732.bddBelow_zeroSegBidCostSet`,
  `Papers.arxiv_2501_18732.bddBelow_mydCostSet`.
- `Papers.arxiv_2501_18732.stdOptVal_le_bidOptVal`,
  `Papers.arxiv_2501_18732.bidOptVal_le_mydOptValWithPrice`,
  `Papers.arxiv_2501_18732.bidOptVal_le_mydOptVal`,
  `Papers.arxiv_2501_18732.stdOptVal_le_bidOptVal_le_mydOptVal`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 5.3, Benchmark [1] (*Myopic dispatch (MyD)*): `expectedVreForecast`,
    `IsMyDFeasibleWithPrice`, `IsMyDFeasible`, `mydCostSet`, `mydOptVal`, `IsMyDOptimal`.
  - Section 5.3, Benchmark [2] (*Stochastic dispatch (StD)*): `IsStDFeasible`, `stdCostSet`,
    `stdOptVal`, `IsStDOptimal`.
  - Section 5.3 inequality `S^{MyD} ≥ S^{BiD} ≥ S^{StD}`: `stdOptVal_le_bidOptVal`,
    `bidOptVal_le_mydOptVal`, `stdOptVal_le_bidOptVal_le_mydOptVal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Optimization

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. Myopic Dispatch Benchmark (MyD) -/

section MyopicDispatch

/-- Expected real-time VRE generation forecast
`\mathbb{E}_{\omega \in \Omega}[\widetilde{W}_{k,t,\omega}]` for unit `k` at period `t`. -/
def expectedVreForecast [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (k : Vre) (t : Fin T) : ℝ :=
  scenarioExpectation M.prob (M.rtVre k t)

/-- Definitional equality for `expectedVreForecast`. -/
lemma expectedVreForecast_def [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (k : Vre) (t : Fin T) :
    expectedVreForecast M k t = scenarioExpectation M.prob (M.rtVre k t) := rfl

@[simp, grind =]
lemma expectedVreForecast_apply [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (k : Vre) (t : Fin T) :
    expectedVreForecast M k t = ∑ ω : Scenario, M.prob ω * M.rtVre k t ω := rfl

/-- Under physical market assumptions, the expected VRE forecast is nonnegative. -/
theorem expectedVreForecast_nonneg [Fintype Scenario]
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    (k : Vre) (t : Fin T) :
    0 ≤ expectedVreForecast M k t := by
  rw [TwoSettlementMarket.isPhysical_iff] at hPhys
  rw [expectedVreForecast_apply]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hPhys.2.2.2.2.2.2.2.2.nonneg ω)
    (hPhys.2.2.2.2.2.2.1 k t ω).1

/-- Under physical market assumptions, the expected VRE forecast does not exceed the installed
VRE capacity `\overline{W}_k`. -/
theorem expectedVreForecast_le_capacity [Fintype Scenario]
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    (k : Vre) (t : Fin T) :
    expectedVreForecast M k t ≤ (M.vre k).capacity := by
  rw [TwoSettlementMarket.isPhysical_iff] at hPhys
  rw [expectedVreForecast_apply]
  calc
    ∑ ω : Scenario, M.prob ω * M.rtVre k t ω
        ≤ ∑ ω : Scenario, M.prob ω * (M.vre k).capacity :=
      Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hPhys.2.2.2.2.2.2.1 k t ω).2 (hPhys.2.2.2.2.2.2.2.2.nonneg ω)
    _ = (∑ ω : Scenario, M.prob ω) * (M.vre k).capacity := (Finset.sum_mul _ _ _).symm
    _ = (M.vre k).capacity := by rw [hPhys.2.2.2.2.2.2.2.2.sum_eq_one, one_mul]

section MyDFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line] [Fintype Scenario]

/-- Feasibility for Myopic Dispatch (`MyD`) with given single-segment bidding prices `price`: each
VRE producer offers `W_{k,t} = \mathbb{E}_\omega[\widetilde{W}_{k,t,\omega}]` at price `price`,
`da` clears the day-ahead market optimally, and `rt ω` is real-time feasible for every `ω`. -/
def IsMyDFeasibleWithPrice (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsDayAheadOptimal M price (fun k t _ ↦ expectedVreForecast M k t) da ∧
    ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)

/-- Definitional equality for `IsMyDFeasibleWithPrice`. -/
lemma isMyDFeasibleWithPrice_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDFeasibleWithPrice M price da rt =
      (IsDayAheadOptimal M price (fun k t _ ↦ expectedVreForecast M k t) da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := rfl

@[simp, grind =]
lemma isMyDFeasibleWithPrice_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDFeasibleWithPrice M price da rt ↔
      IsDayAheadOptimal M price (fun k t _ ↦ expectedVreForecast M k t) da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

/-- Conventional Myopic Dispatch (`MyD`) feasibility with zero VRE bidding price and expected
forecast quantity `W_{k,t} = \mathbb{E}_\omega[\widetilde{W}_{k,t,\omega}]`. -/
def IsMyDFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsMyDFeasibleWithPrice M 0 da rt

/-- Definitional equality for `IsMyDFeasible`. -/
lemma isMyDFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDFeasible M da rt = IsMyDFeasibleWithPrice M 0 da rt := rfl

@[simp, grind =]
lemma isMyDFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDFeasible M da rt ↔
      IsDayAheadOptimal M 0 (fun k t _ ↦ expectedVreForecast M k t) da ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

/-- Under physical market assumptions, every `MyD`-feasible pair `(da, rt)` is `BiD-q`-feasible
with VRE bid quantity `expectedVreForecast M`. -/
theorem isMyDFeasible_to_biDQ {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    (hPhys : M.IsPhysical) {da : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsMyDFeasible M da rt) :
    IsBiDQFeasible M (expectedVreForecast M) da rt := by
  rw [isMyDFeasible_iff] at hFeas
  rw [isBiDQFeasible_iff]
  exact ⟨expectedVreForecast_nonneg hPhys, expectedVreForecast_le_capacity hPhys, hFeas.1, hFeas.2⟩

/-- Under physical market assumptions, every fixed-price `MyD`-feasible pair `(da, rt)` is
fixed-price `BiD`-feasible for the expected-forecast single-segment offer. -/
theorem isMyDFeasibleWithPrice_to_fixedPriceBiD
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    {price : Vre → Fin T → Fin 1 → ℝ} {da : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsMyDFeasibleWithPrice M price da rt) :
    IsFixedPriceBiDFeasible M price (fun k t _ ↦ expectedVreForecast M k t) da rt := by
  rw [isMyDFeasibleWithPrice_iff] at hFeas
  rw [isFixedPriceBiDFeasible_iff]
  exact ⟨fun k t _ ↦ expectedVreForecast_nonneg hPhys k t,
    fun k t ↦ by simpa using expectedVreForecast_le_capacity hPhys k t,
    hFeas.1, hFeas.2⟩

end MyDFeas

section MyDOpt

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Set of achievable expected system costs under `MyD` with given single-segment prices `price`. -/
def mydCostSetWithPrice (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) : Set ℝ :=
  {z : ℝ | ∃ (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsMyDFeasibleWithPrice M price da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `mydCostSetWithPrice`. -/
lemma mydCostSetWithPrice_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) :
    mydCostSetWithPrice M price =
      {z : ℝ | ∃ (da : DayAheadDispatch Bus Gen Vre T 1)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsMyDFeasibleWithPrice M price da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_mydCostSetWithPrice_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) (z : ℝ) :
    z ∈ mydCostSetWithPrice M price ↔
      ∃ (da : DayAheadDispatch Bus Gen Vre T 1)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsMyDFeasibleWithPrice M price da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost of `MyD` under fixed single-segment prices `price`. -/
noncomputable def mydOptValWithPrice (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) : ℝ :=
  sInf (mydCostSetWithPrice M price)

/-- Definitional equality for `mydOptValWithPrice`. -/
lemma mydOptValWithPrice_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin 1 → ℝ) :
    mydOptValWithPrice M price = sInf (mydCostSetWithPrice M price) := rfl

/-- Set of achievable expected system costs under conventional zero-price Myopic Dispatch `MyD`. -/
def mydCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : Set ℝ :=
  mydCostSetWithPrice M 0

/-- Definitional equality for `mydCostSet`. -/
lemma mydCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    mydCostSet M = mydCostSetWithPrice M 0 := rfl

@[simp, grind =]
lemma mem_mydCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (z : ℝ) :
    z ∈ mydCostSet M ↔
      ∃ (da : DayAheadDispatch Bus Gen Vre T 1)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsMyDFeasible M da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost `S^{MyD}` of Myopic Dispatch (`MyD`). -/
noncomputable def mydOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : ℝ :=
  sInf (mydCostSet M)

/-- Definitional equality for `mydOptVal`. -/
lemma mydOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    mydOptVal M = sInf (mydCostSet M) := rfl

/-- Optimality predicate for Myopic Dispatch (`MyD`). -/
def IsMyDOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsMyDFeasible M da rt ∧
    ∀ (da' : DayAheadDispatch Bus Gen Vre T 1)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsMyDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsMyDOptimal`. -/
lemma isMyDOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDOptimal M da rt =
      (IsMyDFeasible M da rt ∧
        ∀ (da' : DayAheadDispatch Bus Gen Vre T 1)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsMyDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isMyDOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T 1)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsMyDOptimal M da rt ↔
      IsMyDFeasible M da rt ∧
        ∀ (da' : DayAheadDispatch Bus Gen Vre T 1)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsMyDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- At any `MyD`-optimal solution `(da, rt)`, `mydOptVal M` equals `systemCost M da rt`. -/
theorem mydOptVal_eq_of_isMyDOptimal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {da : DayAheadDispatch Bus Gen Vre T 1}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsMyDOptimal M da rt) :
    mydOptVal M = systemCost M da rt := by
  rw [isMyDOptimal_iff] at hOpt
  have hLeast : IsLeast (mydCostSet M) (systemCost M da rt) :=
    ⟨⟨da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨da', rt', hFeas', rfl⟩
      exact hOpt.2 da' rt' hFeas'⟩
  rw [mydOptVal_def]
  exact hLeast.csInf_eq

/-- Under physical market assumptions and nonnegative bidding prices `price`, every achievable cost
of `MyD` lies in `bidQCostSet M`. -/
theorem mydCostSetWithPrice_subset_bidQCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    {price : Vre → Fin T → Fin 1 → ℝ} (hNonneg : ∀ k t s, 0 ≤ price k t s) :
    mydCostSetWithPrice M price ⊆ bidQCostSet M := by
  rintro z ⟨da, rt, hFeas, rfl⟩
  exact fixedPriceBidCostSet_subset_bidQCostSet M hNonneg
    ⟨fun k t _ ↦ expectedVreForecast M k t, da, rt,
      isMyDFeasibleWithPrice_to_fixedPriceBiD hPhys hFeas, rfl⟩

/-- Under physical market assumptions, `mydCostSet M ⊆ bidQCostSet M`. -/
theorem mydCostSet_subset_bidQCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) :
    mydCostSet M ⊆ bidQCostSet M :=
  mydCostSetWithPrice_subset_bidQCostSet hPhys (fun _ _ _ ↦ le_rfl)

end MyDOpt

end MyopicDispatch

/-! ### 2. Stochastic Dispatch Benchmark (StD) -/

section StochasticDispatch

section StDFeas

variable [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- Feasibility for Stochastic Dispatch (`StD`, Section 5.3): joint day-ahead and real-time
scheduling where `da` satisfies all physical day-ahead network, unit, and VRE capacity constraints
(`\sum_s p_{k,t,s}^W ≤ \overline{W}_k`) without lower-level bidding optimality, and `rt ω` is
real-time feasible for every scenario `ω`. -/
def IsStDFeasible (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsDayAheadFeasible M da.vrePower da ∧
    (∀ k t, ∑ s : Fin S, da.vrePower k t s ≤ (M.vre k).capacity) ∧
    ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)

/-- Definitional equality for `IsStDFeasible`. -/
lemma isStDFeasible_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsStDFeasible M da rt =
      (IsDayAheadFeasible M da.vrePower da ∧
        (∀ k t, ∑ s : Fin S, da.vrePower k t s ≤ (M.vre k).capacity) ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω)) := rfl

@[simp, grind =]
lemma isStDFeasible_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsStDFeasible M da rt ↔
      IsDayAheadFeasible M da.vrePower da ∧
        (∀ k t, ∑ s : Fin S, da.vrePower k t s ≤ (M.vre k).capacity) ∧
        ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := Iff.rfl

/-- Characterization of `IsStDFeasible` in terms of existence of a physically valid VRE offer
`qty` satisfying `\Phi^{DA} ∈ \mathcal{X}^{DA}(qty)`. -/
theorem isStDFeasible_iff_exists_qty (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsStDFeasible M da rt ↔
      (∃ qty : Vre → Fin T → Fin S → ℝ,
        (∀ k t s, 0 ≤ qty k t s) ∧
        (∀ k t, ∑ s : Fin S, qty k t s ≤ (M.vre k).capacity) ∧
        IsDayAheadFeasible M qty da) ∧
      ∀ ω : Scenario, IsRealTimeFeasible M ω da (rt ω) := by
  constructor
  · rintro ⟨hDA, hCap, hRT⟩
    have hVreNonneg : ∀ k t s, 0 ≤ da.vrePower k t s :=
      fun k t s ↦ ((isDayAheadFeasible_iff M da.vrePower da).mp hDA).2.2.1 k t s |>.1
    exact ⟨⟨da.vrePower, hVreNonneg, hCap, hDA⟩, hRT⟩
  · rintro ⟨⟨qty, _, hCap, hDA⟩, hRT⟩
    have hDA' := (isDayAheadFeasible_iff M qty da).mp hDA
    have hSelf : IsDayAheadFeasible M da.vrePower da := by
      rw [isDayAheadFeasible_iff]
      refine ⟨hDA'.1, hDA'.2.1, fun k t s ↦ ⟨(hDA'.2.2.1 k t s).1, le_rfl⟩,
        hDA'.2.2.2.1, hDA'.2.2.2.2.1, hDA'.2.2.2.2.2.1, hDA'.2.2.2.2.2.2.1,
        hDA'.2.2.2.2.2.2.2.1, hDA'.2.2.2.2.2.2.2.2⟩
    have hSumCap : ∀ k t, ∑ s : Fin S, da.vrePower k t s ≤ (M.vre k).capacity :=
      fun k t ↦ (Finset.sum_le_sum fun s _ ↦ (hDA'.2.2.1 k t s).2).trans (hCap k t)
    exact ⟨hSelf, hSumCap, hRT⟩

/-- Every `BiD`-feasible triple `(b, da, rt)` is `StD`-feasible. -/
theorem isBiDFeasible_to_stdFeasible {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {b : VreBidCurve Vre T S} {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsBiDFeasible M b da rt) :
    IsStDFeasible M da rt := by
  rw [isBiDFeasible_iff, VreBidCurve.isValid_iff, isDayAheadOptimal_iff] at hFeas
  exact (isStDFeasible_iff_exists_qty M da rt).mpr
    ⟨⟨b.qty, hFeas.1.2.2.1, hFeas.1.2.2.2, hFeas.2.1.1⟩, hFeas.2.2⟩

end StDFeas

section StDOpt

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Set of achievable expected system costs under Stochastic Dispatch (`StD`). -/
def stdCostSet (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) : Set ℝ :=
  {z : ℝ | ∃ (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
    IsStDFeasible M da rt ∧ z = systemCost M da rt}

/-- Definitional equality for `stdCostSet`. -/
lemma stdCostSet_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    stdCostSet M S =
      {z : ℝ | ∃ (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsStDFeasible M da rt ∧ z = systemCost M da rt} := rfl

@[simp, grind =]
lemma mem_stdCostSet_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) (z : ℝ) :
    z ∈ stdCostSet M S ↔
      ∃ (da : DayAheadDispatch Bus Gen Vre T S)
        (rt : Scenario → RealTimeDispatch Bus Gen Vre T),
        IsStDFeasible M da rt ∧ z = systemCost M da rt := Iff.rfl

/-- Optimal expected system cost `S^{StD}` of Stochastic Dispatch (`StD`). -/
noncomputable def stdOptVal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) : ℝ :=
  sInf (stdCostSet M S)

/-- Definitional equality for `stdOptVal`. -/
lemma stdOptVal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    stdOptVal M S = sInf (stdCostSet M S) := rfl

/-- Global optimality predicate for Stochastic Dispatch (`StD`). -/
def IsStDOptimal (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : Prop :=
  IsStDFeasible M da rt ∧
    ∀ (da' : DayAheadDispatch Bus Gen Vre T S)
      (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
      IsStDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt'

/-- Definitional equality for `IsStDOptimal`. -/
lemma isStDOptimal_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsStDOptimal M da rt =
      (IsStDFeasible M da rt ∧
        ∀ (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsStDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt') := rfl

@[grind =]
lemma isStDOptimal_iff (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    IsStDOptimal M da rt ↔
      IsStDFeasible M da rt ∧
        ∀ (da' : DayAheadDispatch Bus Gen Vre T S)
          (rt' : Scenario → RealTimeDispatch Bus Gen Vre T),
          IsStDFeasible M da' rt' → systemCost M da rt ≤ systemCost M da' rt' := Iff.rfl

/-- At any `StD`-optimal solution `(da, rt)`, `stdOptVal M S` equals `systemCost M da rt`. -/
theorem stdOptVal_eq_of_isStDOptimal {M : TwoSettlementMarket Bus Gen Vre Line Scenario T}
    {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hOpt : IsStDOptimal M da rt) :
    stdOptVal M S = systemCost M da rt := by
  rw [isStDOptimal_iff] at hOpt
  have hLeast : IsLeast (stdCostSet M S) (systemCost M da rt) :=
    ⟨⟨da, rt, hOpt.1, rfl⟩, by
      rintro _ ⟨da', rt', hFeas', rfl⟩
      exact hOpt.2 da' rt' hFeas'⟩
  rw [stdOptVal_def]
  exact hLeast.csInf_eq

/-- Every achievable cost of Problem `BiD` lies in `stdCostSet M S`. -/
theorem bidCostSet_subset_stdCostSet
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (S : ℕ) :
    bidCostSet M S ⊆ stdCostSet M S := by
  rintro z ⟨b, da, rt, hFeas, rfl⟩
  exact ⟨da, rt, isBiDFeasible_to_stdFeasible hFeas, rfl⟩

/-- Segment-count invariance of Stochastic Dispatch: for any `[NeZero S]`, `stdCostSet M S`
coincides with the single-segment set `stdCostSet M 1`. -/
theorem stdCostSet_eq_single [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    stdCostSet M S = stdCostSet M 1 := by
  ext z
  constructor
  · rintro ⟨da, rt, hFeas, rfl⟩
    rw [isStDFeasible_iff] at hFeas
    rcases hFeas with ⟨hDA, hCap, hRT⟩
    refine ⟨singleSegCollapseDA da, rt, ?_, ?_⟩
    · rw [isStDFeasible_iff]
      refine ⟨isDayAheadFeasible_singleSegCollapseDA M hDA, ?_, ?_⟩
      · intro k t
        simpa using hCap k t
      · intro ω
        exact (isRealTimeFeasible_congr_nonVre M ω rfl rfl rfl (rt ω)).mpr (hRT ω)
    · rw [systemCost_def, systemCost_def, daActualCost_congr_nonVre M rfl rfl rfl]
      congr 1
  · rintro ⟨da1, rt, hFeas1, rfl⟩
    rw [isStDFeasible_iff] at hFeas1
    rcases hFeas1 with ⟨hDA1, hCap1, hRT⟩
    let seg : Vre → Fin T → Fin S := fun _ _ ↦ 0
    have hDA1' : IsDayAheadFeasible M (fun k t _ ↦ da1.vrePower k t 0) da1 := by
      rw [isDayAheadFeasible_iff] at hDA1 ⊢
      refine ⟨hDA1.1, hDA1.2.1, fun k t s ↦ ?_, hDA1.2.2.2.1, hDA1.2.2.2.2.1,
        hDA1.2.2.2.2.2.1, hDA1.2.2.2.2.2.2.1, hDA1.2.2.2.2.2.2.2.1, hDA1.2.2.2.2.2.2.2.2⟩
      fin_cases s
      exact hDA1.2.2.1 k t 0
    refine ⟨singleSegEmbedDA da1 seg, rt, ?_, ?_⟩
    · rw [isStDFeasible_iff]
      refine ⟨isDayAheadFeasible_singleSegEmbedDA M seg hDA1', ?_, ?_⟩
      · intro k t
        simpa using hCap1 k t
      · intro ω
        exact (isRealTimeFeasible_congr_nonVre M ω rfl rfl rfl (rt ω)).mpr (hRT ω)
    · rw [systemCost_def, systemCost_def, daActualCost_congr_nonVre M rfl rfl rfl]
      congr 1

/-- Segment-count invariance of `stdOptVal M S`: for any `[NeZero S]`, `stdOptVal M S =
stdOptVal M 1`. -/
theorem stdOptVal_eq_single [NeZero S]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    stdOptVal M S = stdOptVal M 1 := by
  rw [stdOptVal_def, stdOptVal_def, stdCostSet_eq_single M]

end StDOpt

end StochasticDispatch

/-! ### 3. Boundedness Below and the Benchmark Ordering S^{StD} ≤ S^{BiD} ≤ S^{MyD} -/

section BenchmarkChain

/-- Explicit uniform lower bound on the expected system cost of any physically feasible
two-settlement schedule under `M.IsPhysical`. -/
noncomputable def stdCostLowerBound [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : ℝ :=
  - ∑ i : Gen, ∑ _t : Fin T,
      ((M.gen i).downRedispatchCost * ((M.gen i).minPower + (M.gen i).maxPower) +
        (M.gen i).noLoadCost)

/-- Definitional equality for `stdCostLowerBound`. -/
lemma stdCostLowerBound_def [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    stdCostLowerBound M =
      - ∑ i : Gen, ∑ _t : Fin T,
          ((M.gen i).downRedispatchCost * ((M.gen i).minPower + (M.gen i).maxPower) +
            (M.gen i).noLoadCost) := rfl

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
  [Fintype Scenario]

/-- Under physical market assumptions `M.IsPhysical`, `stdCostLowerBound M` uniformly lower-bounds
`systemCost M da rt` for every `StD`-feasible schedule `(da, rt)`. -/
theorem stdCostLowerBound_le_systemCost
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    {da : DayAheadDispatch Bus Gen Vre T S}
    {rt : Scenario → RealTimeDispatch Bus Gen Vre T}
    (hFeas : IsStDFeasible M da rt) :
    stdCostLowerBound M ≤ systemCost M da rt := by
  rw [TwoSettlementMarket.isPhysical_iff] at hPhys
  rw [isStDFeasible_iff] at hFeas
  rcases hFeas with ⟨hDA, _, hRT⟩
  have hDA' := (isDayAheadFeasible_iff M da.vrePower da).mp hDA
  have hDaNonneg : 0 ≤ daActualCost M da := by
    rw [daActualCost_def]
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    have hg := (ConvGenUnit.isPhysical_iff (M.gen i)).mp (hPhys.1 i)
    have hComNonneg : 0 ≤ da.commit i t := (hDA'.2.2.2.2.1 i t).1
    have hGenNonneg : 0 ≤ da.genPower i t :=
      (mul_nonneg hComNonneg hg.2.2.2.2.2.2.1).trans (hDA'.2.2.2.1 i t).1
    have hStartNonneg : 0 ≤ da.startCost i t := hDA'.2.2.2.2.2.2.1 i t
    have hVarNonneg : 0 ≤ (M.gen i).varCost := hg.1
    have hNoLoadNonneg : 0 ≤ (M.gen i).noLoadCost := hg.2.1
    positivity
  have hRtLe : ∀ ω : Scenario, stdCostLowerBound M ≤ rtRedispatchCost M da (rt ω) := by
    intro ω
    have hRTω := (isRealTimeFeasible_iff M ω da (rt ω)).mp (hRT ω)
    have hShedNonneg : 0 ≤ ∑ n : Bus, ∑ t : Fin T, M.voll * (rt ω).loadShed n t :=
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg hPhys.2.2.2.2.2.2.2.1 (hRTω.2.2.2.2.2.2.2.2 n t).1
    have hGenSumLe :
        (∑ i : Gen, ∑ _t : Fin T,
          - ((M.gen i).downRedispatchCost * ((M.gen i).minPower + (M.gen i).maxPower) +
            (M.gen i).noLoadCost)) ≤
        ∑ i : Gen, ∑ t : Fin T,
          ((M.gen i).upRedispatchCost * (rt ω).upRedispatch i t -
            (M.gen i).downRedispatchCost * (rt ω).downRedispatch i t +
            (M.gen i).noLoadCost * ((rt ω).commit i t - da.commit i t) +
            (rt ω).startCost i t) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
      have hg := (ConvGenUnit.isPhysical_iff (M.gen i)).mp (hPhys.1 i)
      have hDownNonneg : 0 ≤ (M.gen i).downRedispatchCost := hg.2.2.2.2.1
      have hDownLeUp : (M.gen i).downRedispatchCost ≤ (M.gen i).upRedispatchCost := hg.2.2.2.2.2.1
      have hMinNonneg : 0 ≤ (M.gen i).minPower := hg.2.2.2.2.2.2.1
      have hMaxNonneg : 0 ≤ (M.gen i).maxPower := hMinNonneg.trans hg.2.2.2.2.2.2.2.1
      have hNoLoadNonneg : 0 ≤ (M.gen i).noLoadCost := hg.2.1
      have hDaComNonneg : 0 ≤ da.commit i t := (hDA'.2.2.2.2.1 i t).1
      have hDaComLeOne : da.commit i t ≤ 1 := (hDA'.2.2.2.2.1 i t).2
      have hDaGenLeMax : da.genPower i t ≤ (M.gen i).maxPower := by
        calc
          da.genPower i t ≤ da.commit i t * (M.gen i).maxPower := (hDA'.2.2.2.1 i t).2
          _ ≤ 1 * (M.gen i).maxPower := mul_le_mul_of_nonneg_right hDaComLeOne hMaxNonneg
          _ = (M.gen i).maxPower := one_mul _
      have hRtComBounds : 0 ≤ (rt ω).commit i t ∧ (rt ω).commit i t ≤ 1 := by
        have hFast := hRTω.2.2.1 i t
        split_ifs at hFast
        · exact ⟨hDaComNonneg.trans hFast.1, hFast.2⟩
        · exact ⟨hFast ▸ hDaComNonneg, hFast ▸ hDaComLeOne⟩
      have hRtGenGe : - (M.gen i).minPower ≤ rtGenPower da (rt ω) i t := by
        have h1 : - (rt ω).commit i t * (M.gen i).minPower ≤ rtGenPower da (rt ω) i t :=
          (hRTω.2.2.2.1 i t).1
        have h2 : (rt ω).commit i t * (M.gen i).minPower ≤ 1 * (M.gen i).minPower :=
          mul_le_mul_of_nonneg_right hRtComBounds.2 hMinNonneg
        linarith
      have hDiffGe :
          - ((M.gen i).minPower + (M.gen i).maxPower) ≤
            (rt ω).upRedispatch i t - (rt ω).downRedispatch i t := by
        have hDef : rtGenPower da (rt ω) i t =
            da.genPower i t + (rt ω).upRedispatch i t - (rt ω).downRedispatch i t :=
          rtGenPower_apply da (rt ω) i t
        linarith
      have hRedispatchGe :
          - ((M.gen i).downRedispatchCost * ((M.gen i).minPower + (M.gen i).maxPower)) ≤
            (M.gen i).upRedispatchCost * (rt ω).upRedispatch i t -
              (M.gen i).downRedispatchCost * (rt ω).downRedispatch i t := by
        have hUpNonneg : 0 ≤ (rt ω).upRedispatch i t := (hRTω.2.2.2.2.2.2.1 i t).2.1
        have hUpGe : (M.gen i).downRedispatchCost * (rt ω).upRedispatch i t ≤
            (M.gen i).upRedispatchCost * (rt ω).upRedispatch i t :=
          mul_le_mul_of_nonneg_right hDownLeUp hUpNonneg
        have hMulDiff :
            (M.gen i).downRedispatchCost * (- ((M.gen i).minPower + (M.gen i).maxPower)) ≤
              (M.gen i).downRedispatchCost *
                ((rt ω).upRedispatch i t - (rt ω).downRedispatch i t) :=
          mul_le_mul_of_nonneg_left hDiffGe hDownNonneg
        linarith
      have hNoLoadGe :
          - (M.gen i).noLoadCost ≤
            (M.gen i).noLoadCost * ((rt ω).commit i t - da.commit i t) := by
        have hComDiff : - (1 : ℝ) ≤ (rt ω).commit i t - da.commit i t := by
          linarith [hRtComBounds.1]
        have hMulCom : (M.gen i).noLoadCost * (- (1 : ℝ)) ≤
            (M.gen i).noLoadCost * ((rt ω).commit i t - da.commit i t) :=
          mul_le_mul_of_nonneg_left hComDiff hNoLoadNonneg
        linarith
      have hStartNonneg : 0 ≤ (rt ω).startCost i t := (hRTω.2.2.2.2.2.2.1 i t).1
      linarith
    simp only [Finset.sum_neg_distrib] at hGenSumLe
    rw [stdCostLowerBound_def, rtRedispatchCost_def]
    linarith
  have hProb := hPhys.2.2.2.2.2.2.2.2
  have hExpGe : stdCostLowerBound M ≤ ∑ ω : Scenario, M.prob ω * rtRedispatchCost M da (rt ω) := by
    calc
      stdCostLowerBound M = (∑ ω : Scenario, M.prob ω) * stdCostLowerBound M := by
        rw [hProb.sum_eq_one, one_mul]
      _ = ∑ ω : Scenario, M.prob ω * stdCostLowerBound M := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : Scenario, M.prob ω * rtRedispatchCost M da (rt ω) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hRtLe ω) (hProb.nonneg ω)
  rw [systemCost_def]
  linarith

/-- Under `M.IsPhysical`, the Stochastic Dispatch achievable cost set `stdCostSet M S` is bounded
below. -/
theorem bddBelow_stdCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) (S : ℕ) :
    BddBelow (stdCostSet M S) := by
  refine ⟨stdCostLowerBound M, ?_⟩
  rintro _ ⟨da, rt, hFeas, rfl⟩
  exact stdCostLowerBound_le_systemCost hPhys hFeas

/-- Under `M.IsPhysical`, `bidCostSet M S` is bounded below. -/
theorem bddBelow_bidCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) (S : ℕ) :
    BddBelow (bidCostSet M S) :=
  (bddBelow_stdCostSet hPhys S).mono (bidCostSet_subset_stdCostSet M S)

/-- Under `M.IsPhysical`, `bidQCostSet M` is bounded below. -/
theorem bddBelow_bidQCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) :
    BddBelow (bidQCostSet M) :=
  (bddBelow_bidCostSet hPhys 1).mono (bidQCostSet_subset_bidCostSet_one M)

/-- Under `M.IsPhysical` and nonnegative bidding prices `price`, `fixedPriceBidCostSet M price` is
bounded below. -/
theorem bddBelow_fixedPriceBidCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    {price : Vre → Fin T → Fin S → ℝ} (hNonneg : ∀ k t s, 0 ≤ price k t s) :
    BddBelow (fixedPriceBidCostSet M price) :=
  (bddBelow_bidQCostSet hPhys).mono (fixedPriceBidCostSet_subset_bidQCostSet M hNonneg)

/-- Under `M.IsPhysical`, `zeroSegBidCostSet M S` is bounded below. -/
theorem bddBelow_zeroSegBidCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) (S : ℕ) :
    BddBelow (zeroSegBidCostSet M S) :=
  (bddBelow_bidCostSet hPhys S).mono (zeroSegBidCostSet_subset_bidCostSet M S)

/-- Under `M.IsPhysical`, `mydCostSet M` is bounded below. -/
theorem bddBelow_mydCostSet
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) :
    BddBelow (mydCostSet M) :=
  (bddBelow_bidQCostSet hPhys).mono (mydCostSet_subset_bidQCostSet hPhys)

/-- **Section 5.3 Benchmark Lower Bound (`S^{StD} ≤ S^{BiD}`)**: for any physical market `M` with
nonempty `BiD`-feasible set, the ideal Stochastic Dispatch optimal cost `S^{StD}` does not exceed
the bilevel bidding curve optimal cost `S^{BiD}`. -/
theorem stdOptVal_le_bidOptVal
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical) (S : ℕ)
    (hNe : (bidCostSet M S).Nonempty) :
    stdOptVal M S ≤ bidOptVal M S := by
  rw [stdOptVal_def, bidOptVal_def]
  exact csInf_le_csInf (bddBelow_stdCostSet hPhys S) hNe (bidCostSet_subset_stdCostSet M S)

/-- **Section 5.3 Benchmark Upper Bound for Arbitrary Nonnegative Bidding Prices
(`S^{BiD} ≤ S^{MyD}(C^W)`)**: for any physical market `M` with `[NeZero S]` and nonnegative
single-segment price `price`, whenever `MyD` is feasible, `S^{BiD}` does not exceed the `MyD`
expected system cost. -/
theorem bidOptVal_le_mydOptValWithPrice [NeZero S]
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    {price : Vre → Fin T → Fin 1 → ℝ} (hNonneg : ∀ k t s, 0 ≤ price k t s)
    (hNe : (mydCostSetWithPrice M price).Nonempty) :
    bidOptVal M S ≤ mydOptValWithPrice M price := by
  rw [bidOptVal_eq_bidQOptVal M, bidQOptVal_def, mydOptValWithPrice_def]
  exact csInf_le_csInf (bddBelow_bidQCostSet hPhys) hNe
    (mydCostSetWithPrice_subset_bidQCostSet hPhys hNonneg)

/-- **Section 5.3 Benchmark Upper Bound (`S^{BiD} ≤ S^{MyD}`)**: for any physical market `M` with
`[NeZero S]` and nonempty `MyD`-feasible set, the bilevel optimal cost `S^{BiD}` does not exceed
the conventional Myopic Dispatch optimal cost `S^{MyD}`. -/
theorem bidOptVal_le_mydOptVal [NeZero S]
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    (hNe : (mydCostSet M).Nonempty) :
    bidOptVal M S ≤ mydOptVal M :=
  bidOptVal_le_mydOptValWithPrice hPhys (fun _ _ _ ↦ le_rfl) hNe

/-- **Section 5.3 Complete Benchmark Inequality Chain (`S^{StD} ≤ S^{BiD} ≤ S^{MyD}`)**: for any
physical market `M` with `[NeZero S]` and nonempty `MyD`-feasible set, the three coordination
benchmarks satisfy `S^{StD} ≤ S^{BiD} ≤ S^{MyD}`. -/
theorem stdOptVal_le_bidOptVal_le_mydOptVal [NeZero S]
    {M : TwoSettlementMarket Bus Gen Vre Line Scenario T} (hPhys : M.IsPhysical)
    (hNe : (mydCostSet M).Nonempty) :
    stdOptVal M S ≤ bidOptVal M S ∧ bidOptVal M S ≤ mydOptVal M := by
  have hBiDNe : (bidCostSet M S).Nonempty := by
    rcases hNe with ⟨z, hz⟩
    have hzQ : z ∈ bidQCostSet M := mydCostSet_subset_bidQCostSet hPhys hz
    rw [← bidCostSet_eq_bidQCostSet (S := S) M] at hzQ
    exact ⟨z, hzQ⟩
  exact ⟨stdOptVal_le_bidOptVal hPhys S hBiDNe, bidOptVal_le_mydOptVal hPhys hNe⟩

end BenchmarkChain

end Papers.arxiv_2501_18732
