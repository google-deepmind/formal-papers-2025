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

public import Papers.arxiv_2501_18732.Benchmarks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Bus Benchmark Market, Lower Bounds, and StD/BiD Witnesses (`arXiv:2501.18732v2`)

Provides a concrete, physically valid two-bus, two-generator, one-VRE, two-scenario, two-period
electricity market `sampleTwoBusMarket`, proves universal lower bounds across all market
formulations, and constructs attaining witnesses for Stochastic Dispatch (`StD`), general multi-
segment Bilevel Bidding (`BiD`), and single-segment zero-price Bilevel Bidding (`BiD-q`):

- **Benchmark market (`sampleTwoBusMarket`)**: physically valid (`sampleTwoBusMarket_isPhysical`)
  and network-symmetric (`sampleTwoBusMarket_isSymmetricLines`), with expected VRE forecast
  `5 MW` (`sampleTwoBusMarket_expectedVreForecast`).
- **Universal lower bounds**: `sampleTwoBusMarket_optDA_systemCost_ge` (`240 - 2 * (v 0 + v 1)`)
  for any lower-level optimal DAM dispatch and `sampleTwoBusMarket_std_systemCost_ge` (`160`) for
  any `StD`-feasible schedule.
- **Attaining optimal values**: `stdOptVal sampleTwoBusMarket S = 160`,
  `bidOptVal sampleTwoBusMarket S = 200`, and `bidQOptVal sampleTwoBusMarket = 200`.

## Main declarations

- `Papers.arxiv_2501_18732.sampleSlowGen`, `Papers.arxiv_2501_18732.sampleFastGen`,
  `Papers.arxiv_2501_18732.sampleVreUnit`, `Papers.arxiv_2501_18732.sampleTwoBusMarket`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_isPhysical`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_isSymmetricLines`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_expectedVreForecast`.
- `Papers.arxiv_2501_18732.sampleTwoBusMarket_sum_gen`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_sum_vre`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_dcNetFlow`.
- `Papers.arxiv_2501_18732.sampleTwoBusMarket_da_conservation`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_daActualCost_ge`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_da_opt_characterization`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_rt_balance_one`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_rt_cost0_nonneg`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_optDA_systemCost_ge`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_std_systemCost_ge`.
- `Papers.arxiv_2501_18732.bidWitnessCurve`, `Papers.arxiv_2501_18732.bidWitnessDA`,
  `Papers.arxiv_2501_18732.bidWitnessRT`,
  `Papers.arxiv_2501_18732.bidWitnessDA_isDayAheadOptimal`,
  `Papers.arxiv_2501_18732.bidWitness_isBiDFeasible`,
  `Papers.arxiv_2501_18732.bidWitness_systemCost`.
- `Papers.arxiv_2501_18732.sampleTwoBusMarket_stdOptVal`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_bidOptVal`,
  `Papers.arxiv_2501_18732.sampleTwoBusMarket_bidQOptVal`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Sections 2--4: intended-domain non-vacuity and attaining witnesses for `StD`, `BiD`,
    and `BiD-q`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

/-! ### 1. Two-Bus Benchmark Market Instance -/

section TwoBusMarket

/-- Slow-start thermal generator at bus `0` (`C = 10`, `C^0 = 20`, `C^U = 12`, `Pmax = 10`). -/
def sampleSlowGen : ConvGenUnit (Fin 2) where
  bus := 0
  varCost := 10
  noLoadCost := 20
  startUpCost := 0
  upRedispatchCost := 12
  downRedispatchCost := 0
  minPower := 0
  maxPower := 10
  rampUp := 10
  rampDown := 10
  initCommit := 1
  initPower := 0
  isFastStart := false

/-- Fast-start thermal generator at bus `1` (`C = 100`, `C^0 = 0`, `C^U = 20`, `Pmax = 10`). -/
def sampleFastGen : ConvGenUnit (Fin 2) where
  bus := 1
  varCost := 100
  noLoadCost := 0
  startUpCost := 0
  upRedispatchCost := 20
  downRedispatchCost := 0
  minPower := 0
  maxPower := 10
  rampUp := 10
  rampDown := 10
  initCommit := 0
  initPower := 0
  isFastStart := true

/-- Variable renewable energy unit at bus `1` with installed capacity `10 MW`. -/
def sampleVreUnit : VreUnit (Fin 2) where
  bus := 1
  capacity := 10

/-- Two-bus, two-generator, one-VRE, two-line, two-scenario, two-period benchmark market.
Load is `10 MW` at bus `1` in both periods; VRE produces `10 MW` in scenario `0` and `0 MW`
in scenario `1` with equal probability `1/2`. -/
noncomputable def sampleTwoBusMarket :
    TwoSettlementMarket (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2) 2 where
  gen := fun i ↦ if i = 0 then sampleSlowGen else sampleFastGen
  vre := fun _ ↦ sampleVreUnit
  sendBus := fun e ↦ e
  recvBus := fun e ↦ if e = 0 then 1 else 0
  reactance := fun _ ↦ 1
  lineCap := fun _ ↦ 20
  daLoad := fun n _ ↦ if n = 1 then 10 else 0
  rtLoad := fun n _ _ ↦ if n = 1 then 10 else 0
  rtVre := fun _ _ ω ↦ if ω = 0 then 10 else 0
  voll := 1000
  prob := fun _ ↦ 1 / 2

/-- Definitional equality for `sampleSlowGen`. -/
lemma sampleSlowGen_def :
    sampleSlowGen =
      { bus := 0, varCost := 10, noLoadCost := 20, startUpCost := 0, upRedispatchCost := 12,
        downRedispatchCost := 0, minPower := 0, maxPower := 10, rampUp := 10, rampDown := 10,
        initCommit := 1, initPower := 0, isFastStart := false } := rfl

/-- Definitional equality for `sampleFastGen`. -/
lemma sampleFastGen_def :
    sampleFastGen =
      { bus := 1, varCost := 100, noLoadCost := 0, startUpCost := 0, upRedispatchCost := 20,
        downRedispatchCost := 0, minPower := 0, maxPower := 10, rampUp := 10, rampDown := 10,
        initCommit := 0, initPower := 0, isFastStart := true } := rfl

/-- Definitional equality for `sampleVreUnit`. -/
lemma sampleVreUnit_def :
    sampleVreUnit = { bus := 1, capacity := 10 } := rfl

/-- Definitional equality for `sampleTwoBusMarket`. -/
lemma sampleTwoBusMarket_def :
    sampleTwoBusMarket =
      { gen := fun i ↦ if i = 0 then sampleSlowGen else sampleFastGen,
        vre := fun _ ↦ sampleVreUnit, sendBus := fun e ↦ e,
        recvBus := fun e ↦ if e = 0 then 1 else 0, reactance := fun _ ↦ 1,
        lineCap := fun _ ↦ 20, daLoad := fun n _ ↦ if n = 1 then 10 else 0,
        rtLoad := fun n _ _ ↦ if n = 1 then 10 else 0,
        rtVre := fun _ _ ω ↦ if ω = 0 then 10 else 0, voll := 1000, prob := fun _ ↦ 1 / 2 } :=
  rfl

/-- Physical validity of `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_isPhysical : sampleTwoBusMarket.IsPhysical := by
  rw [TwoSettlementMarket.isPhysical_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num [sampleTwoBusMarket, sampleVreUnit],
    fun _ ↦ by norm_num [sampleTwoBusMarket], fun _ ↦ by norm_num [sampleTwoBusMarket],
    fun n _ ↦ ?_, fun n _ _ ↦ ?_, fun _ _ ω ↦ ?_, by norm_num [sampleTwoBusMarket],
    ⟨fun _ ↦ by norm_num [sampleTwoBusMarket], by simp [sampleTwoBusMarket]⟩⟩
  · fin_cases i <;>
      simp [ConvGenUnit.isPhysical_iff, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  · fin_cases n <;> norm_num [sampleTwoBusMarket]
  · fin_cases n <;> norm_num [sampleTwoBusMarket]
  · fin_cases ω <;> norm_num [sampleTwoBusMarket, sampleVreUnit]

/-- Network line symmetry of `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_isSymmetricLines : sampleTwoBusMarket.IsSymmetricLines := by
  refine ⟨Equiv.swap 0 1, fun e ↦ ?_, fun e ↦ ?_, fun _ ↦ rfl⟩ <;>
    fin_cases e <;> rfl

/-- Expected real-time VRE forecast on `sampleTwoBusMarket` is `5 MW` in every period. -/
lemma sampleTwoBusMarket_expectedVreForecast (t : Fin 2) :
    expectedVreForecast sampleTwoBusMarket 0 t = 5 := by
  simp [expectedVreForecast_apply, sampleTwoBusMarket]
  norm_num

/-- Nodal conventional generator sum reduction on `sampleTwoBusMarket`. -/
lemma sampleTwoBusMarket_sum_gen (f : Fin 2 → ℝ) (n : Fin 2) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (sampleTwoBusMarket.gen i).bus = n), f i) =
      if n = 0 then f 0 else f 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases n <;> simp [sampleTwoBusMarket, sampleSlowGen, sampleFastGen]

/-- Nodal VRE sum reduction on `sampleTwoBusMarket`. -/
lemma sampleTwoBusMarket_sum_vre (f : Fin 1 → ℝ) (n : Fin 2) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (sampleTwoBusMarket.vre k).bus = n), f k) =
      if n = 0 then 0 else f 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_one]
  fin_cases n <;> simp [sampleTwoBusMarket, sampleVreUnit]

/-- Net DC export reduction on `sampleTwoBusMarket`. -/
lemma sampleTwoBusMarket_dcNetFlow (angle : Fin 2 → Fin 2 → ℝ) (n t : Fin 2) :
    dcNetFlow sampleTwoBusMarket angle n t =
      if n = 0 then angle 0 t - angle 1 t else angle 1 t - angle 0 t := by
  rw [dcNetFlow_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases n <;> simp [sampleTwoBusMarket]

end TwoBusMarket

/-! ### 2. Lower Bounds Across Market Formulations -/

section LowerBounds

/-- Total day-ahead generation plus VRE dispatch equals `10 MW` in each period on
`sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_da_conservation {S : ℕ}
    {qty : Fin 1 → Fin 2 → Fin S → ℝ} {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    (hDA : IsDayAheadFeasible sampleTwoBusMarket qty da) (t : Fin 2) :
    da.genPower 0 t + da.genPower 1 t + (∑ s : Fin S, da.vrePower 0 t s) = 10 := by
  have hSum := sum_daGen_add_vre_eq_sum_daLoad
    sampleTwoBusMarket sampleTwoBusMarket_isSymmetricLines hDA t
  simpa [Fin.sum_univ_two, Fin.sum_univ_one, sampleTwoBusMarket] using hSum

/-- Period-wise lower bound `12 * (10 - ∑ s, da.vrePower 0 t s)` on day-ahead conventional
generation cost for `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_daActualCost_ge {S : ℕ}
    {qty : Fin 1 → Fin 2 → Fin S → ℝ} {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    (hDA : IsDayAheadFeasible sampleTwoBusMarket qty da) (t : Fin 2) :
    12 * (10 - ∑ s : Fin S, da.vrePower 0 t s) ≤
      (10 * da.genPower 0 t + da.commit 0 t * 20 + da.startCost 0 t) +
        (100 * da.genPower 1 t + da.commit 1 t * 0 + da.startCost 1 t) := by
  have hF := (isDayAheadFeasible_iff sampleTwoBusMarket qty da).mp hDA
  have hBal := sampleTwoBusMarket_da_conservation hDA t
  have hG0 : 0 ≤ da.genPower 0 t ∧ da.genPower 0 t ≤ da.commit 0 t * 10 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF.2.2.2.1 0 t
  have hG1 : 0 ≤ da.genPower 1 t ∧ da.genPower 1 t ≤ da.commit 1 t * 10 := by
    simpa [sampleTwoBusMarket, sampleFastGen] using hF.2.2.2.1 1 t
  have hS0 : 0 ≤ da.startCost 0 t := hF.2.2.2.2.2.2.1 0 t
  have hS1 : 0 ≤ da.startCost 1 t := hF.2.2.2.2.2.2.1 1 t
  linarith

/-- Characterization of any lower-level optimal DAM dispatch `da` on `sampleTwoBusMarket`:
the expensive fast-start unit is off (`da.genPower 1 t = 0`), the slow-start unit commits
`(10 - v t) / 10`, and `daActualCost` equals `12 * (10 - v 0) + 12 * (10 - v 1)`. -/
theorem sampleTwoBusMarket_da_opt_characterization {S : ℕ}
    {price qty : Fin 1 → Fin 2 → Fin S → ℝ} {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    (hOpt : IsDayAheadOptimal sampleTwoBusMarket price qty da) :
    (∀ t : Fin 2, da.genPower 1 t = 0) ∧
      (∀ t : Fin 2, 10 * da.commit 0 t = 10 - ∑ s : Fin S, da.vrePower 0 t s) ∧
      daActualCost sampleTwoBusMarket da =
        12 * (10 - ∑ s : Fin S, da.vrePower 0 0 s) +
          12 * (10 - ∑ s : Fin S, da.vrePower 0 1 s) := by
  have hF := (isDayAheadFeasible_iff sampleTwoBusMarket qty da).mp hOpt.1
  let v : Fin 2 → ℝ := fun t ↦ ∑ s : Fin S, da.vrePower 0 t s
  have hvBounds : ∀ t : Fin 2, 0 ≤ v t ∧ v t ≤ 10 := by
    intro t
    have hV0 : 0 ≤ v t := Finset.sum_nonneg fun s _ ↦ (hF.2.2.1 0 t s).1
    have hBal := sampleTwoBusMarket_da_conservation hOpt.1 t
    have hG0 : 0 ≤ da.genPower 0 t := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using (hF.2.2.2.1 0 t).1
    have hG1 : 0 ≤ da.genPower 1 t := by
      simpa [sampleTwoBusMarket, sampleFastGen] using (hF.2.2.2.1 1 t).1
    exact ⟨hV0, by linarith⟩
  let daCmp : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S :=
    { genPower := fun i t ↦ if i = 0 then 10 - v t else 0
      vrePower := da.vrePower
      commit := fun i t ↦ if i = 0 then (10 - v t) / 10 else 0
      startCost := fun _ _ ↦ 0
      angle := fun n t ↦ if n = 0 then 10 - v t else 0 }
  have hCmpFeas : IsDayAheadFeasible sampleTwoBusMarket qty daCmp := by
    rw [isDayAheadFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, hF.2.2.1, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [daCmp, sampleTwoBusMarket, v]
    · fin_cases e
      · simp [daCmp, sampleTwoBusMarket]
        constructor <;> linarith [hvBounds t]
      · simp [daCmp, sampleTwoBusMarket]
        constructor <;> linarith [hvBounds t]
    · fin_cases i
      · simp [daCmp, sampleTwoBusMarket, sampleSlowGen]
        linarith [hvBounds t]
      · simp [daCmp, sampleTwoBusMarket, sampleFastGen]
    · fin_cases i
      · simp [daCmp]
        constructor <;> linarith [hvBounds t]
      · simp [daCmp]
    · fin_cases i <;> simp [daCmp, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i
      · fin_cases t
        · simp [daCmp, sampleTwoBusMarket, sampleSlowGen]
          linarith [hvBounds 0]
        · simp [daCmp, sampleTwoBusMarket, sampleSlowGen]
          linarith [hvBounds 0, hvBounds 1]
      · fin_cases t <;> simp [daCmp, sampleTwoBusMarket, sampleFastGen]
    · fin_cases i
      · fin_cases t
        · simp [daCmp, sampleTwoBusMarket, sampleSlowGen]
        · simp [daCmp, sampleTwoBusMarket, sampleSlowGen]
          linarith [hvBounds 0, hvBounds 1]
      · fin_cases t <;> simp [daCmp, sampleTwoBusMarket, sampleFastGen]
  have hBidLe := hOpt.2 daCmp hCmpFeas
  rw [daBidCost_eq_vre_add_daActualCost, daBidCost_eq_vre_add_daActualCost] at hBidLe
  have hActLe : daActualCost sampleTwoBusMarket da ≤ daActualCost sampleTwoBusMarket daCmp := by
    dsimp [daCmp] at hBidLe
    linarith
  have hCmpCost :
      daActualCost sampleTwoBusMarket daCmp = 12 * (10 - v 0) + 12 * (10 - v 1) := by
    simp [daActualCost_def, daCmp, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    ring
  have hActExpand :
      daActualCost sampleTwoBusMarket da =
        ((10 * da.genPower 0 0 + da.commit 0 0 * 20 + da.startCost 0 0) +
          (100 * da.genPower 1 0 + da.commit 1 0 * 0 + da.startCost 1 0)) +
        ((10 * da.genPower 0 1 + da.commit 0 1 * 20 + da.startCost 0 1) +
          (100 * da.genPower 1 1 + da.commit 1 1 * 0 + da.startCost 1 1)) := by
    simp [daActualCost_def, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  have hLow0 := sampleTwoBusMarket_daActualCost_ge hOpt.1 0
  have hLow1 := sampleTwoBusMarket_daActualCost_ge hOpt.1 1
  have hBal0 := sampleTwoBusMarket_da_conservation hOpt.1 0
  have hBal1 := sampleTwoBusMarket_da_conservation hOpt.1 1
  have hG00 : 0 ≤ da.genPower 0 0 ∧ da.genPower 0 0 ≤ da.commit 0 0 * 10 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF.2.2.2.1 0 0
  have hG01 : 0 ≤ da.genPower 0 1 ∧ da.genPower 0 1 ≤ da.commit 0 1 * 10 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF.2.2.2.1 0 1
  have hG10 : 0 ≤ da.genPower 1 0 := by
    simpa [sampleTwoBusMarket, sampleFastGen] using (hF.2.2.2.1 1 0).1
  have hG11 : 0 ≤ da.genPower 1 1 := by
    simpa [sampleTwoBusMarket, sampleFastGen] using (hF.2.2.2.1 1 1).1
  have hS00 : 0 ≤ da.startCost 0 0 := hF.2.2.2.2.2.2.1 0 0
  have hS01 : 0 ≤ da.startCost 0 1 := hF.2.2.2.2.2.2.1 0 1
  have hS10 : 0 ≤ da.startCost 1 0 := hF.2.2.2.2.2.2.1 1 0
  have hS11 : 0 ≤ da.startCost 1 1 := hF.2.2.2.2.2.2.1 1 1
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · fin_cases t <;> dsimp [v] <;> linarith
  · fin_cases t <;> dsimp [v] <;> linarith
  · linarith

/-- Real-time power balance lower bound in scenario `1` (zero VRE realization) on
`sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_rt_balance_one {S : ℕ}
    {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    {rt1 : RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2}
    (hRT : IsRealTimeFeasible sampleTwoBusMarket 1 da rt1) (t : Fin 2) :
    10 ≤ rtGenPower da rt1 0 t + rtGenPower da rt1 1 t +
      rt1.loadShed 0 t + rt1.loadShed 1 t := by
  have hF := (isRealTimeFeasible_iff sampleTwoBusMarket 1 da rt1).mp hRT
  have hBal0 := hF.1 0 t
  have hBal1 := hF.1 1 t
  rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
    at hBal0 hBal1
  simp only [sampleTwoBusMarket] at hBal0 hBal1
  norm_num at hBal0 hBal1
  rw [rtGenPower_apply, rtGenPower_apply]
  have hCurtNonneg : 0 ≤ rt1.vreCurtail 0 t := (hF.2.2.2.2.2.2.2.1 0 t).1
  linarith

/-- Nonnegativity of scenario-`0` real-time re-dispatch cost on `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_rt_cost0_nonneg {S : ℕ}
    {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    {rt0 : RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2}
    (hRT : IsRealTimeFeasible sampleTwoBusMarket 0 da rt0) :
    0 ≤ rtRedispatchCost sampleTwoBusMarket da rt0 := by
  have hF := (isRealTimeFeasible_iff sampleTwoBusMarket 0 da rt0).mp hRT
  have hCom0 : ∀ t, da.commit 0 t = rt0.commit 0 t := fun t ↦ by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF.2.2.1 0 t
  rw [rtRedispatchCost_def]
  simp [sampleTwoBusMarket, sampleSlowGen, sampleFastGen, hCom0]
  have hU00 : 0 ≤ rt0.upRedispatch 0 0 := (hF.2.2.2.2.2.2.1 0 0).2.1
  have hU01 : 0 ≤ rt0.upRedispatch 0 1 := (hF.2.2.2.2.2.2.1 0 1).2.1
  have hU10 : 0 ≤ rt0.upRedispatch 1 0 := (hF.2.2.2.2.2.2.1 1 0).2.1
  have hU11 : 0 ≤ rt0.upRedispatch 1 1 := (hF.2.2.2.2.2.2.1 1 1).2.1
  have hS00 : 0 ≤ rt0.startCost 0 0 := (hF.2.2.2.2.2.2.1 0 0).1
  have hS01 : 0 ≤ rt0.startCost 0 1 := (hF.2.2.2.2.2.2.1 0 1).1
  have hS10 : 0 ≤ rt0.startCost 1 0 := (hF.2.2.2.2.2.2.1 1 0).1
  have hS11 : 0 ≤ rt0.startCost 1 1 := (hF.2.2.2.2.2.2.1 1 1).1
  have hL00 : 0 ≤ rt0.loadShed 0 0 := (hF.2.2.2.2.2.2.2.2 0 0).1
  have hL01 : 0 ≤ rt0.loadShed 0 1 := (hF.2.2.2.2.2.2.2.2 0 1).1
  have hL10 : 0 ≤ rt0.loadShed 1 0 := (hF.2.2.2.2.2.2.2.2 1 0).1
  have hL11 : 0 ≤ rt0.loadShed 1 1 := (hF.2.2.2.2.2.2.2.2 1 1).1
  linarith

/-- Universal system-cost lower bound `240 - 2 * (v 0 + v 1)` whenever `da` is lower-level
day-ahead optimal and `rt` is real-time feasible on `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_optDA_systemCost_ge {S : ℕ}
    {price qty : Fin 1 → Fin 2 → Fin S → ℝ}
    {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    {rt : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2}
    (hOpt : IsDayAheadOptimal sampleTwoBusMarket price qty da)
    (hRT : ∀ ω : Fin 2, IsRealTimeFeasible sampleTwoBusMarket ω da (rt ω)) :
    240 - 2 * ((∑ s : Fin S, da.vrePower 0 0 s) + (∑ s : Fin S, da.vrePower 0 1 s)) ≤
      systemCost sampleTwoBusMarket da rt := by
  obtain ⟨hG1, hCom0, hDA⟩ := sampleTwoBusMarket_da_opt_characterization hOpt
  have hRT0 := sampleTwoBusMarket_rt_cost0_nonneg (hRT 0)
  have hF1 := (isRealTimeFeasible_iff sampleTwoBusMarket 1 da (rt 1)).mp (hRT 1)
  have hPeriod1 : ∀ t : Fin 2,
      20 * (∑ s : Fin S, da.vrePower 0 t s) ≤
        12 * (rt 1).upRedispatch 0 t + (rt 1).startCost 0 t +
          (20 * (rt 1).upRedispatch 1 t + (rt 1).startCost 1 t) +
          (1000 * (rt 1).loadShed 0 t + 1000 * (rt 1).loadShed 1 t) := by
    intro t
    have hBal := sampleTwoBusMarket_rt_balance_one (hRT 1) t
    have hSlowCom : da.commit 0 t = (rt 1).commit 0 t := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 t
    have hSlowCap : rtGenPower da (rt 1) 0 t ≤ (rt 1).commit 0 t * 10 := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using (hF1.2.2.2.1 0 t).2
    have hFastDef : rtGenPower da (rt 1) 1 t =
        da.genPower 1 t + (rt 1).upRedispatch 1 t - (rt 1).downRedispatch 1 t :=
      rtGenPower_apply da (rt 1) 1 t
    have hDn1 : 0 ≤ (rt 1).downRedispatch 1 t := (hF1.2.2.2.2.2.2.1 1 t).2.2
    have hUp0 : 0 ≤ (rt 1).upRedispatch 0 t := (hF1.2.2.2.2.2.2.1 0 t).2.1
    have hUp1 : 0 ≤ (rt 1).upRedispatch 1 t := (hF1.2.2.2.2.2.2.1 1 t).2.1
    have hS0 : 0 ≤ (rt 1).startCost 0 t := (hF1.2.2.2.2.2.2.1 0 t).1
    have hS1 : 0 ≤ (rt 1).startCost 1 t := (hF1.2.2.2.2.2.2.1 1 t).1
    have hL0 : 0 ≤ (rt 1).loadShed 0 t := (hF1.2.2.2.2.2.2.2.2 0 t).1
    have hL1 : 0 ≤ (rt 1).loadShed 1 t := (hF1.2.2.2.2.2.2.2.2 1 t).1
    linarith [hG1 t, hCom0 t]
  have hCom0_0 : da.commit 0 0 = (rt 1).commit 0 0 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 0
  have hCom0_1 : da.commit 0 1 = (rt 1).commit 0 1 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 1
  have hRT1Expand :
      rtRedispatchCost sampleTwoBusMarket da (rt 1) =
        (12 * (rt 1).upRedispatch 0 0 + (rt 1).startCost 0 0 +
          (20 * (rt 1).upRedispatch 1 0 + (rt 1).startCost 1 0) +
          (1000 * (rt 1).loadShed 0 0 + 1000 * (rt 1).loadShed 1 0)) +
        (12 * (rt 1).upRedispatch 0 1 + (rt 1).startCost 0 1 +
          (20 * (rt 1).upRedispatch 1 1 + (rt 1).startCost 1 1) +
          (1000 * (rt 1).loadShed 0 1 + 1000 * (rt 1).loadShed 1 1)) := by
    simp [rtRedispatchCost_def, sampleTwoBusMarket, sampleSlowGen, sampleFastGen, hCom0_0, hCom0_1]
    ring
  rw [systemCost_def, Fin.sum_univ_two, hDA, hRT1Expand]
  simp only [sampleTwoBusMarket] at hRT0 ⊢
  linarith [hPeriod1 0, hPeriod1 1]

/-- Universal Stochastic Dispatch (`StD`) system-cost lower bound `160 ≤ systemCost` on
`sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_std_systemCost_ge {S : ℕ}
    {da : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S}
    {rt : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2}
    (hFeas : IsStDFeasible sampleTwoBusMarket da rt) :
    160 ≤ systemCost sampleTwoBusMarket da rt := by
  rcases hFeas with ⟨hDA, _, hRT⟩
  have hFDA := (isDayAheadFeasible_iff sampleTwoBusMarket da.vrePower da).mp hDA
  have hRT0 := sampleTwoBusMarket_rt_cost0_nonneg (hRT 0)
  have hF1 := (isRealTimeFeasible_iff sampleTwoBusMarket 1 da (rt 1)).mp (hRT 1)
  have hPeriodCost : ∀ t : Fin 2,
      80 ≤ (10 * da.genPower 0 t + da.commit 0 t * 20 + da.startCost 0 t +
          (100 * da.genPower 1 t + da.commit 1 t * 0 + da.startCost 1 t)) +
        (1 / 2 : ℝ) * ((12 * (rt 1).upRedispatch 0 t + (rt 1).startCost 0 t) +
          (20 * (rt 1).upRedispatch 1 t + (rt 1).startCost 1 t) +
          (1000 * (rt 1).loadShed 0 t + 1000 * (rt 1).loadShed 1 t)) := by
    intro t
    have hBal := sampleTwoBusMarket_rt_balance_one (hRT 1) t
    have hSlowCom : da.commit 0 t = (rt 1).commit 0 t := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 t
    have hSlowCap : rtGenPower da (rt 1) 0 t ≤ (rt 1).commit 0 t * 10 := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using (hF1.2.2.2.1 0 t).2
    have hSlowDef : rtGenPower da (rt 1) 0 t =
        da.genPower 0 t + (rt 1).upRedispatch 0 t - (rt 1).downRedispatch 0 t :=
      rtGenPower_apply da (rt 1) 0 t
    have hFastDef : rtGenPower da (rt 1) 1 t =
        da.genPower 1 t + (rt 1).upRedispatch 1 t - (rt 1).downRedispatch 1 t :=
      rtGenPower_apply da (rt 1) 1 t
    have hG0 : 0 ≤ da.genPower 0 t := by
      simpa [sampleTwoBusMarket, sampleSlowGen] using (hFDA.2.2.2.1 0 t).1
    have hG1 : 0 ≤ da.genPower 1 t := by
      simpa [sampleTwoBusMarket, sampleFastGen] using (hFDA.2.2.2.1 1 t).1
    have hComLe : da.commit 0 t ≤ 1 := (hFDA.2.2.2.2.1 0 t).2
    have hSD0 : 0 ≤ da.startCost 0 t := hFDA.2.2.2.2.2.2.1 0 t
    have hSD1 : 0 ≤ da.startCost 1 t := hFDA.2.2.2.2.2.2.1 1 t
    have hDn0 : 0 ≤ (rt 1).downRedispatch 0 t := (hF1.2.2.2.2.2.2.1 0 t).2.2
    have hDn1 : 0 ≤ (rt 1).downRedispatch 1 t := (hF1.2.2.2.2.2.2.1 1 t).2.2
    have hUp0 : 0 ≤ (rt 1).upRedispatch 0 t := (hF1.2.2.2.2.2.2.1 0 t).2.1
    have hUp1 : 0 ≤ (rt 1).upRedispatch 1 t := (hF1.2.2.2.2.2.2.1 1 t).2.1
    have hSR0 : 0 ≤ (rt 1).startCost 0 t := (hF1.2.2.2.2.2.2.1 0 t).1
    have hSR1 : 0 ≤ (rt 1).startCost 1 t := (hF1.2.2.2.2.2.2.1 1 t).1
    have hL0 : 0 ≤ (rt 1).loadShed 0 t := (hF1.2.2.2.2.2.2.2.2 0 t).1
    have hL1 : 0 ≤ (rt 1).loadShed 1 t := (hF1.2.2.2.2.2.2.2.2 1 t).1
    linarith
  have hCom0_0 : da.commit 0 0 = (rt 1).commit 0 0 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 0
  have hCom0_1 : da.commit 0 1 = (rt 1).commit 0 1 := by
    simpa [sampleTwoBusMarket, sampleSlowGen] using hF1.2.2.1 0 1
  rw [systemCost_def, Fin.sum_univ_two]
  simp [daActualCost_def, rtRedispatchCost_def, sampleTwoBusMarket,
    sampleSlowGen, sampleFastGen, hCom0_0, hCom0_1] at hRT0 ⊢
  linarith [hPeriodCost 0, hPeriodCost 1]

end LowerBounds

/-! ### 3. Attaining Witnesses for StD, BiD, and BiD-q -/

section StdAndBiDWitnesses

private def stdWitnessDA (S : ℕ) [NeZero S] : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S where
  genPower := fun _ _ ↦ 0
  vrePower := fun _ _ s ↦ if s = 0 then 10 else 0
  commit := fun i _ ↦ if i = 0 then 1 else 0
  startCost := fun _ _ ↦ 0
  angle := fun _ _ ↦ 0

private def stdWitnessRT : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2
  | 0 =>
      { upRedispatch := fun _ _ ↦ 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 0 then 1 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun _ _ ↦ 0 }
  | 1 =>
      { upRedispatch := fun i _ ↦ if i = 0 then 10 else 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 0 then 1 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun n _ ↦ if n = 0 then 10 else 0 }

private lemma stdWitness_isStDFeasible (S : ℕ) [NeZero S] :
    IsStDFeasible sampleTwoBusMarket (stdWitnessDA S) stdWitnessRT := by
  rw [isStDFeasible_iff]
  refine ⟨?_, fun _ _ ↦ ?_, fun ω ↦ ?_⟩
  · rw [isDayAheadFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun _ _ s ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [stdWitnessDA, sampleTwoBusMarket]
    · fin_cases e <;> norm_num [stdWitnessDA, sampleTwoBusMarket]
    · by_cases hs : s = 0 <;> simp [stdWitnessDA, hs]
    · fin_cases i <;> norm_num [stdWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> norm_num [stdWitnessDA]
    · fin_cases i <;> norm_num [stdWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> fin_cases t <;>
        norm_num [stdWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> fin_cases t <;>
        norm_num [stdWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  · simp [stdWitnessDA, sampleTwoBusMarket, sampleVreUnit]
  · fin_cases ω
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ by norm_num [stdWitnessRT, sampleTwoBusMarket],
        fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;> simp [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket]
      · fin_cases e <;> norm_num [stdWitnessRT, sampleTwoBusMarket]
      · fin_cases i <;> simp [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> fin_cases t <;>
          norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessRT]
      · fin_cases n <;> norm_num [stdWitnessRT, sampleTwoBusMarket]
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun e t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ by norm_num [stdWitnessRT, sampleTwoBusMarket],
        fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;> simp [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket]
      · fin_cases e <;> norm_num [stdWitnessRT, sampleTwoBusMarket]
      · fin_cases i <;> simp [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> fin_cases t <;>
          norm_num [stdWitnessDA, stdWitnessRT, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
      · fin_cases i <;> norm_num [stdWitnessRT]
      · fin_cases n <;> norm_num [stdWitnessRT, sampleTwoBusMarket]

private lemma stdWitness_systemCost (S : ℕ) [NeZero S] :
    systemCost sampleTwoBusMarket (stdWitnessDA S) stdWitnessRT = 160 := by
  rw [systemCost_def]
  simp [daActualCost_def, rtRedispatchCost_def, stdWitnessDA, stdWitnessRT,
    sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  norm_num

/-- Exact Stochastic Dispatch optimal expected system cost `S^{StD} = 160` on
`sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_stdOptVal (S : ℕ) [NeZero S] :
    stdOptVal sampleTwoBusMarket S = 160 := by
  have hLeast : IsLeast (stdCostSet sampleTwoBusMarket S) 160 :=
    ⟨⟨stdWitnessDA S, stdWitnessRT, stdWitness_isStDFeasible S, (stdWitness_systemCost S).symm⟩,
      by
        rintro z ⟨da, rt, hFeas, rfl⟩
        exact sampleTwoBusMarket_std_systemCost_ge hFeas⟩
  rw [stdOptVal_def]
  exact hLeast.csInf_eq

/-- Zero-price `10 MW` segment-`0` VRE bidding curve witness on `sampleTwoBusMarket`. -/
def bidWitnessCurve (S : ℕ) [NeZero S] : VreBidCurve (Fin 1) 2 S where
  price := fun _ _ _ ↦ 0
  qty := fun _ _ s ↦ if s = 0 then 10 else 0

/-- Optimal day-ahead dispatch witness for Problem `BiD` on `sampleTwoBusMarket` (`10 MW` VRE in
segment `0`, zero conventional dispatch). -/
def bidWitnessDA (S : ℕ) [NeZero S] : DayAheadDispatch (Fin 2) (Fin 2) (Fin 1) 2 S where
  genPower := fun _ _ ↦ 0
  vrePower := fun _ _ s ↦ if s = 0 then 10 else 0
  commit := fun _ _ ↦ 0
  startCost := fun _ _ ↦ 0
  angle := fun _ _ ↦ 0

/-- Definitional equality for `bidWitnessDA`. -/
lemma bidWitnessDA_def (S : ℕ) [NeZero S] :
    bidWitnessDA S =
      { genPower := fun _ _ ↦ 0, vrePower := fun _ _ s ↦ if s = 0 then 10 else 0,
        commit := fun _ _ ↦ 0, startCost := fun _ _ ↦ 0, angle := fun _ _ ↦ 0 } := rfl

/-- Optimal scenario-indexed real-time re-dispatch witness for Problem `BiD` on
`sampleTwoBusMarket`. -/
def bidWitnessRT : Fin 2 → RealTimeDispatch (Fin 2) (Fin 2) (Fin 1) 2
  | 0 =>
      { upRedispatch := fun _ _ ↦ 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun _ _ ↦ 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun _ _ ↦ 0 }
  | 1 =>
      { upRedispatch := fun i _ ↦ if i = 1 then 10 else 0
        downRedispatch := fun _ _ ↦ 0
        commit := fun i _ ↦ if i = 1 then 1 else 0
        startCost := fun _ _ ↦ 0
        vreCurtail := fun _ _ ↦ 0
        loadShed := fun _ _ ↦ 0
        angle := fun _ _ ↦ 0 }

/-- Lower-level DAM optimality of `bidWitnessDA S` under any nonnegative bidding prices `price`
bounded above by the slow-start marginal cost `12 $/MWh` when offering `10 MW` in segment `0`. -/
theorem bidWitnessDA_isDayAheadOptimal (S : ℕ) [NeZero S]
    (price : Fin 1 → Fin 2 → Fin S → ℝ)
    (hPriceNonneg : ∀ k t s, 0 ≤ price k t s) (hPriceLe : ∀ t : Fin 2, price 0 t 0 ≤ 12) :
    IsDayAheadOptimal sampleTwoBusMarket price (fun _ _ s ↦ if s = 0 then 10 else 0)
      (bidWitnessDA S) := by
  rw [isDayAheadOptimal_iff]
  refine ⟨?_, fun da' hda' ↦ ?_⟩
  · rw [isDayAheadFeasible_iff]
    refine ⟨fun n t ↦ ?_, fun _ _ ↦ by simp [bidWitnessDA, sampleTwoBusMarket],
      fun _ _ s ↦ ?_, fun i t ↦ ?_, fun _ _ ↦ by norm_num [bidWitnessDA],
      fun i t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
      fin_cases n <;> simp [bidWitnessDA, sampleTwoBusMarket]
    · by_cases hs : s = 0 <;> simp [bidWitnessDA, hs]
    · fin_cases i <;> norm_num [bidWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> norm_num [bidWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> fin_cases t <;>
        norm_num [bidWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
    · fin_cases i <;> fin_cases t <;>
        norm_num [bidWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  · have hCost0 : daBidCost sampleTwoBusMarket price (bidWitnessDA S) =
        price 0 0 0 * 10 + price 0 1 0 * 10 := by
      rw [daBidCost_def]
      simp [bidWitnessDA, sampleTwoBusMarket, sampleSlowGen, sampleFastGen, Fin.sum_univ_two]
    have hF' := (isDayAheadFeasible_iff sampleTwoBusMarket
      (fun _ _ s ↦ if s = 0 then 10 else 0) da').mp hda'
    have hOtherZero : ∀ t : Fin 2, ∀ s : Fin S, s ≠ 0 → da'.vrePower 0 t s = 0 := by
      intro t s hs
      have hB := hF'.2.2.1 0 t s
      simp only [hs, ↓reduceIte] at hB
      exact le_antisymm hB.2 hB.1
    have hVreSumEq : ∀ t : Fin 2, (∑ s : Fin S, da'.vrePower 0 t s) = da'.vrePower 0 t 0 := by
      intro t
      exact Finset.sum_eq_single 0 (fun s _ hs ↦ hOtherZero t s hs)
        (fun h ↦ False.elim (h (Finset.mem_univ 0)))
    have hV00 : da'.vrePower 0 0 0 ≤ 10 := by simpa using (hF'.2.2.1 0 0 0).2
    have hV01 : da'.vrePower 0 1 0 ≤ 10 := by simpa using (hF'.2.2.1 0 1 0).2
    have hTermLe : ∀ t : Fin 2,
        price 0 t 0 * da'.vrePower 0 t 0 ≤ ∑ s : Fin S, price 0 t s * da'.vrePower 0 t s := by
      intro t
      exact Finset.single_le_sum
        (fun s _ ↦ mul_nonneg (hPriceNonneg 0 t s) (hF'.2.2.1 0 t s).1) (Finset.mem_univ 0)
    have hL0 := sampleTwoBusMarket_daActualCost_ge hda' 0
    have hL1 := sampleTwoBusMarket_daActualCost_ge hda' 1
    rw [hVreSumEq 0] at hL0
    rw [hVreSumEq 1] at hL1
    have hMargin0 : 0 ≤ (12 - price 0 0 0) * (10 - da'.vrePower 0 0 0) :=
      mul_nonneg (sub_nonneg.mpr (hPriceLe 0)) (sub_nonneg.mpr hV00)
    have hMargin1 : 0 ≤ (12 - price 0 1 0) * (10 - da'.vrePower 0 1 0) :=
      mul_nonneg (sub_nonneg.mpr (hPriceLe 1)) (sub_nonneg.mpr hV01)
    rw [hCost0, daBidCost_eq_vre_add_daActualCost, daActualCost_def]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      sampleTwoBusMarket, sampleSlowGen, sampleFastGen] at hL0 hL1 ⊢
    norm_num at hL0 hL1 ⊢
    have hVreTot : price 0 0 0 * da'.vrePower 0 0 0 + price 0 1 0 * da'.vrePower 0 1 0 ≤
        (∑ s : Fin S, price 0 0 s * da'.vrePower 0 0 s) +
          ∑ s : Fin S, price 0 1 s * da'.vrePower 0 1 s :=
      add_le_add (hTermLe 0) (hTermLe 1)
    linarith

/-- Joint bilevel feasibility of `(bidWitnessCurve S, bidWitnessDA S, bidWitnessRT)` on
`sampleTwoBusMarket`. -/
theorem bidWitness_isBiDFeasible (S : ℕ) [NeZero S] :
    IsBiDFeasible sampleTwoBusMarket (bidWitnessCurve S) (bidWitnessDA S) bidWitnessRT := by
  rw [isBiDFeasible_iff]
  refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ s ↦ ?_, fun _ _ ↦ ?_⟩,
    bidWitnessDA_isDayAheadOptimal S _ (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num [bidWitnessCurve]),
    fun ω ↦ ?_⟩
  · by_cases hs : s = 0 <;> simp [bidWitnessCurve, hs]
  · simp [bidWitnessCurve, sampleTwoBusMarket, sampleVreUnit]
  · fin_cases ω
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun _ _ ↦ by simp [bidWitnessRT, sampleTwoBusMarket],
        fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun _ _ ↦ by norm_num [bidWitnessRT],
        fun _ _ ↦ by norm_num [bidWitnessRT, sampleTwoBusMarket],
        fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;> simp [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket]
      · fin_cases i <;> simp [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> fin_cases t <;>
          norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
      · fin_cases n <;> norm_num [bidWitnessRT, sampleTwoBusMarket]
    · rw [isRealTimeFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun _ _ ↦ by simp [bidWitnessRT, sampleTwoBusMarket],
        fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i _ ↦ by fin_cases i <;> norm_num [bidWitnessRT],
        fun _ _ ↦ by norm_num [bidWitnessRT, sampleTwoBusMarket],
        fun n t ↦ ?_⟩
      · rw [sampleTwoBusMarket_sum_gen, sampleTwoBusMarket_sum_vre, sampleTwoBusMarket_dcNetFlow]
        fin_cases n <;> simp [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket]
      · fin_cases i <;> simp [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen,
          sampleFastGen]
      · fin_cases i <;> fin_cases t <;>
          norm_num [bidWitnessDA, bidWitnessRT, sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
      · fin_cases n <;> norm_num [bidWitnessRT, sampleTwoBusMarket]

/-- Expected two-settlement system cost of `(bidWitnessDA S, bidWitnessRT)` equals `200`. -/
theorem bidWitness_systemCost (S : ℕ) [NeZero S] :
    systemCost sampleTwoBusMarket (bidWitnessDA S) bidWitnessRT = 200 := by
  rw [systemCost_def]
  simp [daActualCost_def, rtRedispatchCost_def, bidWitnessDA, bidWitnessRT,
    sampleTwoBusMarket, sampleSlowGen, sampleFastGen]
  norm_num

/-- Exact Bilevel Bidding optimal expected system cost `S^{BiD} = 200` on `sampleTwoBusMarket`. -/
theorem sampleTwoBusMarket_bidOptVal (S : ℕ) [NeZero S] :
    bidOptVal sampleTwoBusMarket S = 200 := by
  have hLeast : IsLeast (bidCostSet sampleTwoBusMarket S) 200 :=
    ⟨⟨bidWitnessCurve S, bidWitnessDA S, bidWitnessRT, bidWitness_isBiDFeasible S,
      (bidWitness_systemCost S).symm⟩, by
        rintro z ⟨b, da, rt, hFeas, rfl⟩
        have hF := (isDayAheadFeasible_iff sampleTwoBusMarket b.qty da).mp hFeas.2.1.1
        have hV0 : ∑ s : Fin S, da.vrePower 0 0 s ≤ 10 :=
          (Finset.sum_le_sum fun s _ ↦ (hF.2.2.1 0 0 s).2).trans
            (by simpa [sampleTwoBusMarket, sampleVreUnit] using hFeas.1.2.2.2 0 0)
        have hV1 : ∑ s : Fin S, da.vrePower 0 1 s ≤ 10 :=
          (Finset.sum_le_sum fun s _ ↦ (hF.2.2.1 0 1 s).2).trans
            (by simpa [sampleTwoBusMarket, sampleVreUnit] using hFeas.1.2.2.2 0 1)
        linarith [sampleTwoBusMarket_optDA_systemCost_ge hFeas.2.1 hFeas.2.2]⟩
  rw [bidOptVal_def]
  exact hLeast.csInf_eq

/-- Exact single-segment quantity-only Bilevel optimal expected system cost `S^{BiD-q} = 200` on
`sampleTwoBusMarket`, illustrating Theorem 1. -/
theorem sampleTwoBusMarket_bidQOptVal :
    bidQOptVal sampleTwoBusMarket = 200 := by
  rw [← bidOptVal_eq_bidQOptVal sampleTwoBusMarket (S := 2)]
  exact sampleTwoBusMarket_bidOptVal 2

end StdAndBiDWitnesses

end Papers.arxiv_2501_18732
