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

public import Papers.arxiv_2501_18732.MarketParameters

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Day-Ahead and Real-Time Market Clearing Models (`arXiv:2501.18732v2`, Section 2)

Formalizes the deterministic day-ahead market (DAM) clearing problem,
scenario-indexed real-time market (RTM) re-dispatch problem, expected
two-settlement system cost, non-VRE dispatch invariance lemmas, and global nodal power conservation
across symmetric DC transmission networks from Section 2.2--2.3 of Zhao, Delikaraoglou, Dvorkin,
Lamadrid L., and Botterud (`arXiv:2501.18732v2`).

## Main declarations

- `Papers.arxiv_2501_18732.DayAheadDispatch`, `Papers.arxiv_2501_18732.RealTimeDispatch`:
  day-ahead and scenario-contingent real-time decision variable structures.
- `Papers.arxiv_2501_18732.dcNetFlow`, `Papers.arxiv_2501_18732.daBidCost`,
  `Papers.arxiv_2501_18732.daActualCost`, `Papers.arxiv_2501_18732.IsDayAheadFeasible`,
  `Papers.arxiv_2501_18732.IsDayAheadOptimal`: day-ahead market clearing objective and
  constraints.
- `Papers.arxiv_2501_18732.rtGenPower`, `Papers.arxiv_2501_18732.rtRedispatchCost`,
  `Papers.arxiv_2501_18732.IsRealTimeFeasible`, `Papers.arxiv_2501_18732.systemCost`:
  real-time re-dispatch objective, constraints, and expected two-settlement system cost.
- `Papers.arxiv_2501_18732.rtRedispatchCost_congr_nonVre`,
  `Papers.arxiv_2501_18732.isRealTimeFeasible_congr_nonVre`,
  `Papers.arxiv_2501_18732.daActualCost_congr_nonVre`: invariance of real-time feasibility,
  real-time re-dispatch cost, and actual day-ahead cost under VRE segment and voltage angle
  changes preserving conventional dispatch, commitment, and start-up costs.
- `Papers.arxiv_2501_18732.TwoSettlementMarket.IsSymmetricLines`,
  `Papers.arxiv_2501_18732.sum_dcNetFlow_eq_zero`,
  `Papers.arxiv_2501_18732.sum_daGen_add_vre_eq_sum_daLoad`,
  `Papers.arxiv_2501_18732.sum_rtGen_add_vre_eq_sum_rtLoad`: nodal DC power flow conservation
  across symmetric transmission networks in day-ahead and real-time markets.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 2.2 (`\label{prob:DA}`, `\eqref{eq:dabalance}`--`\eqref{eq:darp_b}`):
    `DayAheadDispatch`, `daBidCost`, `daActualCost`, `IsDayAheadFeasible`, `IsDayAheadOptimal`.
  - Section 2.3 (`\label{prob:RT}`, `\eqref{eq:rtbalance}`--`\eqref{eq:rtlost}`):
    `RealTimeDispatch`, `rtGenPower`, `rtRedispatchCost`, `IsRealTimeFeasible`, `systemCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Optimization

/-! ### 1. Day-Ahead and Real-Time Market Dispatch Models -/

section MarketClearing

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-- Day-ahead market (DAM) decision variables `\Phi^{DA}` for an `S`-segment VRE curve. -/
@[ext]
structure DayAheadDispatch (Bus Gen Vre : Type*) (T S : ℕ) where
  /-- Day-ahead conventional unit generation `p_{i,t}^C` (MW). -/
  genPower : Gen → Fin T → ℝ
  /-- Day-ahead VRE generation `p_{k,t,s}^W` dispatched in segment `s` (MW). -/
  vrePower : Vre → Fin T → Fin S → ℝ
  /-- Relaxed day-ahead commitment status `u_{i,t}^{DA} ∈ [0, 1]`. -/
  commit : Gen → Fin T → ℝ
  /-- Day-ahead start-up cost `c_{i,t}^{DA}` ($). -/
  startCost : Gen → Fin T → ℝ
  /-- Day-ahead bus voltage angle `\delta_{n,t}^{DA}` (rad). -/
  angle : Bus → Fin T → ℝ

/-- Real-time market (RTM) re-dispatch decision variables `\Phi_\omega^{RT}` for a scenario. -/
@[ext]
structure RealTimeDispatch (Bus Gen Vre : Type*) (T : ℕ) where
  /-- Real-time upward re-dispatch `r_{i,t,ω}^U` of conventional unit `i` (MW). -/
  upRedispatch : Gen → Fin T → ℝ
  /-- Real-time downward re-dispatch `r_{i,t,ω}^D` of conventional unit `i` (MW). -/
  downRedispatch : Gen → Fin T → ℝ
  /-- Real-time commitment status `u_{i,t,ω}^{RT}` of conventional unit `i`. -/
  commit : Gen → Fin T → ℝ
  /-- Real-time incremental start-up cost `c_{i,t,ω}^{RT}` ($). -/
  startCost : Gen → Fin T → ℝ
  /-- Real-time VRE power curtailment `p_{k,t,ω}^{W,cr}` (MW). -/
  vreCurtail : Vre → Fin T → ℝ
  /-- Real-time load shedding `l_{n,t,ω}^{sh}` (MW). -/
  loadShed : Bus → Fin T → ℝ
  /-- Real-time bus voltage angle `\delta_{n,t,ω}^{RT}` (rad). -/
  angle : Bus → Fin T → ℝ

/-- Net DC power flow exported out of bus `n` at period `t` for bus voltage angles `angle`. -/
noncomputable def dcNetFlow [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (angle : Bus → Fin T → ℝ) (n : Bus) (t : Fin T) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
    (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e

/-- Definitional equality for `dcNetFlow`. -/
lemma dcNetFlow_def [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (angle : Bus → Fin T → ℝ) (n : Bus) (t : Fin T) :
    dcNetFlow M angle n t =
      ∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e := rfl

@[simp, grind =]
lemma dcNetFlow_apply [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (angle : Bus → Fin T → ℝ) (n : Bus) (t : Fin T) :
    dcNetFlow M angle n t =
      ∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e := rfl

/-- Day-ahead market objective `f^{DA}(\Phi^{DA})` including VRE bidding costs and conventional
variable, no-load, and start-up costs. -/
def daBidCost [Fintype Gen] [Fintype Vre]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) : ℝ :=
  (∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da.vrePower k t s) +
    ∑ t : Fin T, ∑ i : Gen,
      ((M.gen i).varCost * da.genPower i t +
        da.commit i t * (M.gen i).noLoadCost + da.startCost i t)

/-- Definitional equality for `daBidCost`. -/
lemma daBidCost_def [Fintype Gen] [Fintype Vre]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    daBidCost M price da =
      (∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da.vrePower k t s) +
        ∑ t : Fin T, ∑ i : Gen,
          ((M.gen i).varCost * da.genPower i t +
            da.commit i t * (M.gen i).noLoadCost + da.startCost i t) := rfl

/-- Actual day-ahead generation cost `f_0^{DA}(\Phi^{DA})` excluding VRE bidding payments
(reflecting zero true marginal cost of VRE). -/
def daActualCost [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S) : ℝ :=
  ∑ t : Fin T, ∑ i : Gen,
    ((M.gen i).varCost * da.genPower i t +
      da.commit i t * (M.gen i).noLoadCost + da.startCost i t)

/-- Definitional equality for `daActualCost`. -/
lemma daActualCost_def [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S) :
    daActualCost M da =
      ∑ t : Fin T, ∑ i : Gen,
        ((M.gen i).varCost * da.genPower i t +
          da.commit i t * (M.gen i).noLoadCost + da.startCost i t) := rfl

@[simp, grind =]
lemma daBidCost_eq_vre_add_daActualCost [Fintype Gen] [Fintype Vre]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    daBidCost M price da =
      (∑ t : Fin T, ∑ k : Vre, ∑ s : Fin S, price k t s * da.vrePower k t s) +
        daActualCost M da := rfl

/-- Under zero VRE bidding prices, `daBidCost` reduces to `daActualCost`. -/
lemma daBidCost_zero [Fintype Gen] [Fintype Vre]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S) :
    daBidCost M 0 da = daActualCost M da := by
  simp [daBidCost_eq_vre_add_daActualCost]

/-- Day-ahead market feasible set `\mathcal{X}^{DA}(W)` defined by nodal power balance, DC line
flow capacities, VRE segment bid limits, conventional generation limits, relaxed unit commitment,
start-up costs, and ramping constraints. -/
def IsDayAheadFeasible [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) : Prop :=
  (∀ n t,
    (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), da.genPower i t) +
      (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
        ∑ s : Fin S, da.vrePower k t s) -
      M.daLoad n t - dcNetFlow M da.angle n t = 0) ∧
    (∀ e t,
      - M.lineCap e ≤ (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ∧
      (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ≤ M.lineCap e) ∧
    (∀ k t s, 0 ≤ da.vrePower k t s ∧ da.vrePower k t s ≤ qty k t s) ∧
    (∀ i t,
      da.commit i t * (M.gen i).minPower ≤ da.genPower i t ∧
      da.genPower i t ≤ da.commit i t * (M.gen i).maxPower) ∧
    (∀ i t, 0 ≤ da.commit i t ∧ da.commit i t ≤ 1) ∧
    (∀ i t,
      (M.gen i).startUpCost *
        (da.commit i t - prevSeries (M.gen i).initCommit (da.commit i) t) ≤ da.startCost i t) ∧
    (∀ i t, 0 ≤ da.startCost i t) ∧
    (∀ i t,
      - prevSeries (M.gen i).initCommit (da.commit i) t * (M.gen i).rampDown ≤
        da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t) ∧
    (∀ i t,
      da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t ≤
        da.commit i t * (M.gen i).rampUp)

/-- Definitional equality for `IsDayAheadFeasible`. -/
lemma isDayAheadFeasible_def [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadFeasible M qty da =
      ((∀ n t,
        (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), da.genPower i t) +
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            ∑ s : Fin S, da.vrePower k t s) -
          M.daLoad n t - dcNetFlow M da.angle n t = 0) ∧
        (∀ e t,
          - M.lineCap e ≤
            (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ∧
          (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ≤
            M.lineCap e) ∧
        (∀ k t s, 0 ≤ da.vrePower k t s ∧ da.vrePower k t s ≤ qty k t s) ∧
        (∀ i t,
          da.commit i t * (M.gen i).minPower ≤ da.genPower i t ∧
          da.genPower i t ≤ da.commit i t * (M.gen i).maxPower) ∧
        (∀ i t, 0 ≤ da.commit i t ∧ da.commit i t ≤ 1) ∧
        (∀ i t,
          (M.gen i).startUpCost *
            (da.commit i t - prevSeries (M.gen i).initCommit (da.commit i) t) ≤
              da.startCost i t) ∧
        (∀ i t, 0 ≤ da.startCost i t) ∧
        (∀ i t,
          - prevSeries (M.gen i).initCommit (da.commit i) t * (M.gen i).rampDown ≤
            da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t) ∧
        (∀ i t,
          da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t ≤
            da.commit i t * (M.gen i).rampUp)) := rfl

@[simp, grind =]
lemma isDayAheadFeasible_iff [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadFeasible M qty da ↔
      (∀ n t,
        (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), da.genPower i t) +
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            ∑ s : Fin S, da.vrePower k t s) -
          M.daLoad n t - dcNetFlow M da.angle n t = 0) ∧
        (∀ e t,
          - M.lineCap e ≤
            (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ∧
          (da.angle (M.sendBus e) t - da.angle (M.recvBus e) t) / M.reactance e ≤
            M.lineCap e) ∧
        (∀ k t s, 0 ≤ da.vrePower k t s ∧ da.vrePower k t s ≤ qty k t s) ∧
        (∀ i t,
          da.commit i t * (M.gen i).minPower ≤ da.genPower i t ∧
          da.genPower i t ≤ da.commit i t * (M.gen i).maxPower) ∧
        (∀ i t, 0 ≤ da.commit i t ∧ da.commit i t ≤ 1) ∧
        (∀ i t,
          (M.gen i).startUpCost *
            (da.commit i t - prevSeries (M.gen i).initCommit (da.commit i) t) ≤
              da.startCost i t) ∧
        (∀ i t, 0 ≤ da.startCost i t) ∧
        (∀ i t,
          - prevSeries (M.gen i).initCommit (da.commit i) t * (M.gen i).rampDown ≤
            da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t) ∧
        (∀ i t,
          da.genPower i t - prevSeries (M.gen i).initPower (da.genPower i) t ≤
            da.commit i t * (M.gen i).rampUp) := Iff.rfl

/-- Lower-level day-ahead market clearing optimality: `da` is day-ahead feasible under `qty`
and minimizes `daBidCost M price` over `\mathcal{X}^{DA}(qty)`. -/
def IsDayAheadOptimal [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) : Prop :=
  IsDayAheadFeasible M qty da ∧
    ∀ da', IsDayAheadFeasible M qty da' → daBidCost M price da ≤ daBidCost M price da'

/-- Definitional equality for `IsDayAheadOptimal`. -/
lemma isDayAheadOptimal_def [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadOptimal M price qty da =
      (IsDayAheadFeasible M qty da ∧
        ∀ da', IsDayAheadFeasible M qty da' → daBidCost M price da ≤ daBidCost M price da') := rfl

@[simp, grind =]
lemma isDayAheadOptimal_iff [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadOptimal M price qty da ↔
      IsDayAheadFeasible M qty da ∧
        ∀ da', IsDayAheadFeasible M qty da' → daBidCost M price da ≤ daBidCost M price da' :=
  Iff.rfl

/-- Real-time conventional generation output `p_{i,t}^C + r_{i,t,ω}^U - r_{i,t,ω}^D` (MW). -/
def rtGenPower (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) (i : Gen) (t : Fin T) : ℝ :=
  da.genPower i t + rt.upRedispatch i t - rt.downRedispatch i t

/-- Definitional equality for `rtGenPower`. -/
lemma rtGenPower_def (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) (i : Gen) (t : Fin T) :
    rtGenPower da rt i t = da.genPower i t + rt.upRedispatch i t - rt.downRedispatch i t := rfl

@[simp, grind =]
lemma rtGenPower_apply (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) (i : Gen) (t : Fin T) :
    rtGenPower da rt i t = da.genPower i t + rt.upRedispatch i t - rt.downRedispatch i t := rfl

/-- Real-time re-dispatch objective `f_\omega^{RT}(\Phi_\omega^{RT}, \Phi^{DA})` including
upward/downward re-dispatch costs, incremental no-load and start-up costs, and load shedding
penalties. -/
def rtRedispatchCost [Fintype Bus] [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S) (rt : RealTimeDispatch Bus Gen Vre T) : ℝ :=
  (∑ i : Gen, ∑ t : Fin T,
    ((M.gen i).upRedispatchCost * rt.upRedispatch i t -
      (M.gen i).downRedispatchCost * rt.downRedispatch i t +
      (M.gen i).noLoadCost * (rt.commit i t - da.commit i t) + rt.startCost i t)) +
    ∑ n : Bus, ∑ t : Fin T, M.voll * rt.loadShed n t

/-- Definitional equality for `rtRedispatchCost`. -/
lemma rtRedispatchCost_def [Fintype Bus] [Fintype Gen]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S) (rt : RealTimeDispatch Bus Gen Vre T) :
    rtRedispatchCost M da rt =
      (∑ i : Gen, ∑ t : Fin T,
        ((M.gen i).upRedispatchCost * rt.upRedispatch i t -
          (M.gen i).downRedispatchCost * rt.downRedispatch i t +
          (M.gen i).noLoadCost * (rt.commit i t - da.commit i t) + rt.startCost i t)) +
        ∑ n : Bus, ∑ t : Fin T, M.voll * rt.loadShed n t := rfl

/-- Real-time market feasible set `\mathcal{X}_\omega^{RT}(\Phi^{DA})` for scenario `\omega`. -/
def IsRealTimeFeasible [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (ω : Scenario) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) : Prop :=
  (∀ n t,
    (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), rtGenPower da rt i t) +
      (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
        (M.rtVre k t ω - rt.vreCurtail k t)) -
      dcNetFlow M rt.angle n t = M.rtLoad n t ω - rt.loadShed n t) ∧
    (∀ e t,
      - M.lineCap e ≤ (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ∧
      (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ≤ M.lineCap e) ∧
    (∀ i t,
      if (M.gen i).isFastStart then da.commit i t ≤ rt.commit i t ∧ rt.commit i t ≤ 1
      else da.commit i t = rt.commit i t) ∧
    (∀ i t,
      - rt.commit i t * (M.gen i).minPower ≤ rtGenPower da rt i t ∧
      rtGenPower da rt i t ≤ rt.commit i t * (M.gen i).maxPower) ∧
    (∀ i t,
      (M.gen i).startUpCost *
        (rt.commit i t - prevSeries (M.gen i).initCommit (rt.commit i) t) ≤
          rt.startCost i t + da.startCost i t) ∧
    (∀ i t,
      - prevSeries (M.gen i).initCommit (rt.commit i) t * (M.gen i).rampDown ≤
        rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ∧
      rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ≤
        rt.commit i t * (M.gen i).rampUp) ∧
    (∀ i t, 0 ≤ rt.startCost i t ∧ 0 ≤ rt.upRedispatch i t ∧ 0 ≤ rt.downRedispatch i t) ∧
    (∀ k t, 0 ≤ rt.vreCurtail k t ∧ rt.vreCurtail k t ≤ M.rtVre k t ω) ∧
    (∀ n t, 0 ≤ rt.loadShed n t ∧ rt.loadShed n t ≤ M.rtLoad n t ω)

/-- Definitional equality for `IsRealTimeFeasible`. -/
lemma isRealTimeFeasible_def [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (ω : Scenario) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) :
    IsRealTimeFeasible M ω da rt =
      ((∀ n t,
        (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), rtGenPower da rt i t) +
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            (M.rtVre k t ω - rt.vreCurtail k t)) -
          dcNetFlow M rt.angle n t = M.rtLoad n t ω - rt.loadShed n t) ∧
        (∀ e t,
          - M.lineCap e ≤
            (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ∧
          (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ≤
            M.lineCap e) ∧
        (∀ i t,
          if (M.gen i).isFastStart then da.commit i t ≤ rt.commit i t ∧ rt.commit i t ≤ 1
          else da.commit i t = rt.commit i t) ∧
        (∀ i t,
          - rt.commit i t * (M.gen i).minPower ≤ rtGenPower da rt i t ∧
          rtGenPower da rt i t ≤ rt.commit i t * (M.gen i).maxPower) ∧
        (∀ i t,
          (M.gen i).startUpCost *
            (rt.commit i t - prevSeries (M.gen i).initCommit (rt.commit i) t) ≤
              rt.startCost i t + da.startCost i t) ∧
        (∀ i t,
          - prevSeries (M.gen i).initCommit (rt.commit i) t * (M.gen i).rampDown ≤
            rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ∧
          rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ≤
            rt.commit i t * (M.gen i).rampUp) ∧
        (∀ i t, 0 ≤ rt.startCost i t ∧ 0 ≤ rt.upRedispatch i t ∧ 0 ≤ rt.downRedispatch i t) ∧
        (∀ k t, 0 ≤ rt.vreCurtail k t ∧ rt.vreCurtail k t ≤ M.rtVre k t ω) ∧
        (∀ n t, 0 ≤ rt.loadShed n t ∧ rt.loadShed n t ≤ M.rtLoad n t ω)) := rfl

@[simp, grind =]
lemma isRealTimeFeasible_iff [Fintype Gen] [Fintype Vre] [Fintype Line] [DecidableEq Bus]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (ω : Scenario) (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : RealTimeDispatch Bus Gen Vre T) :
    IsRealTimeFeasible M ω da rt ↔
      (∀ n t,
        (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), rtGenPower da rt i t) +
          (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            (M.rtVre k t ω - rt.vreCurtail k t)) -
          dcNetFlow M rt.angle n t = M.rtLoad n t ω - rt.loadShed n t) ∧
        (∀ e t,
          - M.lineCap e ≤
            (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ∧
          (rt.angle (M.sendBus e) t - rt.angle (M.recvBus e) t) / M.reactance e ≤
            M.lineCap e) ∧
        (∀ i t,
          if (M.gen i).isFastStart then da.commit i t ≤ rt.commit i t ∧ rt.commit i t ≤ 1
          else da.commit i t = rt.commit i t) ∧
        (∀ i t,
          - rt.commit i t * (M.gen i).minPower ≤ rtGenPower da rt i t ∧
          rtGenPower da rt i t ≤ rt.commit i t * (M.gen i).maxPower) ∧
        (∀ i t,
          (M.gen i).startUpCost *
            (rt.commit i t - prevSeries (M.gen i).initCommit (rt.commit i) t) ≤
              rt.startCost i t + da.startCost i t) ∧
        (∀ i t,
          - prevSeries (M.gen i).initCommit (rt.commit i) t * (M.gen i).rampDown ≤
            rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ∧
          rtGenPower da rt i t - prevSeries (M.gen i).initPower (rtGenPower da rt i) t ≤
            rt.commit i t * (M.gen i).rampUp) ∧
        (∀ i t, 0 ≤ rt.startCost i t ∧ 0 ≤ rt.upRedispatch i t ∧ 0 ≤ rt.downRedispatch i t) ∧
        (∀ k t, 0 ≤ rt.vreCurtail k t ∧ rt.vreCurtail k t ≤ M.rtVre k t ω) ∧
        (∀ n t, 0 ≤ rt.loadShed n t ∧ rt.loadShed n t ≤ M.rtLoad n t ω) := Iff.rfl

/-- Expected two-settlement system cost `f_0^{DA}(\Phi^{DA}) + \mathbb{E}_\omega[f_\omega^{RT}]`
across the day-ahead and real-time stages. -/
def systemCost [Fintype Bus] [Fintype Gen] [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) : ℝ :=
  daActualCost M da + ∑ ω : Scenario, M.prob ω * rtRedispatchCost M da (rt ω)

/-- Definitional equality for `systemCost`. -/
lemma systemCost_def [Fintype Bus] [Fintype Gen] [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    systemCost M da rt =
      daActualCost M da + ∑ ω : Scenario, M.prob ω * rtRedispatchCost M da (rt ω) := rfl

@[simp, grind =]
lemma systemCost_eq_add_scenarioExpectation [Fintype Bus] [Fintype Gen] [Fintype Scenario]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (da : DayAheadDispatch Bus Gen Vre T S)
    (rt : Scenario → RealTimeDispatch Bus Gen Vre T) :
    systemCost M da rt =
      daActualCost M da +
        scenarioExpectation M.prob (fun ω ↦ rtRedispatchCost M da (rt ω)) := by
  simp [systemCost_def, scenarioExpectation_apply]

/-- Real-time re-dispatch cost depends on the day-ahead schedule only through `commit`. -/
lemma rtRedispatchCost_congr_nonVre [Fintype Bus] [Fintype Gen] {S' : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {da₁ : DayAheadDispatch Bus Gen Vre T S} {da₂ : DayAheadDispatch Bus Gen Vre T S'}
    (hCom : da₁.commit = da₂.commit)
    (rt : RealTimeDispatch Bus Gen Vre T) :
    rtRedispatchCost M da₁ rt = rtRedispatchCost M da₂ rt := by
  simp [rtRedispatchCost_def, hCom]

/-- Real-time feasibility depends on the day-ahead schedule only through `genPower`, `commit`, and
`startCost` (independent of VRE segment dispatches and day-ahead bus voltage angles). -/
lemma isRealTimeFeasible_congr_nonVre [Fintype Gen] [Fintype Vre] [Fintype Line]
    [DecidableEq Bus] {S' : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (ω : Scenario)
    {da₁ : DayAheadDispatch Bus Gen Vre T S} {da₂ : DayAheadDispatch Bus Gen Vre T S'}
    (hGen : da₁.genPower = da₂.genPower) (hCom : da₁.commit = da₂.commit)
    (hStart : da₁.startCost = da₂.startCost) (rt : RealTimeDispatch Bus Gen Vre T) :
    IsRealTimeFeasible M ω da₁ rt ↔ IsRealTimeFeasible M ω da₂ rt := by
  have hRtGen : rtGenPower da₁ rt = rtGenPower da₂ rt := by
    funext i t
    simp [rtGenPower_apply, hGen]
  rw [isRealTimeFeasible_iff, isRealTimeFeasible_iff, hRtGen, hCom, hStart]

/-- Actual day-ahead cost depends on the day-ahead schedule only through `genPower`, `commit`, and
`startCost`. -/
lemma daActualCost_congr_nonVre [Fintype Gen] {S' : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {da₁ : DayAheadDispatch Bus Gen Vre T S} {da₂ : DayAheadDispatch Bus Gen Vre T S'}
    (hGen : da₁.genPower = da₂.genPower) (hCom : da₁.commit = da₂.commit)
    (hStart : da₁.startCost = da₂.startCost) :
    daActualCost M da₁ = daActualCost M da₂ := by
  simp [daActualCost_def, hGen, hCom, hStart]

end MarketClearing

/-! ### 2. Symmetric transmission networks and global power conservation -/

section NetworkConservation

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-- Symmetry of directed transmission lines `(n, m) ∈ Λ`: every directed line `e` has an
opposite line `rev e` with equal reactance and opposite endpoints. -/
def TwoSettlementMarket.IsSymmetricLines
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : Prop :=
  ∃ rev : Line ≃ Line,
    (∀ e, M.sendBus (rev e) = M.recvBus e) ∧
    (∀ e, M.recvBus (rev e) = M.sendBus e) ∧
    (∀ e, M.reactance (rev e) = M.reactance e)

/-- Definitional equality for `TwoSettlementMarket.IsSymmetricLines`. -/
lemma TwoSettlementMarket.isSymmetricLines_def
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    M.IsSymmetricLines =
      (∃ rev : Line ≃ Line,
        (∀ e, M.sendBus (rev e) = M.recvBus e) ∧
        (∀ e, M.recvBus (rev e) = M.sendBus e) ∧
        (∀ e, M.reactance (rev e) = M.reactance e)) := rfl

@[simp, grind =]
lemma TwoSettlementMarket.isSymmetricLines_iff
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    M.IsSymmetricLines ↔
      ∃ rev : Line ≃ Line,
        (∀ e, M.sendBus (rev e) = M.recvBus e) ∧
        (∀ e, M.recvBus (rev e) = M.sendBus e) ∧
        (∀ e, M.reactance (rev e) = M.reactance e) := Iff.rfl

/-- On any symmetric DC transmission network, net DC power exports vanish when summed across all
buses: `\sum_{n ∈ N} \sum_{m:(n,m) ∈ Λ} (\delta_{n,t} - \delta_{m,t}) / x_{n,m} = 0`. -/
theorem sum_dcNetFlow_eq_zero [Fintype Bus] [DecidableEq Bus] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (hSym : M.IsSymmetricLines) (angle : Bus → Fin T → ℝ) (t : Fin T) :
    ∑ n : Bus, dcNetFlow M angle n t = 0 := by
  rcases (TwoSettlementMarket.isSymmetricLines_iff M).mp hSym with
    ⟨rev, hSend, hRecv, hReact⟩
  have hStep :
      ∑ n : Bus, dcNetFlow M angle n t =
        ∑ e : Line, (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e := by
    simp only [dcNetFlow_apply]
    rw [Finset.sum_fiberwise_of_maps_to (g := M.sendBus) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hStep]
  have hNeg :
      (∑ e : Line, (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e) =
        - ∑ e : Line, (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e := by
    calc
      ∑ e : Line, (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e
          = ∑ e : Line,
              (angle (M.sendBus (rev e)) t - angle (M.recvBus (rev e)) t) /
                M.reactance (rev e) :=
            (Equiv.sum_comp rev
              (fun e : Line ↦
                (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e)).symm
      _ = ∑ e : Line,
            - ((angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hSend e, hRecv e, hReact e]
          ring
      _ = - ∑ e : Line, (angle (M.sendBus e) t - angle (M.recvBus e) t) / M.reactance e := by
          simp only [Finset.sum_neg_distrib]
  linarith

/-- Global day-ahead system power conservation on a symmetric DC network: total scheduled
conventional and VRE generation equals total day-ahead system demand at every period `t`. -/
theorem sum_daGen_add_vre_eq_sum_daLoad [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (hSym : M.IsSymmetricLines) {qty : Vre → Fin T → Fin S → ℝ}
    {da : DayAheadDispatch Bus Gen Vre T S} (hDA : IsDayAheadFeasible M qty da) (t : Fin T) :
    (∑ i : Gen, da.genPower i t) + (∑ k : Vre, ∑ s : Fin S, da.vrePower k t s) =
      ∑ n : Bus, M.daLoad n t := by
  have hBal : ∀ n : Bus,
      (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), da.genPower i t) +
        (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
          ∑ s : Fin S, da.vrePower k t s) =
        M.daLoad n t + dcNetFlow M da.angle n t := by
    intro n
    linarith [(isDayAheadFeasible_iff M qty da).mp hDA |>.1 n t]
  have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset Bus) = Finset.univ) fun n _ ↦ hBal n
  simp only [Finset.sum_add_distrib] at hSum
  rw [Finset.sum_fiberwise_of_maps_to (g := fun i ↦ (M.gen i).bus) (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_fiberwise_of_maps_to (g := fun k ↦ (M.vre k).bus) (fun _ _ ↦ Finset.mem_univ _),
      sum_dcNetFlow_eq_zero M hSym da.angle t, add_zero] at hSum
  exact hSum

/-- Global real-time system power conservation on a symmetric DC network: total real-time
conventional generation plus net VRE injection equals total real-time demand minus load shedding
at every scenario `ω` and period `t`. -/
theorem sum_rtGen_add_vre_eq_sum_rtLoad [Fintype Bus] [DecidableEq Bus]
    [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (hSym : M.IsSymmetricLines) {ω : Scenario}
    {da : DayAheadDispatch Bus Gen Vre T S} {rt : RealTimeDispatch Bus Gen Vre T}
    (hRT : IsRealTimeFeasible M ω da rt) (t : Fin T) :
    (∑ i : Gen, rtGenPower da rt i t) +
      (∑ k : Vre, (M.rtVre k t ω - rt.vreCurtail k t)) =
      ∑ n : Bus, (M.rtLoad n t ω - rt.loadShed n t) := by
  have hBal : ∀ n : Bus,
      (∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n), rtGenPower da rt i t) +
        (∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
          (M.rtVre k t ω - rt.vreCurtail k t)) =
        (M.rtLoad n t ω - rt.loadShed n t) + dcNetFlow M rt.angle n t := by
    intro n
    linarith [(isRealTimeFeasible_iff M ω da rt).mp hRT |>.1 n t]
  have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset Bus) = Finset.univ) fun n _ ↦ hBal n
  simp only [Finset.sum_add_distrib] at hSum
  rw [Finset.sum_fiberwise_of_maps_to (g := fun i ↦ (M.gen i).bus) (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_fiberwise_of_maps_to (g := fun k ↦ (M.vre k).bus) (fun _ _ ↦ Finset.mem_univ _),
      sum_dcNetFlow_eq_zero M hSym rt.angle t, add_zero] at hSum
  exact hSum

end NetworkConservation

end Papers.arxiv_2501_18732
