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

public import Papers.arxiv_2501_18732.DamMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Dual Formulation and Strong Duality for the Day-Ahead Market (`arXiv:2501.18732v2`)

Formalizes the explicit dual multiplier bundle `DayAheadDual`, dual feasibility
`IsDayAheadDualFeasible`, bilinear dual objective isolation `daDualObj_eq_fixed_sub_vre`, weak
duality `dam_weak_duality`, and unconditional LP strong duality
`isDayAheadOptimal_iff_exists_isDayAheadDualFeasible_eq` for the lower-level day-ahead market
clearing problem from Section 5.1 of Zhao, Delikaraoglou, Dvorkin,
Lamadrid L., and Botterud (`arXiv:2501.18732v2`).

## Main declarations

- `Papers.arxiv_2501_18732.DayAheadDual`, `Papers.arxiv_2501_18732.dualToVec`,
  `Papers.arxiv_2501_18732.dualOfVec`, `Papers.arxiv_2501_18732.damLineDualWeight`.
- `Papers.arxiv_2501_18732.DayAheadDual.Nonneg`,
  `Papers.arxiv_2501_18732.IsDayAheadDualFeasible`,
  `Papers.arxiv_2501_18732.isDayAheadDualFeasible_iff_unrestrictedIneqDualFeasible`.
- `Papers.arxiv_2501_18732.daDualFixedObj`, `Papers.arxiv_2501_18732.daDualObj`,
  `Papers.arxiv_2501_18732.daDualObj_eq_fixed_sub_vre`.
- `Papers.arxiv_2501_18732.dam_weak_duality`,
  `Papers.arxiv_2501_18732.exists_isDayAheadDualFeasible_of_isDayAheadOptimal`,
  `Papers.arxiv_2501_18732.isDayAheadOptimal_iff_exists_isDayAheadDualFeasible_eq`.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Section 2.2 (`\label{prob:DA}`, `\eqref{eq:dabalance}`--`\eqref{eq:darp_b}`):
    primal-dual DAM pair `DayAheadDual`, `IsDayAheadDualFeasible`, `daDualObj`.
  - Section 5.1 (`\label{section:givenprice}`, `\subsection{Solution Method}`):
    strong-duality substitution `isDayAheadOptimal_iff_exists_isDayAheadDualFeasible_eq` and
    bilinear isolation `daDualObj_eq_fixed_sub_vre`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Optimization
open scoped Matrix

variable {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}

/-! ### 1. Dual Day-Ahead Formulation, Stationarity, and Strong Duality -/

section DayAheadDualTheory

/-- Dual multiplier bundle for the lower-level day-ahead market clearing LP `\eqref{prob:DA}`. -/
@[ext]
structure DayAheadDual (Bus Gen Vre Line : Type*) (T S : ℕ) where
  /-- Nonnegative part `\lambda_{n,t}^{b,+}` of nodal power balance multiplier. -/
  balPos : Bus → Fin T → ℝ
  /-- Nonpositive part `\lambda_{n,t}^{b,-}` of nodal power balance multiplier
  (`-\lambda_{n,t}^b`). -/
  balNeg : Bus → Fin T → ℝ
  /-- Lower DC transmission limit multiplier `\underline{\lambda}_{e,t}`. -/
  lineLo : Line → Fin T → ℝ
  /-- Upper DC transmission limit multiplier `\overline{\lambda}_{e,t}`. -/
  lineHi : Line → Fin T → ℝ
  /-- VRE lower bound `0 ≤ p_{k,t,s}^W` multiplier `\underline{\lambda}_{k,t,s}^W`. -/
  vreLo : Vre → Fin T → Fin S → ℝ
  /-- VRE upper bound `p_{k,t,s}^W ≤ W_{k,t,s}` multiplier `\overline{\lambda}_{k,t,s}^W`. -/
  vreHi : Vre → Fin T → Fin S → ℝ
  /-- Conventional minimum output multiplier `\underline{\lambda}_{i,t}^C`. -/
  genLo : Gen → Fin T → ℝ
  /-- Conventional maximum output multiplier `\overline{\lambda}_{i,t}^C`. -/
  genHi : Gen → Fin T → ℝ
  /-- Commitment lower bound `0 ≤ u_{i,t}^{DA}` multiplier `\underline{\lambda}_{i,t}^U`. -/
  comLo : Gen → Fin T → ℝ
  /-- Commitment upper bound `u_{i,t}^{DA} ≤ 1` multiplier `\overline{\lambda}_{i,t}^U`. -/
  comHi : Gen → Fin T → ℝ
  /-- Start-up cost epigraph multiplier `\lambda_{i,t}^{S_1}`. -/
  start1 : Gen → Fin T → ℝ
  /-- Start-up cost nonnegativity multiplier `\lambda_{i,t}^{S_2}`. -/
  start2 : Gen → Fin T → ℝ
  /-- Downward ramping limit multiplier `\underline{\lambda}_{i,t}^R`. -/
  rampDn : Gen → Fin T → ℝ
  /-- Upward ramping limit multiplier `\overline{\lambda}_{i,t}^R`. -/
  rampUp : Gen → Fin T → ℝ

/-- Pack a `DayAheadDual` structure into a coordinate vector `DamConId → ℝ`. -/
def dualToVec (dual : DayAheadDual Bus Gen Vre Line T S) : DamConId Bus Gen Vre Line T S → ℝ
  | .balPos n t => dual.balPos n t
  | .balNeg n t => dual.balNeg n t
  | .lineLo e t => dual.lineLo e t
  | .lineHi e t => dual.lineHi e t
  | .vreLo k t s => dual.vreLo k t s
  | .vreHi k t s => dual.vreHi k t s
  | .genLo i t => dual.genLo i t
  | .genHi i t => dual.genHi i t
  | .comLo i t => dual.comLo i t
  | .comHi i t => dual.comHi i t
  | .start1 i t => dual.start1 i t
  | .start2 i t => dual.start2 i t
  | .rampDn i t => dual.rampDn i t
  | .rampUp i t => dual.rampUp i t

/-- Unpack a coordinate vector `DamConId → ℝ` into a `DayAheadDual` structure. -/
def dualOfVec (y : DamConId Bus Gen Vre Line T S → ℝ) : DayAheadDual Bus Gen Vre Line T S where
  balPos := fun n t ↦ y (.balPos n t)
  balNeg := fun n t ↦ y (.balNeg n t)
  lineLo := fun e t ↦ y (.lineLo e t)
  lineHi := fun e t ↦ y (.lineHi e t)
  vreLo := fun k t s ↦ y (.vreLo k t s)
  vreHi := fun k t s ↦ y (.vreHi k t s)
  genLo := fun i t ↦ y (.genLo i t)
  genHi := fun i t ↦ y (.genHi i t)
  comLo := fun i t ↦ y (.comLo i t)
  comHi := fun i t ↦ y (.comHi i t)
  start1 := fun i t ↦ y (.start1 i t)
  start2 := fun i t ↦ y (.start2 i t)
  rampDn := fun i t ↦ y (.rampDn i t)
  rampUp := fun i t ↦ y (.rampUp i t)

@[simp]
lemma dualToVec_dualOfVec (y : DamConId Bus Gen Vre Line T S → ℝ) :
    dualToVec (dualOfVec y) = y := by
  ext c
  cases c <;> rfl

@[simp]
lemma dualOfVec_dualToVec (dual : DayAheadDual Bus Gen Vre Line T S) :
    dualOfVec (dualToVec dual) = dual := by
  ext <;> rfl

/-- Line-flow dual weight multiplying the angle difference `\delta_{send(e),t} - \delta_{recv(e),t}`
in the DC-OPF nodal phase-angle stationarity equation. -/
noncomputable def damLineDualWeight (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) (e : Line) (t : Fin T) : ℝ :=
  (dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
    dual.lineLo e t - dual.lineHi e t) / M.reactance e

/-- Definitional equality for `damLineDualWeight`. -/
lemma damLineDualWeight_def (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) (e : Line) (t : Fin T) :
    damLineDualWeight M dual e t =
      (dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
        dual.lineLo e t - dual.lineHi e t) / M.reactance e := rfl

@[simp, grind =]
lemma damLineDualWeight_apply (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) (e : Line) (t : Fin T) :
    damLineDualWeight M dual e t =
      (dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
        dual.lineLo e t - dual.lineHi e t) / M.reactance e := rfl

/-- Coordinatewise nonnegativity of all inequality multipliers in `DayAheadDual`. -/
def DayAheadDual.Nonneg (dual : DayAheadDual Bus Gen Vre Line T S) : Prop :=
  (∀ n t, 0 ≤ dual.balPos n t) ∧
    (∀ n t, 0 ≤ dual.balNeg n t) ∧
    (∀ e t, 0 ≤ dual.lineLo e t) ∧
    (∀ e t, 0 ≤ dual.lineHi e t) ∧
    (∀ k t s, 0 ≤ dual.vreLo k t s) ∧
    (∀ k t s, 0 ≤ dual.vreHi k t s) ∧
    (∀ i t, 0 ≤ dual.genLo i t) ∧
    (∀ i t, 0 ≤ dual.genHi i t) ∧
    (∀ i t, 0 ≤ dual.comLo i t) ∧
    (∀ i t, 0 ≤ dual.comHi i t) ∧
    (∀ i t, 0 ≤ dual.start1 i t) ∧
    (∀ i t, 0 ≤ dual.start2 i t) ∧
    (∀ i t, 0 ≤ dual.rampDn i t) ∧
    (∀ i t, 0 ≤ dual.rampUp i t)

/-- Definitional equality for `DayAheadDual.Nonneg`. -/
lemma DayAheadDual.nonneg_def (dual : DayAheadDual Bus Gen Vre Line T S) :
    dual.Nonneg =
      ((∀ n t, 0 ≤ dual.balPos n t) ∧
        (∀ n t, 0 ≤ dual.balNeg n t) ∧
        (∀ e t, 0 ≤ dual.lineLo e t) ∧
        (∀ e t, 0 ≤ dual.lineHi e t) ∧
        (∀ k t s, 0 ≤ dual.vreLo k t s) ∧
        (∀ k t s, 0 ≤ dual.vreHi k t s) ∧
        (∀ i t, 0 ≤ dual.genLo i t) ∧
        (∀ i t, 0 ≤ dual.genHi i t) ∧
        (∀ i t, 0 ≤ dual.comLo i t) ∧
        (∀ i t, 0 ≤ dual.comHi i t) ∧
        (∀ i t, 0 ≤ dual.start1 i t) ∧
        (∀ i t, 0 ≤ dual.start2 i t) ∧
        (∀ i t, 0 ≤ dual.rampDn i t) ∧
        (∀ i t, 0 ≤ dual.rampUp i t)) := rfl

@[simp, grind =]
lemma DayAheadDual.nonneg_iff (dual : DayAheadDual Bus Gen Vre Line T S) :
    dual.Nonneg ↔
      (∀ n t, 0 ≤ dual.balPos n t) ∧
        (∀ n t, 0 ≤ dual.balNeg n t) ∧
        (∀ e t, 0 ≤ dual.lineLo e t) ∧
        (∀ e t, 0 ≤ dual.lineHi e t) ∧
        (∀ k t s, 0 ≤ dual.vreLo k t s) ∧
        (∀ k t s, 0 ≤ dual.vreHi k t s) ∧
        (∀ i t, 0 ≤ dual.genLo i t) ∧
        (∀ i t, 0 ≤ dual.genHi i t) ∧
        (∀ i t, 0 ≤ dual.comLo i t) ∧
        (∀ i t, 0 ≤ dual.comHi i t) ∧
        (∀ i t, 0 ≤ dual.start1 i t) ∧
        (∀ i t, 0 ≤ dual.start2 i t) ∧
        (∀ i t, 0 ≤ dual.rampDn i t) ∧
        (∀ i t, 0 ≤ dual.rampUp i t) := Iff.rfl

/-- Coordinatewise nonnegativity of `dualToVec dual` coincides with `dual.Nonneg`. -/
lemma dualToVec_nonneg_iff (dual : DayAheadDual Bus Gen Vre Line T S) :
    (∀ c, 0 ≤ dualToVec dual c) ↔ dual.Nonneg := by
  constructor
  · intro h
    refine ⟨fun n t ↦ h (.balPos n t), fun n t ↦ h (.balNeg n t),
      fun e t ↦ h (.lineLo e t), fun e t ↦ h (.lineHi e t),
      fun k t s ↦ h (.vreLo k t s), fun k t s ↦ h (.vreHi k t s),
      fun i t ↦ h (.genLo i t), fun i t ↦ h (.genHi i t),
      fun i t ↦ h (.comLo i t), fun i t ↦ h (.comHi i t),
      fun i t ↦ h (.start1 i t), fun i t ↦ h (.start2 i t),
      fun i t ↦ h (.rampDn i t), fun i t ↦ h (.rampUp i t)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ c
    cases c with
    | balPos n t => exact h1 n t
    | balNeg n t => exact h2 n t
    | lineLo e t => exact h3 e t
    | lineHi e t => exact h4 e t
    | vreLo k t s => exact h5 k t s
    | vreHi k t s => exact h6 k t s
    | genLo i t => exact h7 i t
    | genHi i t => exact h8 i t
    | comLo i t => exact h9 i t
    | comHi i t => exact h10 i t
    | start1 i t => exact h11 i t
    | start2 i t => exact h12 i t
    | rampDn i t => exact h13 i t
    | rampUp i t => exact h14 i t

/-- Dual feasibility for the lower-level day-ahead market clearing LP: nonnegativity of all
inequality multipliers together with the 5 stationarity equations corresponding to `genPower`,
`vrePower`, `commit`, `startCost`, and `angle`. -/
def IsDayAheadDualFeasible [DecidableEq Bus] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) : Prop :=
  dual.Nonneg ∧
    (∀ i t,
      dual.balPos (M.gen i).bus t - dual.balNeg (M.gen i).bus t +
        dual.genLo i t - dual.genHi i t +
        dual.rampDn i t - nextSeries (dual.rampDn i) t -
        dual.rampUp i t + nextSeries (dual.rampUp i) t = (M.gen i).varCost) ∧
    (∀ k t s,
      dual.balPos (M.vre k).bus t - dual.balNeg (M.vre k).bus t +
        dual.vreLo k t s - dual.vreHi k t s = price k t s) ∧
    (∀ i t,
      - (M.gen i).minPower * dual.genLo i t + (M.gen i).maxPower * dual.genHi i t +
        dual.comLo i t - dual.comHi i t +
        (M.gen i).startUpCost * (nextSeries (dual.start1 i) t - dual.start1 i t) +
        (M.gen i).rampDown * nextSeries (dual.rampDn i) t +
        (M.gen i).rampUp * dual.rampUp i t = (M.gen i).noLoadCost) ∧
    (∀ i t, dual.start1 i t + dual.start2 i t = 1) ∧
    (∀ n t,
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        damLineDualWeight M dual e t) -
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.recvBus e = n),
        damLineDualWeight M dual e t) = 0)

/-- Definitional equality for `IsDayAheadDualFeasible`. -/
lemma isDayAheadDualFeasible_def [DecidableEq Bus] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    IsDayAheadDualFeasible M price dual =
      (dual.Nonneg ∧
        (∀ i t,
          dual.balPos (M.gen i).bus t - dual.balNeg (M.gen i).bus t +
            dual.genLo i t - dual.genHi i t +
            dual.rampDn i t - nextSeries (dual.rampDn i) t -
            dual.rampUp i t + nextSeries (dual.rampUp i) t = (M.gen i).varCost) ∧
        (∀ k t s,
          dual.balPos (M.vre k).bus t - dual.balNeg (M.vre k).bus t +
            dual.vreLo k t s - dual.vreHi k t s = price k t s) ∧
        (∀ i t,
          - (M.gen i).minPower * dual.genLo i t + (M.gen i).maxPower * dual.genHi i t +
            dual.comLo i t - dual.comHi i t +
            (M.gen i).startUpCost * (nextSeries (dual.start1 i) t - dual.start1 i t) +
            (M.gen i).rampDown * nextSeries (dual.rampDn i) t +
            (M.gen i).rampUp * dual.rampUp i t = (M.gen i).noLoadCost) ∧
        (∀ i t, dual.start1 i t + dual.start2 i t = 1) ∧
        (∀ n t,
          (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
            damLineDualWeight M dual e t) -
          (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.recvBus e = n),
            damLineDualWeight M dual e t) = 0)) := rfl

@[simp, grind =]
lemma isDayAheadDualFeasible_iff [DecidableEq Bus] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    IsDayAheadDualFeasible M price dual ↔
      dual.Nonneg ∧
        (∀ i t,
          dual.balPos (M.gen i).bus t - dual.balNeg (M.gen i).bus t +
            dual.genLo i t - dual.genHi i t +
            dual.rampDn i t - nextSeries (dual.rampDn i) t -
            dual.rampUp i t + nextSeries (dual.rampUp i) t = (M.gen i).varCost) ∧
        (∀ k t s,
          dual.balPos (M.vre k).bus t - dual.balNeg (M.vre k).bus t +
            dual.vreLo k t s - dual.vreHi k t s = price k t s) ∧
        (∀ i t,
          - (M.gen i).minPower * dual.genLo i t + (M.gen i).maxPower * dual.genHi i t +
            dual.comLo i t - dual.comHi i t +
            (M.gen i).startUpCost * (nextSeries (dual.start1 i) t - dual.start1 i t) +
            (M.gen i).rampDown * nextSeries (dual.rampDn i) t +
            (M.gen i).rampUp * dual.rampUp i t = (M.gen i).noLoadCost) ∧
        (∀ i t, dual.start1 i t + dual.start2 i t = 1) ∧
        (∀ n t,
          (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
            damLineDualWeight M dual e t) -
          (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.recvBus e = n),
            damLineDualWeight M dual e t) = 0) := Iff.rfl

private noncomputable def damStationarityVec [DecidableEq Bus] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) : DamVarId Bus Gen Vre T S → ℝ
  | .genPower i t =>
      dual.balPos (M.gen i).bus t - dual.balNeg (M.gen i).bus t +
        dual.genLo i t - dual.genHi i t +
        dual.rampDn i t - nextSeries (dual.rampDn i) t -
        dual.rampUp i t + nextSeries (dual.rampUp i) t
  | .vrePower k t s =>
      dual.balPos (M.vre k).bus t - dual.balNeg (M.vre k).bus t +
        dual.vreLo k t s - dual.vreHi k t s
  | .commit i t =>
      - (M.gen i).minPower * dual.genLo i t + (M.gen i).maxPower * dual.genHi i t +
        dual.comLo i t - dual.comHi i t +
        (M.gen i).startUpCost * (nextSeries (dual.start1 i) t - dual.start1 i t) +
        (M.gen i).rampDown * nextSeries (dual.rampDn i) t +
        (M.gen i).rampUp * dual.rampUp i t
  | .startCost i t => dual.start1 i t + dual.start2 i t
  | .angle n t =>
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.sendBus e = n),
        damLineDualWeight M dual e t) -
      (∑ e ∈ Finset.univ.filter (fun e : Line ↦ M.recvBus e = n),
        damLineDualWeight M dual e t)

section TransposeAndObj

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

private theorem dualToVec_dotProduct_damMatrix_mulVec
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S)
    (v : DamVarId Bus Gen Vre T S → ℝ) :
    dualToVec dual ⬝ᵥ (damMatrix M *ᵥ v) = damStationarityVec M dual ⬝ᵥ v := by
  rw [damMatrix_mulVec, dotProduct, dotProduct, sum_damConId, sum_damVarId]
  simp only [dualToVec, damLinOp_apply, damConFun_balPos, damConFun_balNeg, damConFun_lineLo,
    damConFun_lineHi, damConFun_vreLo, damConFun_vreHi, damConFun_genLo, damConFun_genHi,
    damConFun_comLo, damConFun_comHi, damConFun_start1, damConFun_start2, damConFun_rampDn,
    damConFun_rampUp]
  have hBalSwap : ∀ (lamB : Bus → Fin T → ℝ),
      (∑ n : Bus, ∑ t : Fin T, lamB n t * damBalHom M v n t) =
        (∑ i : Gen, ∑ t : Fin T, lamB (M.gen i).bus t * v (.genPower i t)) +
        (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S,
          lamB (M.vre k).bus t * v (.vrePower k t s)) -
        ∑ e : Line, ∑ t : Fin T,
          (lamB (M.sendBus e) t / M.reactance e) *
            (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) := by
    intro lamB
    have hG :
        (∑ n : Bus, ∑ t : Fin T,
          lamB n t * ∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n),
            v (.genPower i t)) =
        ∑ i : Gen, ∑ t : Fin T, lamB (M.gen i).bus t * v (.genPower i t) := by
      rw [Finset.sum_comm]
      have hPerT : ∀ t : Fin T,
          (∑ n : Bus,
            lamB n t * ∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n),
              v (.genPower i t)) =
          ∑ i : Gen, lamB (M.gen i).bus t * v (.genPower i t) := fun t ↦
        sum_mul_filter_eq (fun i ↦ (M.gen i).bus) (fun n ↦ lamB n t)
          (fun i ↦ v (.genPower i t))
      rw [Finset.sum_congr rfl fun t _ ↦ hPerT t]
      exact Finset.sum_comm
    have hV :
        (∑ n : Bus, ∑ t : Fin T,
          lamB n t * ∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
            ∑ s : Fin S, v (.vrePower k t s)) =
        ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S,
          lamB (M.vre k).bus t * v (.vrePower k t s) := by
      rw [Finset.sum_comm]
      have hPerT : ∀ t : Fin T,
          (∑ n : Bus,
            lamB n t * ∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
              ∑ s : Fin S, v (.vrePower k t s)) =
          ∑ k : Vre, ∑ s : Fin S, lamB (M.vre k).bus t * v (.vrePower k t s) := by
        intro t
        rw [sum_mul_filter_eq (fun k ↦ (M.vre k).bus) (fun n ↦ lamB n t)
          (fun k ↦ ∑ s : Fin S, v (.vrePower k t s))]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl fun t _ ↦ hPerT t]
      exact Finset.sum_comm
    have hL :
        (∑ n : Bus, ∑ t : Fin T,
          lamB n t * dcNetFlow M (fun b tau ↦ v (.angle b tau)) n t) =
        ∑ e : Line, ∑ t : Fin T,
          (lamB (M.sendBus e) t / M.reactance e) *
            (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) := by
      rw [Finset.sum_comm]
      have hPerT : ∀ t : Fin T,
          (∑ n : Bus, lamB n t * dcNetFlow M (fun b tau ↦ v (.angle b tau)) n t) =
          ∑ e : Line, (lamB (M.sendBus e) t / M.reactance e) *
            (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) := by
        intro t
        simp only [dcNetFlow_apply]
        have h1 := sum_mul_filter_eq M.sendBus (fun n ↦ lamB n t)
          (fun e ↦ (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e)
        rw [h1]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl fun t _ ↦ hPerT t]
      exact Finset.sum_comm
    have hDist :
        (∑ n : Bus, ∑ t : Fin T, lamB n t * damBalHom M v n t) =
          (∑ n : Bus, ∑ t : Fin T,
            lamB n t * ∑ i ∈ Finset.univ.filter (fun i : Gen ↦ (M.gen i).bus = n),
              v (.genPower i t)) +
          (∑ n : Bus, ∑ t : Fin T,
            lamB n t * ∑ k ∈ Finset.univ.filter (fun k : Vre ↦ (M.vre k).bus = n),
              ∑ s : Fin S, v (.vrePower k t s)) -
          (∑ n : Bus, ∑ t : Fin T,
            lamB n t * dcNetFlow M (fun b tau ↦ v (.angle b tau)) n t) := by
      simp_rw [damBalHom_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hDist, hG, hV, hL]
  have hSuShift : ∀ i : Gen,
      (∑ t : Fin T, dual.start1 i t *
        ((M.gen i).startUpCost * prevSeries 0 (fun tau ↦ v (.commit i tau)) t)) =
      ∑ t : Fin T, (M.gen i).startUpCost *
        (nextSeries (dual.start1 i) t * v (.commit i t)) := by
    intro i
    have h1 :
        (∑ t : Fin T, dual.start1 i t *
          ((M.gen i).startUpCost * prevSeries 0 (fun tau ↦ v (.commit i tau)) t)) =
        (M.gen i).startUpCost *
          ∑ t : Fin T, dual.start1 i t * prevSeries 0 (fun tau ↦ v (.commit i tau)) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, sum_mul_prevSeries_zero, Finset.mul_sum]
  have hRdGShift : ∀ i : Gen,
      (∑ t : Fin T, dual.rampDn i t * prevSeries 0 (fun tau ↦ v (.genPower i tau)) t) =
      ∑ t : Fin T, nextSeries (dual.rampDn i) t * v (.genPower i t) :=
    fun i ↦ sum_mul_prevSeries_zero (dual.rampDn i) (fun tau ↦ v (.genPower i tau))
  have hRdCShift : ∀ i : Gen,
      (∑ t : Fin T, dual.rampDn i t *
        (prevSeries 0 (fun tau ↦ v (.commit i tau)) t * (M.gen i).rampDown)) =
      ∑ t : Fin T, (M.gen i).rampDown *
        (nextSeries (dual.rampDn i) t * v (.commit i t)) := by
    intro i
    have h1 :
        (∑ t : Fin T, dual.rampDn i t *
          (prevSeries 0 (fun tau ↦ v (.commit i tau)) t * (M.gen i).rampDown)) =
        (M.gen i).rampDown *
          ∑ t : Fin T, dual.rampDn i t * prevSeries 0 (fun tau ↦ v (.commit i tau)) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, sum_mul_prevSeries_zero, Finset.mul_sum]
  have hRuGShift : ∀ i : Gen,
      (∑ t : Fin T, dual.rampUp i t * prevSeries 0 (fun tau ↦ v (.genPower i tau)) t) =
      ∑ t : Fin T, nextSeries (dual.rampUp i) t * v (.genPower i t) :=
    fun i ↦ sum_mul_prevSeries_zero (dual.rampUp i) (fun tau ↦ v (.genPower i tau))
  have hAngle :
      (∑ t : Fin T, ∑ e : Line,
        damLineDualWeight M dual e t *
          (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t))) =
      ∑ n : Bus, ∑ t : Fin T,
        damStationarityVec M dual (.angle n t) * v (.angle n t) := by
    have hPerT :
        (∑ t : Fin T, ∑ e : Line,
          damLineDualWeight M dual e t *
            (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t))) =
        ∑ t : Fin T, ∑ n : Bus,
          damStationarityVec M dual (.angle n t) * v (.angle n t) :=
      Finset.sum_congr rfl fun t _ ↦
        sum_lineWeight_mul_angle M.sendBus M.recvBus
          (fun e ↦ damLineDualWeight M dual e t) (fun n ↦ v (.angle n t))
    exact hPerT.trans Finset.sum_comm
  have hBalNeg' :
      (∑ n : Bus, ∑ t : Fin T, dual.balNeg n t * -damBalHom M v n t) =
      - ∑ n : Bus, ∑ t : Fin T, dual.balNeg n t * damBalHom M v n t := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [hBalNeg', hBalSwap dual.balPos, hBalSwap dual.balNeg]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [hSuShift, hRdGShift, hRdCShift, hRuGShift]
  rw [← hAngle]
  simp only [damStationarityVec, damLineDualWeight_def]
  have hLineComm :
      (∑ e : Line, ∑ t : Fin T,
        ((dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
          dual.lineLo e t - dual.lineHi e t) / M.reactance e) *
        (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t))) =
      ∑ t : Fin T, ∑ e : Line,
        ((dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
          dual.lineLo e t - dual.lineHi e t) / M.reactance e) *
        (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) := Finset.sum_comm
  rw [← hLineComm]
  have hGenRhs :
      (∑ i : Gen, ∑ t : Fin T,
        (dual.balPos (M.gen i).bus t - dual.balNeg (M.gen i).bus t +
          dual.genLo i t - dual.genHi i t +
          dual.rampDn i t - nextSeries (dual.rampDn i) t -
          dual.rampUp i t + nextSeries (dual.rampUp i) t) * v (.genPower i t)) =
      (∑ i : Gen, ∑ t : Fin T, dual.balPos (M.gen i).bus t * v (.genPower i t)) -
      (∑ i : Gen, ∑ t : Fin T, dual.balNeg (M.gen i).bus t * v (.genPower i t)) +
      (∑ i : Gen, ∑ t : Fin T, dual.genLo i t * v (.genPower i t)) -
      (∑ i : Gen, ∑ t : Fin T, dual.genHi i t * v (.genPower i t)) +
      (∑ i : Gen, ∑ t : Fin T, dual.rampDn i t * v (.genPower i t)) -
      (∑ i : Gen, ∑ t : Fin T, nextSeries (dual.rampDn i) t * v (.genPower i t)) -
      (∑ i : Gen, ∑ t : Fin T, dual.rampUp i t * v (.genPower i t)) +
      (∑ i : Gen, ∑ t : Fin T, nextSeries (dual.rampUp i) t * v (.genPower i t)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hVreRhs :
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S,
        (dual.balPos (M.vre k).bus t - dual.balNeg (M.vre k).bus t +
          dual.vreLo k t s - dual.vreHi k t s) * v (.vrePower k t s)) =
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S,
        dual.balPos (M.vre k).bus t * v (.vrePower k t s)) -
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S,
        dual.balNeg (M.vre k).bus t * v (.vrePower k t s)) +
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, dual.vreLo k t s * v (.vrePower k t s)) -
      (∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, dual.vreHi k t s * v (.vrePower k t s)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  have hComRhs :
      (∑ i : Gen, ∑ t : Fin T,
        ((- (M.gen i).minPower * dual.genLo i t + (M.gen i).maxPower * dual.genHi i t +
          dual.comLo i t - dual.comHi i t +
          (M.gen i).startUpCost * (nextSeries (dual.start1 i) t - dual.start1 i t) +
          (M.gen i).rampDown * nextSeries (dual.rampDn i) t +
          (M.gen i).rampUp * dual.rampUp i t) * v (.commit i t))) =
      - (∑ i : Gen, ∑ t : Fin T, dual.genLo i t * (v (.commit i t) * (M.gen i).minPower)) +
      (∑ i : Gen, ∑ t : Fin T, dual.genHi i t * (v (.commit i t) * (M.gen i).maxPower)) +
      (∑ i : Gen, ∑ t : Fin T, dual.comLo i t * v (.commit i t)) -
      (∑ i : Gen, ∑ t : Fin T, dual.comHi i t * v (.commit i t)) +
      (∑ i : Gen, ∑ t : Fin T,
        (M.gen i).startUpCost * (nextSeries (dual.start1 i) t * v (.commit i t))) -
      (∑ i : Gen, ∑ t : Fin T,
        dual.start1 i t * ((M.gen i).startUpCost * v (.commit i t))) +
      (∑ i : Gen, ∑ t : Fin T,
        (M.gen i).rampDown * (nextSeries (dual.rampDn i) t * v (.commit i t))) +
      (∑ i : Gen, ∑ t : Fin T, dual.rampUp i t * (v (.commit i t) * (M.gen i).rampUp)) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hSuRhs :
      (∑ i : Gen, ∑ t : Fin T, (dual.start1 i t + dual.start2 i t) * v (.startCost i t)) =
      (∑ i : Gen, ∑ t : Fin T, dual.start1 i t * v (.startCost i t)) +
      (∑ i : Gen, ∑ t : Fin T, dual.start2 i t * v (.startCost i t)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hLineSplit : ∀ (w : Line → Fin T → ℝ),
      (∑ e : Line, ∑ t : Fin T,
        w e t * ((v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t)) / M.reactance e)) =
      (∑ e : Line, ∑ t : Fin T, w e t / M.reactance e * v (.angle (M.sendBus e) t)) -
      ∑ e : Line, ∑ t : Fin T, w e t / M.reactance e * v (.angle (M.recvBus e) t) := by
    intro w
    simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring)
      (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring)
  have hLineRhs :
      (∑ e : Line, ∑ t : Fin T,
        ((dual.balNeg (M.sendBus e) t - dual.balPos (M.sendBus e) t +
          dual.lineLo e t - dual.lineHi e t) / M.reactance e) *
        (v (.angle (M.sendBus e) t) - v (.angle (M.recvBus e) t))) =
      (∑ e : Line, ∑ t : Fin T,
        dual.balNeg (M.sendBus e) t / M.reactance e * v (.angle (M.sendBus e) t)) -
      (∑ e : Line, ∑ t : Fin T,
        dual.balNeg (M.sendBus e) t / M.reactance e * v (.angle (M.recvBus e) t)) -
      ((∑ e : Line, ∑ t : Fin T,
        dual.balPos (M.sendBus e) t / M.reactance e * v (.angle (M.sendBus e) t)) -
      (∑ e : Line, ∑ t : Fin T,
        dual.balPos (M.sendBus e) t / M.reactance e * v (.angle (M.recvBus e) t))) +
      ((∑ e : Line, ∑ t : Fin T,
        dual.lineLo e t / M.reactance e * v (.angle (M.sendBus e) t)) -
      (∑ e : Line, ∑ t : Fin T,
        dual.lineLo e t / M.reactance e * v (.angle (M.recvBus e) t))) -
      ((∑ e : Line, ∑ t : Fin T,
        dual.lineHi e t / M.reactance e * v (.angle (M.sendBus e) t)) -
      (∑ e : Line, ∑ t : Fin T,
        dual.lineHi e t / M.reactance e * v (.angle (M.recvBus e) t))) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hGenRhs, hVreRhs, hComRhs, hSuRhs, hLineRhs]
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hLineSplit dual.lineLo, hLineSplit dual.lineHi]
  ring

/-- Exact equivalence between explicit DAM dual feasibility `IsDayAheadDualFeasible M price dual`
and unrestricted-variable matrix dual feasibility (`IsUnrestrictedIneqDualFeasible`). -/
theorem isDayAheadDualFeasible_iff_unrestrictedIneqDualFeasible
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    IsDayAheadDualFeasible M price dual ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible
        (damMatrix M) (damCost M price) (dualToVec dual) := by
  classical
  rw [isDayAheadDualFeasible_def, LinearProgramming.isUnrestrictedIneqDualFeasible_iff,
    dualToVec_nonneg_iff, and_comm]
  refine and_congr ?_ .rfl
  have hMatEq : (damMatrix M)ᵀ *ᵥ dualToVec dual = damStationarityVec M dual := by
    ext j
    have hDot := dualToVec_dotProduct_damMatrix_mulVec M dual (Pi.single j 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hDot
    simpa [dotProduct_single] using hDot
  rw [hMatEq]
  constructor
  · rintro ⟨hG, hV, hC, hS, hA⟩
    ext x
    cases x with
    | genPower i t => exact hG i t
    | vrePower k t s => exact hV k t s
    | commit i t => exact hC i t
    | startCost i t => exact hS i t
    | angle n t => exact hA n t
  · intro h
    have h' := congrFun h
    refine ⟨fun i t ↦ h' (.genPower i t), fun k t s ↦ h' (.vrePower k t s),
      fun i t ↦ h' (.commit i t), fun i t ↦ h' (.startCost i t),
      fun n t ↦ h' (.angle n t)⟩

end TransposeAndObj

/-- Fixed (offer-independent) part of the day-ahead dual objective function. -/
noncomputable def daDualFixedObj [Fintype Bus] [Fintype Gen] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) : ℝ :=
  (∑ n : Bus, ∑ t : Fin T, M.daLoad n t * (dual.balPos n t - dual.balNeg n t)) -
    (∑ e : Line, ∑ t : Fin T, M.lineCap e * (dual.lineLo e t + dual.lineHi e t)) -
    (∑ i : Gen, ∑ t : Fin T, dual.comHi i t) -
    (∑ i : Gen, ∑ t : Fin T,
      (M.gen i).startUpCost * prevInit (M.gen i).initCommit t * dual.start1 i t) +
    (∑ i : Gen, ∑ t : Fin T,
      (prevInit (M.gen i).initPower t - prevInit (M.gen i).initCommit t * (M.gen i).rampDown) *
        dual.rampDn i t) -
    (∑ i : Gen, ∑ t : Fin T, prevInit (M.gen i).initPower t * dual.rampUp i t)

/-- Definitional equality for `daDualFixedObj`. -/
lemma daDualFixedObj_def [Fintype Bus] [Fintype Gen] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (dual : DayAheadDual Bus Gen Vre Line T S) :
    daDualFixedObj M dual =
      (∑ n : Bus, ∑ t : Fin T, M.daLoad n t * (dual.balPos n t - dual.balNeg n t)) -
        (∑ e : Line, ∑ t : Fin T, M.lineCap e * (dual.lineLo e t + dual.lineHi e t)) -
        (∑ i : Gen, ∑ t : Fin T, dual.comHi i t) -
        (∑ i : Gen, ∑ t : Fin T,
          (M.gen i).startUpCost * prevInit (M.gen i).initCommit t * dual.start1 i t) +
        (∑ i : Gen, ∑ t : Fin T,
          (prevInit (M.gen i).initPower t -
            prevInit (M.gen i).initCommit t * (M.gen i).rampDown) * dual.rampDn i t) -
        (∑ i : Gen, ∑ t : Fin T, prevInit (M.gen i).initPower t * dual.rampUp i t) := rfl

/-- Day-ahead dual objective function `b(W) ⬝ᵥ y` for VRE segment quantities `qty`. -/
noncomputable def daDualObj [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) : ℝ :=
  daDualFixedObj M dual - ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, qty k t s * dual.vreHi k t s

/-- Definitional equality for `daDualObj`. -/
lemma daDualObj_def [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    daDualObj M qty dual =
      daDualFixedObj M dual -
        ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, qty k t s * dual.vreHi k t s := rfl

/-- **Bilinear objective decomposition (Section 5.1)**:
`daDualObj M qty dual = daDualFixedObj M dual - ∑ k, ∑ t, ∑ s, qty k t s * dual.vreHi k t s`. -/
theorem daDualObj_eq_fixed_sub_vre [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    daDualObj M qty dual =
      daDualFixedObj M dual -
        ∑ k : Vre, ∑ t : Fin T, ∑ s : Fin S, qty k t s * dual.vreHi k t s := rfl

/-- Exact identification between `damRhs M qty ⬝ᵥ dualToVec dual` and `daDualObj M qty dual`. -/
lemma damRhs_dotProduct_dualToVec [Fintype Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (qty : Vre → Fin T → Fin S → ℝ) (dual : DayAheadDual Bus Gen Vre Line T S) :
    damRhs M qty ⬝ᵥ dualToVec dual = daDualObj M qty dual := by
  rw [dotProduct, sum_damConId]
  simp only [dualToVec, damRhs_balPos, damRhs_balNeg, damRhs_lineLo, damRhs_lineHi, damRhs_vreLo,
    damRhs_vreHi, damRhs_genLo, damRhs_genHi, damRhs_comLo, damRhs_comHi, damRhs_start1,
    damRhs_start2, damRhs_rampDn, damRhs_rampUp, zero_mul, Finset.sum_const_zero, add_zero]
  rw [daDualObj_def, daDualFixedObj_def]
  simp_rw [mul_sub, sub_mul, mul_add, neg_mul, one_mul, mul_assoc, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

section DualityTheorems

variable [Fintype Bus] [DecidableEq Bus] [Fintype Gen] [Fintype Vre] [Fintype Line]

/-- **Lower-level DAM weak duality**: for any primal feasible `da` and dual feasible `dual`,
`daDualObj M qty dual ≤ daBidCost M price da`. -/
theorem dam_weak_duality
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price qty : Vre → Fin T → Fin S → ℝ}
    {da : DayAheadDispatch Bus Gen Vre T S}
    {dual : DayAheadDual Bus Gen Vre Line T S}
    (hPrimal : IsDayAheadFeasible M qty da)
    (hDual : IsDayAheadDualFeasible M price dual) :
    daDualObj M qty dual ≤ daBidCost M price da := by
  rw [← damRhs_dotProduct_dualToVec, ← damCost_dotProduct_damToVec]
  exact LinearProgramming.unrestrictedIneq_weak_duality
    ((isDayAheadFeasible_iff_unrestrictedIneqPrimalFeasible M qty da).mp hPrimal)
    ((isDayAheadDualFeasible_iff_unrestrictedIneqDualFeasible M price dual).mp hDual)

/-- **Lower-level DAM strong duality (primal optimal to dual feasible)**: every lower-level optimal
day-ahead dispatch `da` admits a dual feasible multiplier bundle `dual` with equal objective value
`daDualObj M qty dual = daBidCost M price da`. -/
theorem exists_isDayAheadDualFeasible_of_isDayAheadOptimal
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    {price qty : Vre → Fin T → Fin S → ℝ}
    {da : DayAheadDispatch Bus Gen Vre T S}
    (hOpt : IsDayAheadOptimal M price qty da) :
    ∃ dual : DayAheadDual Bus Gen Vre Line T S,
      IsDayAheadDualFeasible M price dual ∧ daDualObj M qty dual = daBidCost M price da := by
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      ((isDayAheadOptimal_iff_unrestrictedIneqPrimalOptimal M price qty da).mp hOpt)
  refine ⟨dualOfVec y, ?_, ?_⟩
  · rw [isDayAheadDualFeasible_iff_unrestrictedIneqDualFeasible, dualToVec_dualOfVec]
    exact hy
  · rw [← damRhs_dotProduct_dualToVec, ← damCost_dotProduct_damToVec, dualToVec_dualOfVec]
    exact hEq

/-- **Strong duality characterization of lower-level DAM optimality (Section 5.1)**:
`da` is optimal in `\mathcal{X}^{DA}(qty)` under prices `price` if and only if `da` is primal
feasible and there exists a dual feasible `dual` attaining zero duality gap
`daBidCost M price da = daDualObj M qty dual`. -/
theorem isDayAheadOptimal_iff_exists_isDayAheadDualFeasible_eq
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T)
    (price qty : Vre → Fin T → Fin S → ℝ) (da : DayAheadDispatch Bus Gen Vre T S) :
    IsDayAheadOptimal M price qty da ↔
      IsDayAheadFeasible M qty da ∧
        ∃ dual : DayAheadDual Bus Gen Vre Line T S,
          IsDayAheadDualFeasible M price dual ∧
          daBidCost M price da = daDualObj M qty dual := by
  refine ⟨fun hOpt ↦ ?_, fun ⟨hPrimal, dual, hDual, hEq⟩ ↦
    (isDayAheadOptimal_iff M price qty da).mpr
      ⟨hPrimal, fun da' hda' ↦ hEq.trans_le (dam_weak_duality M hda' hDual)⟩⟩
  obtain ⟨dual, hDual, hEq⟩ := exists_isDayAheadDualFeasible_of_isDayAheadOptimal M hOpt
  exact ⟨((isDayAheadOptimal_iff M price qty da).mp hOpt).1, dual, hDual, hEq.symm⟩

end DualityTheorems

end DayAheadDualTheory

end Papers.arxiv_2501_18732
