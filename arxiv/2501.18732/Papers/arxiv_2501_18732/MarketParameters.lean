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

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Electricity Market Parameters and VRE Bidding Curves (`arXiv:2501.18732v2`, Section 2)

Formalizes the discrete-time state indexing, physical conventional and variable renewable energy
(VRE) generation unit parameters, two-settlement electricity market data, and multi-segment VRE
bidding curves from the Nomenclature and Section 2.1 of Zhao, Delikaraoglou, Dvorkin, Lamadrid L.,
and Botterud (`arXiv:2501.18732v2`).

## Main declarations

- `Papers.arxiv_2501_18732.prevSeries`: discrete-time previous-period value `x_{t-1}` with
  initial condition `x₀` at `t = 0`.
- `Papers.arxiv_2501_18732.ConvGenUnit`, `Papers.arxiv_2501_18732.VreUnit`,
  `Papers.arxiv_2501_18732.TwoSettlementMarket`: physical conventional generators, VRE units,
  DC transmission lines, loads, scenario realizations, Value of Lost Load, and scenario weights.
- `Papers.arxiv_2501_18732.ConvGenUnit.IsPhysical`,
  `Papers.arxiv_2501_18732.TwoSettlementMarket.IsPhysical`: physical parameter validity
  predicates (nonnegative costs, valid capacity/ramping/initial bounds, positive reactances,
  scenario probability weights).
- `Papers.arxiv_2501_18732.VreBidCurve`, `Papers.arxiv_2501_18732.VreBidCurve.IsValid`:
  multi-segment VRE price-quantity bidding curves with nondecreasing nonnegative prices and
  capacity-bounded nonnegative quantities.

## Source correspondence

- `Main_text.tex` (`arXiv:2501.18732v2`):
  - Nomenclature and Section 2.1: `ConvGenUnit`, `VreUnit`,
    `TwoSettlementMarket`, `VreBidCurve`, `VreBidCurve.IsValid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18732

open Optimization

/-! ### 1. Discrete-time state indexing -/

section TimeIndexing

/-- Previous-period value `x_{t-1}` for a `Fin T`-indexed trajectory `x` with initial condition
`x₀` at `t = 0`. -/
def prevSeries {T : ℕ} (x₀ : ℝ) (x : Fin T → ℝ) (t : Fin T) : ℝ :=
  if h : t.val = 0 then x₀
  else x ⟨t.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) t.isLt⟩

/-- Unfolding equation for `prevSeries`. -/
lemma prevSeries_def {T : ℕ} (x₀ : ℝ) (x : Fin T → ℝ) (t : Fin T) :
    prevSeries x₀ x t =
      if h : t.val = 0 then x₀
      else x ⟨t.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) t.isLt⟩ := rfl

@[simp, grind =]
lemma prevSeries_zero {T : ℕ} [NeZero T] (x₀ : ℝ) (x : Fin T → ℝ) :
    prevSeries x₀ x 0 = x₀ := by
  simp [prevSeries_def]

@[simp, grind =]
lemma prevSeries_succ {T : ℕ} (x₀ : ℝ) (x : Fin T → ℝ) (k : ℕ) (hk : k + 1 < T) :
    prevSeries x₀ x ⟨k + 1, hk⟩ = x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevSeries_def]

@[simp, grind =]
lemma prevSeries_finTwo_one (x₀ : ℝ) (x : Fin 2 → ℝ) :
    prevSeries x₀ x 1 = x 0 :=
  prevSeries_succ x₀ x 0 Nat.one_lt_two

/-- Linearity of `prevSeries` under addition and subtraction of trajectories. -/
lemma prevSeries_add_sub {T : ℕ} (a₀ b₀ c₀ : ℝ) (a b c : Fin T → ℝ) (t : Fin T) :
    prevSeries (a₀ + b₀ - c₀) (fun s ↦ a s + b s - c s) t =
      prevSeries a₀ a t + prevSeries b₀ b t - prevSeries c₀ c t := by
  by_cases h : t.val = 0 <;> simp [prevSeries_def, h]

end TimeIndexing

/-! ### 2. Physical units, network parameters, and bidding curves -/

section MarketParameters

/-- Conventional thermal generation unit connected to a grid bus `bus : Bus`. -/
@[ext]
structure ConvGenUnit (Bus : Type*) where
  /-- Grid bus where the generator is connected. -/
  bus : Bus
  /-- Variable generation cost `C_i` ($/MWh). -/
  varCost : ℝ
  /-- No-load fixed operational cost `C_i^0` ($/h). -/
  noLoadCost : ℝ
  /-- Start-up cost `C_i^{SU}` ($). -/
  startUpCost : ℝ
  /-- Real-time upward re-dispatch cost `C_i^U` ($/MWh). -/
  upRedispatchCost : ℝ
  /-- Real-time downward re-dispatch cost `C_i^D` ($/MWh). -/
  downRedispatchCost : ℝ
  /-- Minimum generation output `\underline{P}_i` when committed (MW). -/
  minPower : ℝ
  /-- Maximum generation output `\overline{P}_i` when committed (MW). -/
  maxPower : ℝ
  /-- Upward ramping limit `R_i^U` (MW/h). -/
  rampUp : ℝ
  /-- Downward ramping limit `R_i^D` (MW/h). -/
  rampDown : ℝ
  /-- Initial commitment status `u_{i,0}` at `t = 0`. -/
  initCommit : ℝ
  /-- Initial power output `p_{i,0}^C` at `t = 0` (MW). -/
  initPower : ℝ
  /-- Indicator distinguishing fast-start (`true`) from slow-start (`false`) units. -/
  isFastStart : Bool

/-- Physical parameter validity for a conventional generator: nonnegative costs, ordered
nonnegative generation bounds, nonnegative ramping limits, `0 ≤ C_i^D ≤ C_i^U`, and valid
initial state at `t = 0`. -/
def ConvGenUnit.IsPhysical {Bus : Type*} (g : ConvGenUnit Bus) : Prop :=
  0 ≤ g.varCost ∧ 0 ≤ g.noLoadCost ∧ 0 ≤ g.startUpCost ∧
    0 ≤ g.upRedispatchCost ∧ 0 ≤ g.downRedispatchCost ∧
    g.downRedispatchCost ≤ g.upRedispatchCost ∧
    0 ≤ g.minPower ∧ g.minPower ≤ g.maxPower ∧
    0 ≤ g.rampUp ∧ 0 ≤ g.rampDown ∧
    0 ≤ g.initCommit ∧ g.initCommit ≤ 1 ∧
    g.initCommit * g.minPower ≤ g.initPower ∧ g.initPower ≤ g.initCommit * g.maxPower

/-- Definitional equality for `ConvGenUnit.IsPhysical`. -/
lemma ConvGenUnit.isPhysical_def {Bus : Type*} (g : ConvGenUnit Bus) :
    g.IsPhysical =
      (0 ≤ g.varCost ∧ 0 ≤ g.noLoadCost ∧ 0 ≤ g.startUpCost ∧
        0 ≤ g.upRedispatchCost ∧ 0 ≤ g.downRedispatchCost ∧
        g.downRedispatchCost ≤ g.upRedispatchCost ∧
        0 ≤ g.minPower ∧ g.minPower ≤ g.maxPower ∧
        0 ≤ g.rampUp ∧ 0 ≤ g.rampDown ∧
        0 ≤ g.initCommit ∧ g.initCommit ≤ 1 ∧
        g.initCommit * g.minPower ≤ g.initPower ∧ g.initPower ≤ g.initCommit * g.maxPower) := rfl

@[simp, grind =]
lemma ConvGenUnit.isPhysical_iff {Bus : Type*} (g : ConvGenUnit Bus) :
    g.IsPhysical ↔
      0 ≤ g.varCost ∧ 0 ≤ g.noLoadCost ∧ 0 ≤ g.startUpCost ∧
        0 ≤ g.upRedispatchCost ∧ 0 ≤ g.downRedispatchCost ∧
        g.downRedispatchCost ≤ g.upRedispatchCost ∧
        0 ≤ g.minPower ∧ g.minPower ≤ g.maxPower ∧
        0 ≤ g.rampUp ∧ 0 ≤ g.rampDown ∧
        0 ≤ g.initCommit ∧ g.initCommit ≤ 1 ∧
        g.initCommit * g.minPower ≤ g.initPower ∧ g.initPower ≤ g.initCommit * g.maxPower := Iff.rfl

/-- Variable renewable energy (VRE) generation unit connected to a grid bus `bus : Bus` with
installed power capacity `capacity : ℝ`. -/
@[ext]
structure VreUnit (Bus : Type*) where
  /-- Grid bus where the VRE producer is connected. -/
  bus : Bus
  /-- Installed VRE power capacity `\overline{W}_k` (MW). -/
  capacity : ℝ

/-- Two-settlement electricity market with DC transmission network, conventional and VRE units,
day-ahead load forecast, and finite scenario realizations of real-time demand and VRE output. -/
@[ext]
structure TwoSettlementMarket (Bus Gen Vre Line Scenario : Type*) (T : ℕ) where
  /-- Conventional generation units indexed by `Gen`. -/
  gen : Gen → ConvGenUnit Bus
  /-- Variable renewable energy units indexed by `Vre`. -/
  vre : Vre → VreUnit Bus
  /-- Sending bus of each directed transmission line `(n, m) ∈ Λ`. -/
  sendBus : Line → Bus
  /-- Receiving bus of each directed transmission line `(n, m) ∈ Λ`. -/
  recvBus : Line → Bus
  /-- Transmission line reactance `x_{n,m}`. -/
  reactance : Line → ℝ
  /-- Transmission line thermal capacity `\overline{F}_{n,m}`. -/
  lineCap : Line → ℝ
  /-- Day-ahead nodal load forecast `L_{n,t}`. -/
  daLoad : Bus → Fin T → ℝ
  /-- Real-time nodal demand realization `L_{n,t,ω}`. -/
  rtLoad : Bus → Fin T → Scenario → ℝ
  /-- Real-time VRE generation realization `\widetilde{W}_{k,t,ω}`. -/
  rtVre : Vre → Fin T → Scenario → ℝ
  /-- Value of Lost Load (cost of load shedding `C^{sh}`). -/
  voll : ℝ
  /-- Scenario probability weights `π_ω`. -/
  prob : Scenario → ℝ

/-- Physical and probabilistic validity of a two-settlement electricity market: physical
generators, nonnegative VRE capacities, positive line reactances, nonnegative line capacities and
loads, VRE realizations bounded by installed capacities, nonnegative VoLL, and valid probability
weights on `Scenario`. -/
def TwoSettlementMarket.IsPhysical {Bus Gen Vre Line Scenario : Type*} {T : ℕ}
    [Fintype Scenario] (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) : Prop :=
  (∀ i, (M.gen i).IsPhysical) ∧
    (∀ k, 0 ≤ (M.vre k).capacity) ∧
    (∀ e, 0 < M.reactance e) ∧
    (∀ e, 0 ≤ M.lineCap e) ∧
    (∀ n t, 0 ≤ M.daLoad n t) ∧
    (∀ n t ω, 0 ≤ M.rtLoad n t ω) ∧
    (∀ k t ω, 0 ≤ M.rtVre k t ω ∧ M.rtVre k t ω ≤ (M.vre k).capacity) ∧
    0 ≤ M.voll ∧
    IsProbWeights M.prob

/-- Definitional equality for `TwoSettlementMarket.IsPhysical`. -/
lemma TwoSettlementMarket.isPhysical_def {Bus Gen Vre Line Scenario : Type*} {T : ℕ}
    [Fintype Scenario] (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    M.IsPhysical =
      ((∀ i, (M.gen i).IsPhysical) ∧
        (∀ k, 0 ≤ (M.vre k).capacity) ∧
        (∀ e, 0 < M.reactance e) ∧
        (∀ e, 0 ≤ M.lineCap e) ∧
        (∀ n t, 0 ≤ M.daLoad n t) ∧
        (∀ n t ω, 0 ≤ M.rtLoad n t ω) ∧
        (∀ k t ω, 0 ≤ M.rtVre k t ω ∧ M.rtVre k t ω ≤ (M.vre k).capacity) ∧
        0 ≤ M.voll ∧
        IsProbWeights M.prob) := rfl

@[simp, grind =]
lemma TwoSettlementMarket.isPhysical_iff {Bus Gen Vre Line Scenario : Type*} {T : ℕ}
    [Fintype Scenario] (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) :
    M.IsPhysical ↔
      (∀ i, (M.gen i).IsPhysical) ∧
        (∀ k, 0 ≤ (M.vre k).capacity) ∧
        (∀ e, 0 < M.reactance e) ∧
        (∀ e, 0 ≤ M.lineCap e) ∧
        (∀ n t, 0 ≤ M.daLoad n t) ∧
        (∀ n t ω, 0 ≤ M.rtLoad n t ω) ∧
        (∀ k t ω, 0 ≤ M.rtVre k t ω ∧ M.rtVre k t ω ≤ (M.vre k).capacity) ∧
        0 ≤ M.voll ∧
        IsProbWeights M.prob := Iff.rfl

/-- Multi-segment day-ahead VRE bidding curve `(C_{k,t,s}^W, W_{k,t,s})` with `S` segments. -/
@[ext]
structure VreBidCurve (Vre : Type*) (T S : ℕ) where
  /-- Bidding price `C_{k,t,s}^W` ($/MWh) for VRE unit `k`, period `t`, segment `s`. -/
  price : Vre → Fin T → Fin S → ℝ
  /-- Bidding quantity `W_{k,t,s}` (MW) for VRE unit `k`, period `t`, segment `s`. -/
  qty : Vre → Fin T → Fin S → ℝ

/-- Validity of a multi-segment VRE bidding curve: nonnegative nondecreasing segment prices
`0 ≤ C_{k,t,1}^W ≤ ... ≤ C_{k,t,S}^W`, nonnegative segment quantities `W_{k,t,s} ≥ 0`, and
total offered quantity bounded by installed capacity `\sum_s W_{k,t,s} ≤ \overline{W}_k`. -/
def VreBidCurve.IsValid {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (b : VreBidCurve Vre T S) : Prop :=
  (∀ k t s, 0 ≤ b.price k t s) ∧
    (∀ k t, Monotone (b.price k t)) ∧
    (∀ k t s, 0 ≤ b.qty k t s) ∧
    (∀ k t, ∑ s : Fin S, b.qty k t s ≤ (M.vre k).capacity)

/-- Definitional equality for `VreBidCurve.IsValid`. -/
lemma VreBidCurve.isValid_def {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (b : VreBidCurve Vre T S) :
    b.IsValid M =
      ((∀ k t s, 0 ≤ b.price k t s) ∧
        (∀ k t, Monotone (b.price k t)) ∧
        (∀ k t s, 0 ≤ b.qty k t s) ∧
        (∀ k t, ∑ s : Fin S, b.qty k t s ≤ (M.vre k).capacity)) := rfl

@[simp, grind =]
lemma VreBidCurve.isValid_iff {Bus Gen Vre Line Scenario : Type*} {T S : ℕ}
    (M : TwoSettlementMarket Bus Gen Vre Line Scenario T) (b : VreBidCurve Vre T S) :
    b.IsValid M ↔
      (∀ k t s, 0 ≤ b.price k t s) ∧
        (∀ k t, Monotone (b.price k t)) ∧
        (∀ k t s, 0 ≤ b.qty k t s) ∧
        (∀ k t, ∑ s : Fin S, b.qty k t s ≤ (M.vre k).capacity) := Iff.rfl

end MarketParameters

end Papers.arxiv_2501_18732
