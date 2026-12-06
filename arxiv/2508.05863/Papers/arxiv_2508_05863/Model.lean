module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strategic and Detailed Operational Formulations for the Bus Fleet Electrification Problem

Formalizes the two-stage integer programming model for the multi-period bus fleet electrification
problem (BFEP) from Section 3 of Legault, Cabral, and Sun (`arXiv:2508.05863v3`):

- **Strategic variables and multi-period plan**: `StrategicIdx`, `StrategicState`,
  `StrategicPlan`, `IsStrategicFeasible` (including Eq. `(1f)` BEB acquisition targets
  `bebTarget` and conventional-bus retirement caps `retireCap`), and `bfepTotalCost`.
- **Operational variables, cyclic-time schedules, and LP relaxation**: `OperationalVars`
  over cyclic hours `ZMod T`, `IsOperationalConstraints`, `IsOperationalFeasible`,
  `IsOperationalLPFeasible`, and recourse value functions `operationalValue` (`EReal`) and
  `operationalLPValue` (`EReal`).
- **Non-vacuity witness**: `exists_feasible_bfep_witness` exhibiting a concrete multi-period,
  multi-route instance satisfying all strategic and operational constraints jointly.

## Main declarations

- `BFEPInstance`, `StrategicIdx`, `StrategicState`, `StrategicPlan`, `IsStrategicFeasible`,
  `bfepTotalCost`, `bfepOptimalValue`.
- `OperationalVars`, `IsOperationalConstraints`, `IsOperationalFeasible`,
  `IsOperationalLPFeasible`, `operationalCost`, `operationalValue`, `operationalLPValue`,
  `periodOperCost`.
- `exists_feasible_bfep_witness`.

## Source correspondence

- `main_revision_arxiv.tex:240-289`:
  strategic BFEP formulation `(1a)–(1i)` with discount factor `\gamma \in (0, 1]`.
- `main_revision_arxiv.tex:291-336`: detailed operational model `(2a)–(2k)` and its LP
  relaxation.
-/

public section

namespace Papers.arxiv_2508_05863

/-! ### Strategic Index Set, State, and Plan -/

section StrategicDefs

variable (R B I J K : Type*)

/-- Flat coordinate index set `(I × K) ⊕ J ⊕ (R × B) ⊕ R ⊕ R` for strategic decisions
`x_p = (barChi^p, tildeChi^p, barEta^p, tildeEta^p, hatEta^p)`. -/
abbrev StrategicIdx : Type _ :=
  (I × K) ⊕ J ⊕ (R × B) ⊕ R ⊕ R

/-- Strategic system state `x_p` in a single planning period, recording depot chargers
`depotCharger`, terminal fast chargers `termCharger`, depot BEBs `depotBeb`, on-route BEBs
`onRouteBeb`, and conventional buses `convBus`. -/
@[ext]
structure StrategicState where
  /-- Number of chargers of type `k` installed at depot `i` (`\bar{\chi}_{ik}`). -/
  depotCharger : I → K → ℕ
  /-- Number of fast on-route chargers installed at terminal `j` (`\widetilde{\chi}_j`). -/
  termCharger : J → ℕ
  /-- Number of depot BEBs of type `b` assigned to route `r` (`\bar{\eta}_{rb}`). -/
  depotBeb : R → B → ℕ
  /-- Number of on-route BEBs assigned to route `r` (`\widetilde{\eta}_r`). -/
  onRouteBeb : R → ℕ
  /-- Number of conventional buses assigned to route `r` (`\widehat{\eta}_r`). -/
  convBus : R → ℕ

variable {R B I J K}

/-- Coordinatewise partial order on `StrategicState`. -/
scoped instance instLEStrategicState : LE (StrategicState R B I J K) where
  le x y :=
    (∀ i k, x.depotCharger i k ≤ y.depotCharger i k) ∧
    (∀ j, x.termCharger j ≤ y.termCharger j) ∧
    (∀ r b, x.depotBeb r b ≤ y.depotBeb r b) ∧
    (∀ r, x.onRouteBeb r ≤ y.onRouteBeb r) ∧
    (∀ r, x.convBus r ≤ y.convBus r)

lemma strategicState_le_iff {x y : StrategicState R B I J K} :
    x ≤ y ↔
      (∀ i k, x.depotCharger i k ≤ y.depotCharger i k) ∧
      (∀ j, x.termCharger j ≤ y.termCharger j) ∧
      (∀ r b, x.depotBeb r b ≤ y.depotBeb r b) ∧
      (∀ r, x.onRouteBeb r ≤ y.onRouteBeb r) ∧
      (∀ r, x.convBus r ≤ y.convBus r) := Iff.rfl

/-- Coordinatewise partial order instance on `StrategicState`. -/
scoped instance instPartialOrderStrategicState : PartialOrder (StrategicState R B I J K) where
  le_refl x := ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h1 h2 :=
    ⟨fun i k ↦ (h1.1 i k).trans (h2.1 i k),
     fun j ↦ (h1.2.1 j).trans (h2.2.1 j),
     fun r b ↦ (h1.2.2.1 r b).trans (h2.2.2.1 r b),
     fun r ↦ (h1.2.2.2.1 r).trans (h2.2.2.2.1 r),
     fun r ↦ (h1.2.2.2.2 r).trans (h2.2.2.2.2 r)⟩
  le_antisymm _ _ h1 h2 := by
    ext i k <;> [exact le_antisymm (h1.1 i k) (h2.1 i k);
      exact le_antisymm (h1.2.1 i) (h2.2.1 i);
      exact le_antisymm (h1.2.2.1 i k) (h2.2.2.1 i k);
      exact le_antisymm (h1.2.2.2.1 i) (h2.2.2.2.1 i);
      exact le_antisymm (h1.2.2.2.2 i) (h2.2.2.2.2 i)]

/-- Embeds a `StrategicState` into `StrategicIdx R B I J K → ℝ`. -/
def StrategicState.toRealVec (x : StrategicState R B I J K) :
    StrategicIdx R B I J K → ℝ
  | .inl (i, k) => (x.depotCharger i k : ℝ)
  | .inr (.inl j) => (x.termCharger j : ℝ)
  | .inr (.inr (.inl (r, b))) => (x.depotBeb r b : ℝ)
  | .inr (.inr (.inr (.inl r))) => (x.onRouteBeb r : ℝ)
  | .inr (.inr (.inr (.inr r))) => (x.convBus r : ℝ)

lemma StrategicState.toRealVec_def (x : StrategicState R B I J K) (idx : StrategicIdx R B I J K) :
    x.toRealVec idx = match idx with
      | .inl (i, k) => (x.depotCharger i k : ℝ)
      | .inr (.inl j) => (x.termCharger j : ℝ)
      | .inr (.inr (.inl (r, b))) => (x.depotBeb r b : ℝ)
      | .inr (.inr (.inr (.inl r))) => (x.onRouteBeb r : ℝ)
      | .inr (.inr (.inr (.inr r))) => (x.convBus r : ℝ) := by rfl

@[simp] lemma StrategicState.toRealVec_depotCharger (x : StrategicState R B I J K)
    (i : I) (k : K) : x.toRealVec (.inl (i, k)) = x.depotCharger i k := by rfl

@[simp] lemma StrategicState.toRealVec_termCharger (x : StrategicState R B I J K)
    (j : J) : x.toRealVec (.inr (.inl j)) = x.termCharger j := by rfl

@[simp] lemma StrategicState.toRealVec_depotBeb (x : StrategicState R B I J K)
    (r : R) (b : B) : x.toRealVec (.inr (.inr (.inl (r, b)))) = x.depotBeb r b := by rfl

@[simp] lemma StrategicState.toRealVec_onRouteBeb (x : StrategicState R B I J K)
    (r : R) : x.toRealVec (.inr (.inr (.inr (.inl r)))) = x.onRouteBeb r := by rfl

@[simp] lemma StrategicState.toRealVec_convBus (x : StrategicState R B I J K)
    (r : R) : x.toRealVec (.inr (.inr (.inr (.inr r)))) = x.convBus r := by rfl

lemma strategicState_le_iff_toRealVec {x y : StrategicState R B I J K} :
    x ≤ y ↔ x.toRealVec ≤ y.toRealVec := by
  rw [strategicState_le_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ idx
    rcases idx with ⟨i, k⟩ | j | ⟨r, b⟩ | r | r
    · exact Nat.cast_le.mpr (h1 i k)
    · exact Nat.cast_le.mpr (h2 j)
    · exact Nat.cast_le.mpr (h3 r b)
    · exact Nat.cast_le.mpr (h4 r)
    · exact Nat.cast_le.mpr (h5 r)
  · intro h
    refine ⟨fun i k ↦ Nat.cast_le.mp (h (.inl (i, k))),
      fun j ↦ Nat.cast_le.mp (h (.inr (.inl j))),
      fun r b ↦ Nat.cast_le.mp (h (.inr (.inr (.inl (r, b))))),
      fun r ↦ Nat.cast_le.mp (h (.inr (.inr (.inr (.inl r))))),
      fun r ↦ Nat.cast_le.mp (h (.inr (.inr (.inr (.inr r)))))⟩

/-- Multi-period strategic trajectory `x_1, ..., x_P` indexed by `Fin numPeriods`. -/
abbrev StrategicPlan (R B I J K : Type*) (numPeriods : ℕ) : Type _ :=
  Fin numPeriods → StrategicState R B I J K

end StrategicDefs

/-! ### Operational Variables -/

section OperationalVarsDefs

/-- Operational decision variables for a single period `p`, parameterized by scalar type `α`
(`ℕ` for integer schedules, `ℝ` for the LP relaxation). Service states `s : Fin (cap b)`
index `{1, ..., s_b}` (`s.1 + 1`), idling states `s : Fin (cap b + 1)` index `{0, ..., s_b}`,
and charging states `s : Fin (cap b)` index `{0, ..., s_b - 1}`. -/
@[ext]
structure OperationalVars (R B I J K : Type*) (cap : B → ℕ) (T : ℕ) (α : Type*) where
  /-- Number of depot BEBs of type `b` in service from state `s.1 + 1` on route `r` at `t`. -/
  w : R → (b : B) → Fin (cap b) → ZMod T → α
  /-- Number of depot BEBs of type `b` idling in state `s` on route `r` at `t`. -/
  v : R → (b : B) → Fin (cap b + 1) → ZMod T → α
  /-- Number of depot BEBs of type `b` starting charge from `s` at depot `i`, charger `k`. -/
  z : R → (b : B) → I → K → Fin (cap b) → ZMod T → α
  /-- Number of on-route BEBs in service on route `r` using terminal `j` at `t`. -/
  wTilde : R → J → ZMod T → α
  /-- Number of conventional buses in service on route `r` at `t`. -/
  wHat : R → ZMod T → α

/-- Maps a scalar homomorphism or cast across all fields of `OperationalVars`. -/
def OperationalVars.map {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) :
    OperationalVars R B I J K cap T β where
  w r b s t := f (y.w r b s t)
  v r b s t := f (y.v r b s t)
  z r b i k s t := f (y.z r b i k s t)
  wTilde r j t := f (y.wTilde r j t)
  wHat r t := f (y.wHat r t)

lemma OperationalVars.map_def {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) :
    y.map f =
      { w := fun r b s t ↦ f (y.w r b s t)
        v := fun r b s t ↦ f (y.v r b s t)
        z := fun r b i k s t ↦ f (y.z r b i k s t)
        wTilde := fun r j t ↦ f (y.wTilde r j t)
        wHat := fun r t ↦ f (y.wHat r t) } := by rfl

@[simp] lemma OperationalVars.map_w {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) (r : R) (b : B) (s : Fin (cap b))
    (t : ZMod T) : (y.map f).w r b s t = f (y.w r b s t) := by rfl

@[simp] lemma OperationalVars.map_v {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) (r : R) (b : B) (s : Fin (cap b + 1))
    (t : ZMod T) : (y.map f).v r b s t = f (y.v r b s t) := by rfl

@[simp] lemma OperationalVars.map_z {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) (r : R) (b : B) (i : I) (k : K)
    (s : Fin (cap b)) (t : ZMod T) : (y.map f).z r b i k s t = f (y.z r b i k s t) := by rfl

@[simp] lemma OperationalVars.map_wTilde {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    {α β : Type*} (f : α → β) (y : OperationalVars R B I J K cap T α) (r : R) (j : J)
    (t : ZMod T) : (y.map f).wTilde r j t = f (y.wTilde r j t) := by rfl

@[simp] lemma OperationalVars.map_wHat {R B I J K : Type*} {cap : B → ℕ} {T : ℕ} {α β : Type*}
    (f : α → β) (y : OperationalVars R B I J K cap T α) (r : R) (t : ZMod T) :
    (y.map f).wHat r t = f (y.wHat r t) := by rfl

/-- Casts integer operational variables `OperationalVars ... ℕ` to real variables. -/
abbrev OperationalVars.toReal {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) : OperationalVars R B I J K cap T ℝ :=
  y.map Nat.cast

lemma OperationalVars.toReal_def {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) :
    y.toReal = y.map Nat.cast := by rfl

lemma OperationalVars.toReal_w {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) (r : R) (b : B) (s : Fin (cap b)) (t : ZMod T) :
    y.toReal.w r b s t = (y.w r b s t : ℝ) := by rfl

lemma OperationalVars.toReal_v {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) (r : R) (b : B) (s : Fin (cap b + 1)) (t : ZMod T) :
    y.toReal.v r b s t = (y.v r b s t : ℝ) := by rfl

lemma OperationalVars.toReal_z {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) (r : R) (b : B) (i : I) (k : K)
    (s : Fin (cap b)) (t : ZMod T) :
    y.toReal.z r b i k s t = (y.z r b i k s t : ℝ) := by rfl

lemma OperationalVars.toReal_wTilde {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) (r : R) (j : J) (t : ZMod T) :
    y.toReal.wTilde r j t = (y.wTilde r j t : ℝ) := by rfl

lemma OperationalVars.toReal_wHat {R B I J K : Type*} {cap : B → ℕ} {T : ℕ}
    (y : OperationalVars R B I J K cap T ℕ) (r : R) (t : ZMod T) :
    y.toReal.wHat r t = (y.wHat r t : ℝ) := by rfl

end OperationalVarsDefs

/-! ### Complete BFEP Instance and Feasibility -/

/-- Complete instance of the multi-period integrated Bus Fleet Electrification Problem (BFEP). -/
structure BFEPInstance (R B I J K : Type*) [Fintype R] [Fintype B] [Fintype I] [Fintype J]
    [Fintype K] [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] where
  /-- Number of investment periods `P`. -/
  numPeriods : ℕ
  /-- Number of cyclic operational time intervals `T` per day. -/
  numIntervals : ℕ
  /-- Positivity of `numIntervals`. -/
  numIntervals_pos : 0 < numIntervals
  /-- Battery capacity `s_b ≥ 1` of each depot BEB type `b`. -/
  batteryCap : B → ℕ
  /-- Positivity of battery capacities (`s_b ≥ 1`). -/
  batteryCap_pos : ∀ b : B, 0 < batteryCap b
  /-- Terminals `\mathcal{J}(r)` connected to route `r`. -/
  terminalsOf : R → Finset J
  /-- Fast-charger sharing factor `\rho > 0`. -/
  fastSharing : ℝ
  /-- Positivity of `fastSharing`. -/
  fastSharing_pos : 0 < fastSharing
  /-- Charging duration `\kappa_{rbiks} ≥ 1` from state `s < s_b` at `(i, k)`. -/
  chargeTime : R → (b : B) → I → K → Fin (batteryCap b) → ℕ
  /-- Positivity of charging durations. -/
  chargeTime_pos : ∀ r b i k s, 0 < chargeTime r b i k s
  /-- Minimum service-level demand `d_r^{pt}` on route `r` at period `p`, interval `t`. -/
  demand : Fin numPeriods → R → ZMod numIntervals → ℕ
  /-- Discount factor `\gamma \in (0, 1]`. -/
  discountFactor : ℝ
  /-- Positivity of discount factor. -/
  discountFactor_pos : 0 < discountFactor
  /-- Upper bound `\gamma \le 1` on discount factor. -/
  discountFactor_le_one : discountFactor ≤ 1
  /-- Initial state `x_0` prior to period `0`. -/
  initialState : StrategicState R B I J K
  /-- Period investment budget `I_p^{\mathrm{UB}}`. -/
  investBudget : Fin numPeriods → ℝ
  /-- Period minimum BEB acquisition target `\eta_p^{\mathrm{LB}}` (eq. (1f)). -/
  bebTarget : Fin numPeriods → ℕ
  /-- Period conventional-bus retirement cap `\widehat{\eta}_p^{\mathrm{UB}}` (eq. (1f)). -/
  retireCap : Fin numPeriods → ℕ
  /-- Depot charger hosting capacity `\bar{\chi}_i^{\mathrm{UB}}`. -/
  depotCap : I → ℕ
  /-- Terminal fast-charger hosting capacity `\widetilde{\chi}_j^{\mathrm{UB}}`. -/
  terminalCap : J → ℕ
  /-- Linear investment cost functional `I_p` on state changes `x_p - x_{p-1}`. -/
  investCost : Fin numPeriods → (StrategicIdx R B I J K → ℝ) →ₗ[ℝ] ℝ
  /-- Linear fixed maintenance cost functional `H_p` on state `x_p`. -/
  maintCost : Fin numPeriods → (StrategicIdx R B I J K → ℝ) →ₗ[ℝ] ℝ
  /-- Monotonicity (nonnegativity on nonnegative increments) of `H_p`. -/
  maintCost_mono : ∀ p u v, u ≤ v → maintCost p u ≤ maintCost p v
  /-- Nonnegative service cost `c^w_{ptrbs}` for depot BEBs. -/
  serviceCost : Fin numPeriods → R → (b : B) → Fin (batteryCap b) → ZMod numIntervals → ℝ
  serviceCost_nonneg : ∀ p r b s t, 0 ≤ serviceCost p r b s t
  /-- Nonnegative idling cost `c^v_{ptrbs}` for depot BEBs. -/
  idleCost : Fin numPeriods → R → (b : B) → Fin (batteryCap b + 1) → ZMod numIntervals → ℝ
  idleCost_nonneg : ∀ p r b s t, 0 ≤ idleCost p r b s t
  /-- Nonnegative charging cost `c^z_{ptrbiks}` for depot BEBs. -/
  chargeCost :
    Fin numPeriods → R → (b : B) → I → K → Fin (batteryCap b) → ZMod numIntervals → ℝ
  chargeCost_nonneg : ∀ p r b i k s t, 0 ≤ chargeCost p r b i k s t
  /-- Nonnegative operating cost `c^{\widetilde{w}}_{ptrj}` for on-route BEBs. -/
  onRouteCost : Fin numPeriods → R → J → ZMod numIntervals → ℝ
  onRouteCost_nonneg : ∀ p r j t, 0 ≤ onRouteCost p r j t
  /-- Nonnegative operating cost `c^{\widehat{w}}_{ptr}` for conventional buses. -/
  convCost : Fin numPeriods → R → ZMod numIntervals → ℝ
  convCost_nonneg : ∀ p r t, 0 ≤ convCost p r t

namespace BFEPInstance

section BasicAPI

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Scoped `NeZero inst.numIntervals` derived from `inst.numIntervals_pos`. -/
scoped instance instNeZeroNumIntervals (inst : BFEPInstance R B I J K) :
    NeZero inst.numIntervals := ⟨inst.numIntervals_pos.ne'⟩

variable (inst : BFEPInstance R B I J K)

/-- `NeZero inst.numIntervals` lemma form. -/
lemma neZero_numIntervals : NeZero inst.numIntervals := ⟨inst.numIntervals_pos.ne'⟩

/-- Set `\mathcal{R}(j)` of routes connected to terminal `j`. -/
def routesOf (j : J) : Finset R :=
  Finset.univ.filter fun r ↦ j ∈ inst.terminalsOf r

lemma routesOf_def (j : J) :
    inst.routesOf j = Finset.univ.filter fun r ↦ j ∈ inst.terminalsOf r := by rfl

@[simp] lemma mem_routesOf_iff {j : J} {r : R} :
    r ∈ inst.routesOf j ↔ j ∈ inst.terminalsOf r := by
  simp [routesOf_def]

/-- Previous state `x_{p-1}` in a strategic plan `x`, returning `inst.initialState` at `p = 0`. -/
def prevState (x : StrategicPlan R B I J K inst.numPeriods) (p : Fin inst.numPeriods) :
    StrategicState R B I J K :=
  if _h : p.1 = 0 then inst.initialState else x ⟨p.1 - 1, by omega⟩

lemma prevState_def (x : StrategicPlan R B I J K inst.numPeriods) (p : Fin inst.numPeriods) :
    inst.prevState x p =
      if _ : p.1 = 0 then inst.initialState else x ⟨p.1 - 1, by omega⟩ := by rfl

@[simp] lemma prevState_zero (x : StrategicPlan R B I J K inst.numPeriods)
    (hp : 0 < inst.numPeriods) :
    inst.prevState x ⟨0, hp⟩ = inst.initialState := by rfl

@[simp] lemma prevState_succ (x : StrategicPlan R B I J K inst.numPeriods) (p : ℕ)
    (hp : p + 1 < inst.numPeriods) :
    inst.prevState x ⟨p + 1, hp⟩ = x ⟨p, Nat.lt_of_succ_lt hp⟩ := by
  simp [prevState_def]

/-- Period `p` investment cost `I_p(x_p - x_{p-1})`. -/
def periodInvestCost (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) : ℝ :=
  inst.investCost p ((x p).toRealVec - (inst.prevState x p).toRealVec)

lemma periodInvestCost_def (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) :
    inst.periodInvestCost x p =
      inst.investCost p ((x p).toRealVec - (inst.prevState x p).toRealVec) := by rfl

@[simp] lemma periodInvestCost_apply (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) :
    inst.periodInvestCost x p =
      inst.investCost p ((x p).toRealVec - (inst.prevState x p).toRealVec) := by rfl

/-- Strategic feasibility constraints (1b)–(1i) of `main_revision_arxiv.tex:248-284`. -/
def IsStrategicFeasible (x : StrategicPlan R B I J K inst.numPeriods) : Prop :=
  ∀ p : Fin inst.numPeriods,
    let xp := x p
    let xm := inst.prevState x p
    inst.periodInvestCost x p ≤ inst.investBudget p ∧
    (∀ i k, xm.depotCharger i k ≤ xp.depotCharger i k) ∧
    (∀ j, xm.termCharger j ≤ xp.termCharger j) ∧
    (∀ b, ∑ r : R, xm.depotBeb r b ≤ ∑ r : R, xp.depotBeb r b) ∧
    (∑ r : R, xm.onRouteBeb r ≤ ∑ r : R, xp.onRouteBeb r) ∧
    (∑ r : R, xp.convBus r ≤ ∑ r : R, xm.convBus r) ∧
    (inst.bebTarget p ≤ (∑ r : R, ∑ b : B, xp.depotBeb r b) + ∑ r : R, xp.onRouteBeb r) ∧
    (∑ r : R, xp.convBus r ≤ inst.retireCap p) ∧
    (∀ i, ∑ k : K, xp.depotCharger i k ≤ inst.depotCap i) ∧
    (∀ j, xp.termCharger j ≤ inst.terminalCap j)

lemma isStrategicFeasible_def (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.IsStrategicFeasible x =
      (∀ p : Fin inst.numPeriods,
        let xp := x p
        let xm := inst.prevState x p
        inst.periodInvestCost x p ≤ inst.investBudget p ∧
        (∀ i k, xm.depotCharger i k ≤ xp.depotCharger i k) ∧
        (∀ j, xm.termCharger j ≤ xp.termCharger j) ∧
        (∀ b, ∑ r : R, xm.depotBeb r b ≤ ∑ r : R, xp.depotBeb r b) ∧
        (∑ r : R, xm.onRouteBeb r ≤ ∑ r : R, xp.onRouteBeb r) ∧
        (∑ r : R, xp.convBus r ≤ ∑ r : R, xm.convBus r) ∧
        (inst.bebTarget p ≤ (∑ r : R, ∑ b : B, xp.depotBeb r b) + ∑ r : R, xp.onRouteBeb r) ∧
        (∑ r : R, xp.convBus r ≤ inst.retireCap p) ∧
        (∀ i, ∑ k : K, xp.depotCharger i k ≤ inst.depotCap i) ∧
        (∀ j, xp.termCharger j ≤ inst.terminalCap j)) := by rfl

@[simp] lemma isStrategicFeasible_iff {x : StrategicPlan R B I J K inst.numPeriods} :
    inst.IsStrategicFeasible x ↔
      ∀ p : Fin inst.numPeriods,
        let xp := x p
        let xm := inst.prevState x p
        inst.periodInvestCost x p ≤ inst.investBudget p ∧
        (∀ i k, xm.depotCharger i k ≤ xp.depotCharger i k) ∧
        (∀ j, xm.termCharger j ≤ xp.termCharger j) ∧
        (∀ b, ∑ r : R, xm.depotBeb r b ≤ ∑ r : R, xp.depotBeb r b) ∧
        (∑ r : R, xm.onRouteBeb r ≤ ∑ r : R, xp.onRouteBeb r) ∧
        (∑ r : R, xp.convBus r ≤ ∑ r : R, xm.convBus r) ∧
        (inst.bebTarget p ≤ (∑ r : R, ∑ b : B, xp.depotBeb r b) + ∑ r : R, xp.onRouteBeb r) ∧
        (∑ r : R, xp.convBus r ≤ inst.retireCap p) ∧
        (∀ i, ∑ k : K, xp.depotCharger i k ≤ inst.depotCap i) ∧
        (∀ j, xp.termCharger j ≤ inst.terminalCap j) := Iff.rfl

lemma IsStrategicFeasible.beb_sum_ge_target {inst : BFEPInstance R B I J K}
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x)
    (p : Fin inst.numPeriods) :
    inst.bebTarget p ≤ (∑ r : R, ∑ b : B, (x p).depotBeb r b) + ∑ r : R, (x p).onRouteBeb r :=
  (hx p).2.2.2.2.2.2.1

lemma IsStrategicFeasible.convBus_sum_le_retireCap {inst : BFEPInstance R B I J K}
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x)
    (p : Fin inst.numPeriods) :
    ∑ r : R, (x p).convBus r ≤ inst.retireCap p :=
  (hx p).2.2.2.2.2.2.2.1

lemma IsStrategicFeasible.termCharger_le {inst : BFEPInstance R B I J K}
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x)
    (p : Fin inst.numPeriods) (j : J) :
    (x p).termCharger j ≤ inst.terminalCap j :=
  (hx p).2.2.2.2.2.2.2.2.2 j

/-- Operational objective cost `∑_r c^y_{pr}^T y_{pr}` for a real operational plan `y`. -/
def operationalCost (p : Fin inst.numPeriods)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : ℝ :=
  ∑ r : R,
    ((∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
        inst.serviceCost p r b s t * y.w r b s t) +
     (∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
        inst.idleCost p r b s t * y.v r b s t) +
     (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ t : ZMod inst.numIntervals, inst.chargeCost p r b i k s t * y.z r b i k s t) +
     (∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
        inst.onRouteCost p r j t * y.wTilde r j t) +
     (∑ t : ZMod inst.numIntervals, inst.convCost p r t * y.wHat r t))

lemma operationalCost_def (p : Fin inst.numPeriods)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.operationalCost p y =
      ∑ r : R,
        ((∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
            inst.serviceCost p r b s t * y.w r b s t) +
         (∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
            inst.idleCost p r b s t * y.v r b s t) +
         (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
            ∑ t : ZMod inst.numIntervals, inst.chargeCost p r b i k s t * y.z r b i k s t) +
         (∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
            inst.onRouteCost p r j t * y.wTilde r j t) +
         (∑ t : ZMod inst.numIntervals, inst.convCost p r t * y.wHat r t)) := by rfl

@[simp] lemma operationalCost_apply (p : Fin inst.numPeriods)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.operationalCost p y =
      ∑ r : R,
        ((∑ b : B, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
            inst.serviceCost p r b s t * y.w r b s t) +
         (∑ b : B, ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals,
            inst.idleCost p r b s t * y.v r b s t) +
         (∑ b : B, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
            ∑ t : ZMod inst.numIntervals, inst.chargeCost p r b i k s t * y.z r b i k s t) +
         (∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
            inst.onRouteCost p r j t * y.wTilde r j t) +
         (∑ t : ZMod inst.numIntervals, inst.convCost p r t * y.wHat r t)) := by rfl

/-- Nonnegativity of all variables in a real operational plan `y`. -/
def OperationalVars.Nonneg
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  (∀ r b s t, 0 ≤ y.w r b s t) ∧
  (∀ r b s t, 0 ≤ y.v r b s t) ∧
  (∀ r b i k s t, 0 ≤ y.z r b i k s t) ∧
  (∀ r j t, 0 ≤ y.wTilde r j t) ∧
  (∀ r t, 0 ≤ y.wHat r t)

lemma operationalVars_nonneg_def
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    OperationalVars.Nonneg inst y =
      ((∀ r b s t, 0 ≤ y.w r b s t) ∧
       (∀ r b s t, 0 ≤ y.v r b s t) ∧
       (∀ r b i k s t, 0 ≤ y.z r b i k s t) ∧
       (∀ r j t, 0 ≤ y.wTilde r j t) ∧
       (∀ r t, 0 ≤ y.wHat r t)) := by rfl

@[simp] lemma operationalVars_nonneg_iff
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} :
    OperationalVars.Nonneg inst y ↔
      (∀ r b s t, 0 ≤ y.w r b s t) ∧
      (∀ r b s t, 0 ≤ y.v r b s t) ∧
      (∀ r b i k s t, 0 ≤ y.z r b i k s t) ∧
      (∀ r j t, 0 ≤ y.wTilde r j t) ∧
      (∀ r t, 0 ≤ y.wHat r t) := Iff.rfl

lemma operationalVars_nonneg_toReal
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    OperationalVars.Nonneg inst y.toReal :=
  ⟨fun _ _ _ _ ↦ Nat.cast_nonneg _,
   fun _ _ _ _ ↦ Nat.cast_nonneg _,
   fun _ _ _ _ _ _ ↦ Nat.cast_nonneg _,
   fun _ _ _ ↦ Nat.cast_nonneg _,
   fun _ _ ↦ Nat.cast_nonneg _⟩

/-- Nonnegativity of `operationalCost` when `y` is nonnegative. -/
lemma operationalCost_nonneg (p : Fin inst.numPeriods)
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : OperationalVars.Nonneg inst y) :
    0 ≤ inst.operationalCost p y := by
  rw [operationalCost_apply]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.serviceCost_nonneg p r b s t) (hy.1 r b s t)
  · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.idleCost_nonneg p r b s t) (hy.2.1 r b s t)
  · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.chargeCost_nonneg p r b i k s t) (hy.2.2.1 r b i k s t)
  · exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.onRouteCost_nonneg p r j t) (hy.2.2.2.1 r j t)
  · exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (inst.convCost_nonneg p r t) (hy.2.2.2.2 r t)

/-- Detailed operational constraints (2b)–(2k) of `main_revision_arxiv.tex:305-333` evaluated on
real operational variables `y`, given period `p` and strategic state `xp`. Unused `wTilde` entries
for `j ∉ inst.terminalsOf r` are pinned to `0`. -/
def IsOperationalConstraints (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  -- (2b) Depot charging capacity
  (∀ i : I, ∀ k : K, ∀ t : ZMod inst.numIntervals,
    ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤ (xp.depotCharger i k : ℝ)) ∧
  -- (2c) Terminal fast-charging capacity
  (∀ j : J, ∀ t : ZMod inst.numIntervals,
    ∑ r ∈ inst.routesOf j, y.wTilde r j t ≤ inst.fastSharing * (xp.termCharger j : ℝ)) ∧
  -- (2d) Service-level demand satisfaction
  (∀ r : R, ∀ t : ZMod inst.numIntervals,
    (inst.demand p r t : ℝ) ≤
      (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
      (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
  -- (2e) Flow balance at fully charged state s = s_b
  (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
    let sb := inst.batteryCap b
    let hpos := inst.batteryCap_pos b
    y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
      (∑ i : I, ∑ k : K, ∑ s' : Fin sb,
        y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
      y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1)) ∧
  -- (2f) Flow balance at intermediate states 1 ≤ s < s_b
  (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals, ∀ s : ℕ, (hs1 : 1 ≤ s) →
    (hs2 : s < inst.batteryCap b) →
    y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
        (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
      y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
  -- (2g) Flow balance at depleted state s = 0
  (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
    let hpos := inst.batteryCap_pos b
    (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t =
      y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
  -- (2h) Depot BEB fleet size at t = 0
  (∀ r : R, ∀ b : B,
    (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ)) ∧
  -- (2i) On-route BEB and conventional bus fleet sizes
  (∀ r : R, ∀ t : ZMod inst.numIntervals,
    ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ)) ∧
  (∀ r : R, ∀ t : ZMod inst.numIntervals, y.wHat r t ≤ (xp.convBus r : ℝ)) ∧
  -- Domain discipline for disconnected terminal variables
  (∀ r : R, ∀ j : J, j ∉ inst.terminalsOf r → ∀ t : ZMod inst.numIntervals, y.wTilde r j t = 0)

lemma isOperationalConstraints_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsOperationalConstraints p xp y =
      ((∀ i : I, ∀ k : K, ∀ t : ZMod inst.numIntervals,
        ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤ (xp.depotCharger i k : ℝ)) ∧
      (∀ j : J, ∀ t : ZMod inst.numIntervals,
        ∑ r ∈ inst.routesOf j, y.wTilde r j t ≤
          inst.fastSharing * (xp.termCharger j : ℝ)) ∧
      (∀ r : R, ∀ t : ZMod inst.numIntervals,
        (inst.demand p r t : ℝ) ≤
          (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
          (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
      (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
        let sb := inst.batteryCap b
        let hpos := inst.batteryCap_pos b
        y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
          (∑ i : I, ∑ k : K, ∑ s' : Fin sb,
            y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
          y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1)) ∧
      (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals, ∀ s : ℕ, (hs1 : 1 ≤ s) →
        (hs2 : s < inst.batteryCap b) →
        y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
            (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
          y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
      (∀ r : R, ∀ b : B, ∀ t : ZMod inst.numIntervals,
        let hpos := inst.batteryCap_pos b
        (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t =
          y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
      (∀ r : R, ∀ b : B,
        (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
        (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
        (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (xp.depotBeb r b : ℝ)) ∧
      (∀ r : R, ∀ t : ZMod inst.numIntervals,
        ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ (xp.onRouteBeb r : ℝ)) ∧
      (∀ r : R, ∀ t : ZMod inst.numIntervals, y.wHat r t ≤ (xp.convBus r : ℝ)) ∧
      (∀ r : R, ∀ j : J, j ∉ inst.terminalsOf r → ∀ t : ZMod inst.numIntervals,
        y.wTilde r j t = 0)) := by rfl

/-- Integer operational feasibility for problem (2) at period `p` and strategic state `xp`. -/
def IsOperationalFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  inst.IsOperationalConstraints p xp y.toReal

lemma isOperationalFeasible_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsOperationalFeasible p xp y = inst.IsOperationalConstraints p xp y.toReal := by rfl

@[simp] lemma isOperationalFeasible_iff {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsOperationalFeasible p xp y ↔ inst.IsOperationalConstraints p xp y.toReal := Iff.rfl

/-- LP-relaxation operational feasibility for problem (2) at period `p` and strategic state `xp`.
-/
def IsOperationalLPFeasible (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  OperationalVars.Nonneg inst y ∧ inst.IsOperationalConstraints p xp y

lemma isOperationalLPFeasible_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsOperationalLPFeasible p xp y =
      (OperationalVars.Nonneg inst y ∧ inst.IsOperationalConstraints p xp y) := by rfl

@[simp] lemma isOperationalLPFeasible_iff {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} :
    inst.IsOperationalLPFeasible p xp y ↔
      OperationalVars.Nonneg inst y ∧ inst.IsOperationalConstraints p xp y := Iff.rfl

lemma IsOperationalFeasible.toLP {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) :
    inst.IsOperationalLPFeasible p xp y.toReal :=
  ⟨operationalVars_nonneg_toReal inst y, hy⟩

/-- Extended-real operational value `\mathcal{Q}_p(x_p) ∈ EReal` (`⊤` if infeasible). -/
noncomputable def operationalValue (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    EReal :=
  sInf ((fun y ↦ (inst.operationalCost p y.toReal : EReal)) ''
    {y | inst.IsOperationalFeasible p xp y})

lemma operationalValue_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.operationalValue p xp =
      sInf ((fun y ↦ (inst.operationalCost p y.toReal : EReal)) ''
        {y | inst.IsOperationalFeasible p xp y}) := by rfl

/-- Extended-real LP-relaxation value `\mathcal{Q}_p^{\mathrm{LP}}(x_p) ∈ EReal`. -/
noncomputable def operationalLPValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) : EReal :=
  sInf ((fun y ↦ (inst.operationalCost p y : EReal)) ''
    {y | inst.IsOperationalLPFeasible p xp y})

lemma operationalLPValue_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.operationalLPValue p xp =
      sInf ((fun y ↦ (inst.operationalCost p y : EReal)) ''
        {y | inst.IsOperationalLPFeasible p xp y}) := by rfl

lemma operationalValue_eq_top_of_infeasible (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) (h : ¬ ∃ y, inst.IsOperationalFeasible p xp y) :
    inst.operationalValue p xp = ⊤ := by
  have hemp : {y | inst.IsOperationalFeasible p xp y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun y hy ↦ h ⟨y, hy⟩
  rw [operationalValue_def, hemp, Set.image_empty, sInf_empty]

lemma operationalValue_le_cost {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) :
    inst.operationalValue p xp ≤ (inst.operationalCost p y.toReal : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

lemma operationalLPValue_le_cost {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalLPFeasible p xp y) :
    inst.operationalLPValue p xp ≤ (inst.operationalCost p y : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

lemma operationalValue_nonneg (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    0 ≤ inst.operationalValue p xp := by
  rw [operationalValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, _, rfl⟩
  exact EReal.coe_nonneg.mpr
    (inst.operationalCost_nonneg p (operationalVars_nonneg_toReal inst y))

lemma operationalLPValue_nonneg (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    0 ≤ inst.operationalLPValue p xp := by
  rw [operationalLPValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_nonneg.mpr (inst.operationalCost_nonneg p hy.1)

lemma operationalLPValue_le_operationalValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) :
    inst.operationalLPValue p xp ≤ inst.operationalValue p xp := by
  rw [operationalLPValue_def, operationalValue_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.toReal, hy.toLP, rfl⟩

/-- Period `p` operational maintenance + scheduling cost `O_p(x_p) = H_p(x_p) + Q_p(x_p)`. -/
noncomputable def periodOperCost (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    EReal :=
  (inst.maintCost p xp.toRealVec : EReal) + inst.operationalValue p xp

lemma periodOperCost_def (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.periodOperCost p xp =
      (inst.maintCost p xp.toRealVec : EReal) + inst.operationalValue p xp := by rfl

/-- Total discounted BFEP objective (1a) over `p ∈ Fin numPeriods`, with 1-indexed discount
powers `discountFactor ^ (p.1 + 1)` matching `\sum_{p=1}^P \gamma^p (...)` in Eq. `(1a)`. -/
noncomputable def bfepTotalCost (x : StrategicPlan R B I J K inst.numPeriods) : EReal :=
  ∑ p : Fin inst.numPeriods, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
    ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p))

lemma bfepTotalCost_def (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.bfepTotalCost x =
      ∑ p : Fin inst.numPeriods, ((inst.discountFactor ^ (p.1 + 1) : ℝ) : EReal) *
        ((inst.periodInvestCost x p : EReal) + inst.periodOperCost p (x p)) := by rfl

/-- Optimal BFEP objective value over all strategically feasible plans. -/
noncomputable def bfepOptimalValue : EReal :=
  sInf (inst.bfepTotalCost '' {x | inst.IsStrategicFeasible x})

lemma bfepOptimalValue_def :
    inst.bfepOptimalValue = sInf (inst.bfepTotalCost '' {x | inst.IsStrategicFeasible x}) := by rfl

end BasicAPI

end BFEPInstance

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness: there exists a nontrivial multi-period, multi-route BFEP instance
admitting a strategically feasible plan whose operational subproblem is feasible in every period.
-/
theorem exists_feasible_bfep_witness :
    ∃ (inst : BFEPInstance (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1)),
      inst.numPeriods = 2 ∧
      inst.numIntervals = 2 ∧
      ∃ x : StrategicPlan (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.numPeriods,
        inst.IsStrategicFeasible x ∧
        ∀ p : Fin inst.numPeriods, ∃ y, inst.IsOperationalFeasible p (x p) y := by
  let x0 : StrategicState (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 0
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 0
      convBus := fun _ ↦ 1 }
  let inst : BFEPInstance (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { numPeriods := 2
      numIntervals := 2
      numIntervals_pos := by decide
      batteryCap := fun _ ↦ 1
      batteryCap_pos := fun _ ↦ by decide
      terminalsOf := fun _ ↦ Finset.univ
      fastSharing := 1
      fastSharing_pos := by norm_num
      chargeTime := fun _ _ _ _ _ ↦ 1
      chargeTime_pos := fun _ _ _ _ _ ↦ by decide
      demand := fun _ _ _ ↦ 1
      discountFactor := 9 / 10
      discountFactor_pos := by norm_num
      discountFactor_le_one := by norm_num
      initialState := x0
      investBudget := fun _ ↦ 10
      bebTarget := fun _ ↦ 2
      retireCap := fun p ↦ if p.1 = 0 then 2 else 0
      depotCap := fun _ ↦ 2
      terminalCap := fun _ ↦ 2
      investCost := fun _ ↦
        { toFun := fun v ↦ v (.inr (.inl 0)) + v (.inr (.inr (.inr (.inl 0)))) +
            v (.inr (.inr (.inr (.inl 1))))
          map_add' := fun a b ↦ by simp; ring
          map_smul' := fun c a ↦ by simp; ring }
      maintCost := fun _ ↦ 0
      maintCost_mono := fun _ _ _ _ ↦ le_rfl
      serviceCost := fun _ _ _ _ _ ↦ 1
      serviceCost_nonneg := fun _ _ _ _ _ ↦ by norm_num
      idleCost := fun _ _ _ _ _ ↦ 0
      idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
      chargeCost := fun _ _ _ _ _ _ _ ↦ 1
      chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ by norm_num
      onRouteCost := fun _ _ _ _ ↦ 1
      onRouteCost_nonneg := fun _ _ _ _ ↦ by norm_num
      convCost := fun _ _ _ ↦ 2
      convCost_nonneg := fun _ _ _ ↦ by norm_num }
  let x1 : StrategicState (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 2
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 1
      convBus := fun _ ↦ 1 }
  let x2 : StrategicState (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 2
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 1
      convBus := fun _ ↦ 0 }
  let x : StrategicPlan (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.numPeriods :=
    fun p ↦ if p.1 = 0 then x1 else x2
  refine ⟨inst, rfl, rfl, x, ?_, ?_⟩
  · rw [BFEPInstance.isStrategicFeasible_iff]
    intro p
    fin_cases p
    · refine ⟨?_, fun _ _ ↦ le_rfl, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [BFEPInstance.periodInvestCost_apply, BFEPInstance.prevState_def, x, x1, x0, inst]
        norm_num
      · intro _; simp [x, x1, x0, inst, BFEPInstance.prevState_def]
      · simp [x, x1, x0, inst, BFEPInstance.prevState_def]
      · simp [x, x1, x0, inst, BFEPInstance.prevState_def]
      · simp [x, x1, inst]
      · simp [x, x1, inst]
      · intro _; simp [x, x1, inst]
      · intro _; simp [x, x1, inst]
    · refine ⟨?_, fun _ _ ↦ le_rfl, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [BFEPInstance.periodInvestCost_apply, BFEPInstance.prevState_def, x, x2, x1, inst]
      · intro _; simp [x, x2, x1, inst, BFEPInstance.prevState_def]
      · simp [x, x2, x1, inst, BFEPInstance.prevState_def]
      · simp [x, x2, x1, inst, BFEPInstance.prevState_def]
      · simp [x, x2, inst]
      · simp [x, x2, inst]
      · intro _; simp [x, x2, inst]
      · intro _; simp [x, x2, inst]
  · intro p
    let y : OperationalVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) inst.batteryCap
        inst.numIntervals ℕ :=
      { w := fun _ _ _ _ ↦ 0
        v := fun _ _ _ _ ↦ 0
        z := fun _ _ _ _ _ _ ↦ 0
        wTilde := fun _ _ _ ↦ 1
        wHat := fun _ _ ↦ 0 }
    refine ⟨y, ?_⟩
    rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
    have hm2 : ∀ j : Fin 1, ∑ _r ∈ inst.routesOf j, (1 : ℝ) = 2 := by
      intro j; fin_cases j; simp [BFEPInstance.routesOf_def, inst]
    fin_cases p <;>
      refine ⟨fun _ _ _ ↦ by simp [y], fun j t ↦ ?_, fun r t ↦ ?_,
        fun _ _ _ ↦ by simp [y], fun _ _ _ _ _ hs2 ↦ by simp [inst] at hs2; omega,
        fun _ _ _ ↦ by simp [y], fun _ _ ↦ by simp [y],
        fun r t ↦ ?_, fun _ _ ↦ by simp [y],
        fun r j hj _ ↦ by fin_cases j; simp [inst] at hj⟩
    · simp only [OperationalVars.map_wTilde, y, Nat.cast_one]
      rw [hm2 j]; dsimp [inst, x, x1]; norm_num
    · simp only [OperationalVars.map_w, OperationalVars.map_wTilde, OperationalVars.map_wHat, y,
        Nat.cast_zero, Nat.cast_one, Finset.sum_const_zero, zero_add, add_zero]
      simp [inst]
    · simp only [OperationalVars.map_wTilde, y, Nat.cast_one]
      simp [inst, x, x1]
    · simp only [OperationalVars.map_wTilde, y, Nat.cast_one]
      rw [hm2 j]; dsimp [inst, x, x2]; norm_num
    · simp only [OperationalVars.map_w, OperationalVars.map_wTilde, OperationalVars.map_wHat, y,
        Nat.cast_zero, Nat.cast_one, Finset.sum_const_zero, zero_add, add_zero]
      simp [inst]
    · simp only [OperationalVars.map_wTilde, y, Nat.cast_one]
      simp [inst, x, x2]

end Papers.arxiv_2508_05863
