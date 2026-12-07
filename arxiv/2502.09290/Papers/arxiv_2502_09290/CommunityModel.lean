module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canchen Jiang, Ariel Liebman, Bo Jie, Hao
   Wang, "Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
   Electric Vehicles Under Uncertainties", arXiv:2502.09290, https://arxiv.org/abs/2502.09290,
   DOI: https://doi.org/10.1016/j.renene.2025.122668. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Mul

/-!
# Residential Community Model for V2X Value Stacking

Lean 4 formalization of Section 3.1 ("Residential Community Model") of Canchen Jiang, Ariel Liebman,
Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value
Stacking of Electric Vehicles Under Uncertainties* (`main.tex`,
lines 250–354).

## Main declarations

- **Parameters, physical admissibility, and decision variables**:
  `Papers.arxiv_2502_09290.CommunityParams`, `Papers.arxiv_2502_09290.IsPhysicalCommunityParams`,
  `Papers.arxiv_2502_09290.CommunityVars`.
- **EVPL partitions, parking windows, and discrete-time state transitions**:
  `Papers.arxiv_2502_09290.evSet`, `Papers.arxiv_2502_09290.evSet_pairwiseDisjoint`,
  `Papers.arxiv_2502_09290.biUnion_evSet_eq_univ`, `Papers.arxiv_2502_09290.IsParked`,
  `Papers.arxiv_2502_09290.evSocPrev`, `Papers.arxiv_2502_09290.tempPrev`,
  `Papers.arxiv_2502_09290.hvacRcStep`, `Papers.arxiv_2502_09290.hvacRcStep_eq`.
- **Feasibility and structural theorems**:
  `Papers.arxiv_2502_09290.IsCommunityFeasible`, `Papers.arxiv_2502_09290.sum_evEx_eq_sum_ev`,
  `Papers.arxiv_2502_09290.IsCommunityFeasible.ev_charge_mul_discharge_eq_zero`,
  `Papers.arxiv_2502_09290.evSoc_telescope`,
  `Papers.arxiv_2502_09290.hvacTrajectory_eq_stateRollout`.
- **Cost functionals, nonnegativity, and convexity**:
  `Papers.arxiv_2502_09290.batteryDegradationCostAt`,
  `Papers.arxiv_2502_09290.convexOn_batteryDegradationCostAt`,
  `Papers.arxiv_2502_09290.discomfortCostAtLiteral`, `Papers.arxiv_2502_09290.discomfortCostAt`,
  `Papers.arxiv_2502_09290.convexOn_discomfortCostAt`, `Papers.arxiv_2502_09290.gridCostAtTOU`,
  `Papers.arxiv_2502_09290.totalGridCostTOU`, `Papers.arxiv_2502_09290.gridCostAtTPTBranch`,
  `Papers.arxiv_2502_09290.tptEnergyCostAt`, `Papers.arxiv_2502_09290.tptPeakDemand`,
  `Papers.arxiv_2502_09290.totalGridCostTPT`.
- **Discrepancy separation and non-vacuity witnesses**:
  `Papers.arxiv_2502_09290.discomfortCostAtLiteral_ne_discomfortCostAt_witness`,
  `Papers.arxiv_2502_09290.totalGridCostTPT_ne_perSlotBranch_witness`,
  `Papers.arxiv_2502_09290.exists_communityFeasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09290v2`, Section 3.1,
lines 250–354); see `README.md#formalization-notes` for details on the Section 3.1 formalization
notes:
- EVPL partition $\mathcal{B}^1, \dots, \mathcal{B}^I$ of $\mathcal{U}$ (lines 258, 289–290,
  `eq31`): `Papers.arxiv_2502_09290.evSet`, `Papers.arxiv_2502_09290.evSet_pairwiseDisjoint`,
  `Papers.arxiv_2502_09290.biUnion_evSet_eq_univ`, `Papers.arxiv_2502_09290.sum_evEx_eq_sum_ev`.
- EV battery SOC dynamics, bounds, and binary charge/discharge exclusion (lines 262–280, `eq1`–
  `eq4`): `Papers.arxiv_2502_09290.IsParked`, `Papers.arxiv_2502_09290.evSocPrev`,
  `Papers.arxiv_2502_09290.IsCommunityFeasible`,
  `Papers.arxiv_2502_09290.IsCommunityFeasible.ev_charge_mul_discharge_eq_zero`,
  `Papers.arxiv_2502_09290.evSoc_telescope`.
- EV battery degradation cost (line 284): `Papers.arxiv_2502_09290.batteryDegradationCostAt`,
  `Papers.arxiv_2502_09290.convexOn_batteryDegradationCostAt`.
- Building RC thermal dynamics and power/temperature bounds (lines 295–312):
  `Papers.arxiv_2502_09290.tempPrev`, `Papers.arxiv_2502_09290.hvacRcStep`,
  `Papers.arxiv_2502_09290.hvacRcStep_eq`,
  `Papers.arxiv_2502_09290.hvacTrajectory_eq_stateRollout`.
- Thermal discomfort cost (line 307): `Papers.arxiv_2502_09290.discomfortCostAtLiteral`,
  `Papers.arxiv_2502_09290.discomfortCostAt`, `Papers.arxiv_2502_09290.convexOn_discomfortCostAt`.
- Power supply bounds and PV balance (lines 317–326, `eq5`, `eq_pv`): encoded in
  `Papers.arxiv_2502_09290.IsCommunityFeasible` (while `eq5_2` for local-market energy trading
  purchases $p_{\text{ETb}}^{i,t}$ pairs with the Section 4.1 value-stacking variables).
- Two-part tariff (TPT) and time-of-use (TOU) grid costs (lines 329–345):
  `Papers.arxiv_2502_09290.gridCostAtTOU`, `Papers.arxiv_2502_09290.totalGridCostTOU`,
  `Papers.arxiv_2502_09290.gridCostAtTPTBranch`, `Papers.arxiv_2502_09290.tptEnergyCostAt`,
  `Papers.arxiv_2502_09290.tptPeakDemand`, `Papers.arxiv_2502_09290.totalGridCostTPT`.
- Community net power export (lines 348–351, `eq23`): encoded in
  `Papers.arxiv_2502_09290.IsCommunityFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Parameters, physical admissibility, and decision variables -/

section ParamsAndVars

/-- Exogenous parameters for `I` residential communities, `N` electric vehicles, and `H`
discrete time slots in the V2X residential community model. -/
@[ext]
structure CommunityParams (I N H : ℕ) where
  /-- Duration `Δt` of each discrete time interval (hours). -/
  dt : ℝ
  /-- Assignment of each EV `u` to its host community EVPL `i` (partitioning `Fin N`). -/
  evGroup : Fin N → Fin I
  /-- Arrival slot `t_m^u` of EV `u`. -/
  arrivalSlot : Fin N → Fin H
  /-- Departure slot `t_n^u` of EV `u`. -/
  departureSlot : Fin N → Fin H
  /-- Initial stored energy of EV `u` upon arrival. -/
  initSoc : Fin N → ℝ
  /-- Desired stored energy `B_{EV,des}^u` of EV `u` at departure. -/
  desSoc : Fin N → ℝ
  /-- Lower energy bound `\underline{B}_{EV}^u` of EV `u`. -/
  minSoc : Fin N → ℝ
  /-- Upper energy bound `\overline{B}_{EV}^u` of EV `u`. -/
  maxSoc : Fin N → ℝ
  /-- Maximum charging power `\overline{P}_{EVc}^u` of EV `u`. -/
  maxCharge : Fin N → ℝ
  /-- Maximum discharging power `\overline{P}_{EVd}^u` of EV `u`. -/
  maxDischarge : Fin N → ℝ
  /-- Charging efficiency `μ^u ∈ [0, 1]` of EV `u`. -/
  chargeEff : Fin N → ℝ
  /-- Discharging efficiency `η^u ∈ (0, 1]` of EV `u`. -/
  dischargeEff : Fin N → ℝ
  /-- Amortized battery degradation cost coefficient `α_b`. -/
  alphaB : ℝ
  /-- Inflexible building load `P_{Bd,load}^{i,t}` of community `i` at slot `t`. -/
  bdLoad : Fin I → Fin H → ℝ
  /-- Outdoor temperature `T_{OutB}^{i,t}` of building `i` at slot `t`. -/
  outTemp : Fin I → Fin H → ℝ
  /-- Initial indoor temperature `T_{InB}^{i,0}` of building `i`. -/
  initTemp : Fin I → ℝ
  /-- Preferred indoor temperature `T_{InB}^{i,Pref}` of building `i`. -/
  prefTemp : Fin I → ℝ
  /-- Thermal capacitance `C_{AC}^i` of building `i`. -/
  capAC : Fin I → ℝ
  /-- Thermal resistance `R_{AC}^i` of building `i`. -/
  resAC : Fin I → ℝ
  /-- HVAC operating mode coefficient `μ^i` (positive for cooling, negative for heating). -/
  modeAC : Fin I → ℝ
  /-- Minimum HVAC power `\underline{P}_{AC}^i` of building `i`. -/
  minAC : Fin I → ℝ
  /-- Maximum HVAC power `\overline{P}_{AC}^i` of building `i`. -/
  maxAC : Fin I → ℝ
  /-- Thermal discomfort sensitivity coefficient `β^i` of building `i`. -/
  betaAC : Fin I → ℝ
  /-- Lower indoor temperature bound `\underline{T}^i` of building `i`. -/
  minTemp : Fin I → ℝ
  /-- Upper indoor temperature bound `\overline{T}^i` of building `i`. -/
  maxTemp : Fin I → ℝ
  /-- Maximum available local renewable generation `\overline{RE}^{i,t}`. -/
  maxRenew : Fin I → Fin H → ℝ
  /-- Maximum allowable grid power purchase `\overline{G}^i` for community `i`. -/
  maxGrid : Fin I → ℝ
  /-- Time-of-use electricity tariff `π_g^t` at slot `t`. -/
  touPrice : Fin H → ℝ
  /-- Two-part tariff volumetric energy price `π_g`. -/
  tptEnergyPrice : ℝ
  /-- Two-part tariff peak demand price `π_{peak}`. -/
  tptPeakPrice : ℝ

/-- Physical admissibility conditions on `CommunityParams I N H`: positive step length and HVAC
RC constants, valid efficiency intervals, ordered bounds containing initial/desired states,
nonnegative capacities and loads, and nonnegative tariffs. -/
def IsPhysicalCommunityParams {I N H : ℕ} (P : CommunityParams I N H) : Prop :=
  0 < P.dt ∧
  0 ≤ P.alphaB ∧
  (∀ u : Fin N,
    P.arrivalSlot u ≤ P.departureSlot u ∧
    0 ≤ P.chargeEff u ∧ P.chargeEff u ≤ 1 ∧
    0 < P.dischargeEff u ∧ P.dischargeEff u ≤ 1 ∧
    P.minSoc u ≤ P.maxSoc u ∧
    P.minSoc u ≤ P.initSoc u ∧ P.initSoc u ≤ P.maxSoc u ∧
    P.minSoc u ≤ P.desSoc u ∧ P.desSoc u ≤ P.maxSoc u ∧
    0 ≤ P.maxCharge u ∧
    0 ≤ P.maxDischarge u) ∧
  (∀ i : Fin I,
    0 < P.capAC i ∧
    0 < P.resAC i ∧
    0 ≤ P.betaAC i ∧
    P.minAC i ≤ P.maxAC i ∧
    P.minTemp i ≤ P.maxTemp i ∧
    P.minTemp i ≤ P.initTemp i ∧ P.initTemp i ≤ P.maxTemp i ∧
    0 ≤ P.maxGrid i ∧
    ∀ t : Fin H, 0 ≤ P.maxRenew i t ∧ 0 ≤ P.bdLoad i t) ∧
  0 ≤ P.tptEnergyPrice ∧
  0 ≤ P.tptPeakPrice ∧
  (∀ t : Fin H, 0 ≤ P.touPrice t)

lemma isPhysicalCommunityParams_def {I N H : ℕ} (P : CommunityParams I N H) :
    IsPhysicalCommunityParams P =
      (0 < P.dt ∧
      0 ≤ P.alphaB ∧
      (∀ u : Fin N,
        P.arrivalSlot u ≤ P.departureSlot u ∧
        0 ≤ P.chargeEff u ∧ P.chargeEff u ≤ 1 ∧
        0 < P.dischargeEff u ∧ P.dischargeEff u ≤ 1 ∧
        P.minSoc u ≤ P.maxSoc u ∧
        P.minSoc u ≤ P.initSoc u ∧ P.initSoc u ≤ P.maxSoc u ∧
        P.minSoc u ≤ P.desSoc u ∧ P.desSoc u ≤ P.maxSoc u ∧
        0 ≤ P.maxCharge u ∧
        0 ≤ P.maxDischarge u) ∧
      (∀ i : Fin I,
        0 < P.capAC i ∧
        0 < P.resAC i ∧
        0 ≤ P.betaAC i ∧
        P.minAC i ≤ P.maxAC i ∧
        P.minTemp i ≤ P.maxTemp i ∧
        P.minTemp i ≤ P.initTemp i ∧ P.initTemp i ≤ P.maxTemp i ∧
        0 ≤ P.maxGrid i ∧
        ∀ t : Fin H, 0 ≤ P.maxRenew i t ∧ 0 ≤ P.bdLoad i t) ∧
      0 ≤ P.tptEnergyPrice ∧
      0 ≤ P.tptPeakPrice ∧
      (∀ t : Fin H, 0 ≤ P.touPrice t)) := rfl

@[simp, grind =]
lemma isPhysicalCommunityParams_iff {I N H : ℕ} (P : CommunityParams I N H) :
    IsPhysicalCommunityParams P ↔
      0 < P.dt ∧
      0 ≤ P.alphaB ∧
      (∀ u : Fin N,
        P.arrivalSlot u ≤ P.departureSlot u ∧
        0 ≤ P.chargeEff u ∧ P.chargeEff u ≤ 1 ∧
        0 < P.dischargeEff u ∧ P.dischargeEff u ≤ 1 ∧
        P.minSoc u ≤ P.maxSoc u ∧
        P.minSoc u ≤ P.initSoc u ∧ P.initSoc u ≤ P.maxSoc u ∧
        P.minSoc u ≤ P.desSoc u ∧ P.desSoc u ≤ P.maxSoc u ∧
        0 ≤ P.maxCharge u ∧
        0 ≤ P.maxDischarge u) ∧
      (∀ i : Fin I,
        0 < P.capAC i ∧
        0 < P.resAC i ∧
        0 ≤ P.betaAC i ∧
        P.minAC i ≤ P.maxAC i ∧
        P.minTemp i ≤ P.maxTemp i ∧
        P.minTemp i ≤ P.initTemp i ∧ P.initTemp i ≤ P.maxTemp i ∧
        0 ≤ P.maxGrid i ∧
        ∀ t : Fin H, 0 ≤ P.maxRenew i t ∧ 0 ≤ P.bdLoad i t) ∧
      0 ≤ P.tptEnergyPrice ∧
      0 ≤ P.tptPeakPrice ∧
      (∀ t : Fin H, 0 ≤ P.touPrice t) := Iff.rfl

section PhysicalProjections
variable {I N H : ℕ} {P : CommunityParams I N H}

lemma IsPhysicalCommunityParams.dt_pos (hP : IsPhysicalCommunityParams P) : 0 < P.dt := hP.1
lemma IsPhysicalCommunityParams.alphaB_nonneg (hP : IsPhysicalCommunityParams P) :
    0 ≤ P.alphaB := hP.2.1
lemma IsPhysicalCommunityParams.arrival_le_departure (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.arrivalSlot u ≤ P.departureSlot u := (hP.2.2.1 u).1
lemma IsPhysicalCommunityParams.chargeEff_nonneg (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : 0 ≤ P.chargeEff u := (hP.2.2.1 u).2.1
lemma IsPhysicalCommunityParams.chargeEff_le_one (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.chargeEff u ≤ 1 := (hP.2.2.1 u).2.2.1
lemma IsPhysicalCommunityParams.dischargeEff_pos (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : 0 < P.dischargeEff u := (hP.2.2.1 u).2.2.2.1
lemma IsPhysicalCommunityParams.dischargeEff_le_one (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.dischargeEff u ≤ 1 := (hP.2.2.1 u).2.2.2.2.1
lemma IsPhysicalCommunityParams.minSoc_le_maxSoc (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.minSoc u ≤ P.maxSoc u := (hP.2.2.1 u).2.2.2.2.2.1
lemma IsPhysicalCommunityParams.minSoc_le_initSoc (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.minSoc u ≤ P.initSoc u := (hP.2.2.1 u).2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.initSoc_le_maxSoc (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.initSoc u ≤ P.maxSoc u := (hP.2.2.1 u).2.2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.minSoc_le_desSoc (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.minSoc u ≤ P.desSoc u := (hP.2.2.1 u).2.2.2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.desSoc_le_maxSoc (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : P.desSoc u ≤ P.maxSoc u := (hP.2.2.1 u).2.2.2.2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.maxCharge_nonneg (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : 0 ≤ P.maxCharge u := (hP.2.2.1 u).2.2.2.2.2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.maxDischarge_nonneg (hP : IsPhysicalCommunityParams P)
    (u : Fin N) : 0 ≤ P.maxDischarge u := (hP.2.2.1 u).2.2.2.2.2.2.2.2.2.2.2
lemma IsPhysicalCommunityParams.capAC_pos (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    0 < P.capAC i := (hP.2.2.2.1 i).1
lemma IsPhysicalCommunityParams.resAC_pos (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    0 < P.resAC i := (hP.2.2.2.1 i).2.1
lemma IsPhysicalCommunityParams.betaAC_nonneg (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    0 ≤ P.betaAC i := (hP.2.2.2.1 i).2.2.1
lemma IsPhysicalCommunityParams.minAC_le_maxAC (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    P.minAC i ≤ P.maxAC i := (hP.2.2.2.1 i).2.2.2.1
lemma IsPhysicalCommunityParams.minTemp_le_maxTemp (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    P.minTemp i ≤ P.maxTemp i := (hP.2.2.2.1 i).2.2.2.2.1
lemma IsPhysicalCommunityParams.minTemp_le_initTemp (hP : IsPhysicalCommunityParams P)
    (i : Fin I) : P.minTemp i ≤ P.initTemp i := (hP.2.2.2.1 i).2.2.2.2.2.1
lemma IsPhysicalCommunityParams.initTemp_le_maxTemp (hP : IsPhysicalCommunityParams P)
    (i : Fin I) : P.initTemp i ≤ P.maxTemp i := (hP.2.2.2.1 i).2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.maxGrid_nonneg (hP : IsPhysicalCommunityParams P) (i : Fin I) :
    0 ≤ P.maxGrid i := (hP.2.2.2.1 i).2.2.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.maxRenew_nonneg (hP : IsPhysicalCommunityParams P) (i : Fin I)
    (t : Fin H) : 0 ≤ P.maxRenew i t := ((hP.2.2.2.1 i).2.2.2.2.2.2.2.2 t).1
lemma IsPhysicalCommunityParams.bdLoad_nonneg (hP : IsPhysicalCommunityParams P) (i : Fin I)
    (t : Fin H) : 0 ≤ P.bdLoad i t := ((hP.2.2.2.1 i).2.2.2.2.2.2.2.2 t).2
lemma IsPhysicalCommunityParams.tptEnergyPrice_nonneg (hP : IsPhysicalCommunityParams P) :
    0 ≤ P.tptEnergyPrice := hP.2.2.2.2.1
lemma IsPhysicalCommunityParams.tptPeakPrice_nonneg (hP : IsPhysicalCommunityParams P) :
    0 ≤ P.tptPeakPrice := hP.2.2.2.2.2.1
lemma IsPhysicalCommunityParams.touPrice_nonneg (hP : IsPhysicalCommunityParams P) (t : Fin H) :
    0 ≤ P.touPrice t := hP.2.2.2.2.2.2 t

end PhysicalProjections

/-- Operational decision variables for the residential communities, EVPLs, and buildings over
the discrete horizon `Fin H`. -/
@[ext]
structure CommunityVars (I N H : ℕ) where
  /-- EV charging power `p_{EVc}^{u,t}`. -/
  pEVc : Fin N → Fin H → ℝ
  /-- EV discharging power `p_{EVd}^{u,t}`. -/
  pEVd : Fin N → Fin H → ℝ
  /-- EV battery stored energy `b_{EV}^{u,t}`. -/
  bEV : Fin N → Fin H → ℝ
  /-- Binary indicator `x^{u,t} ∈ {0, 1}` enforcing charge/discharge mutual exclusion. -/
  xBin : Fin N → Fin H → ℝ
  /-- Aggregate EVPL export/import power `p_{EV,Ex}^{i,t}` of community `i`. -/
  pEVEx : Fin I → Fin H → ℝ
  /-- Central HVAC electrical power consumption `p_{AC}^{i,t}`. -/
  pAC : Fin I → Fin H → ℝ
  /-- Indoor building temperature `T_{InB}^{i,t}`. -/
  tInB : Fin I → Fin H → ℝ
  /-- Local renewable power usage `p_{renew}^{i,t}`. -/
  pRenew : Fin I → Fin H → ℝ
  /-- Power purchased from the main grid `p_{grid}^{i,t}`. -/
  pGrid : Fin I → Fin H → ℝ
  /-- Net active power export `p_{Rc,Ex}^{i,t}` of residential community `i`. -/
  pRcEx : Fin I → Fin H → ℝ

end ParamsAndVars

/-! ### EVPL partitions, parking windows, and discrete-time state transitions -/

section Helpers

variable {I N H : ℕ}

/-- The subset `\mathcal{B}^i` of EVs assigned to community `i`'s EVPL. -/
def evSet (P : CommunityParams I N H) (i : Fin I) : Finset (Fin N) :=
  Finset.univ.filter fun u ↦ P.evGroup u = i

lemma evSet_def (P : CommunityParams I N H) (i : Fin I) :
    evSet P i = Finset.univ.filter fun u ↦ P.evGroup u = i := rfl

@[simp, grind =]
lemma mem_evSet_iff {P : CommunityParams I N H} {i : Fin I} {u : Fin N} :
    u ∈ evSet P i ↔ P.evGroup u = i := by
  simp [evSet_def]

/-- Distinct communities have disjoint EVPL fleets. -/
theorem evSet_pairwiseDisjoint (P : CommunityParams I N H) :
    (Set.univ : Set (Fin I)).PairwiseDisjoint (evSet P) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro u hui huj
  rw [mem_evSet_iff] at hui huj
  exact hij (hui.symm.trans huj)

/-- The EVPL fleets `evSet P i` partition all EVs `Finset.univ`. -/
theorem biUnion_evSet_eq_univ (P : CommunityParams I N H) :
    Finset.univ.biUnion (evSet P) = (Finset.univ : Finset (Fin N)) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_evSet_iff, true_and, iff_true]
  exact ⟨P.evGroup u, rfl⟩

/-- Parking-window membership predicate `t ∈ [t_m^u, t_n^u]` for EV `u` at slot `t`. -/
def IsParked (P : CommunityParams I N H) (u : Fin N) (t : Fin H) : Prop :=
  P.arrivalSlot u ≤ t ∧ t ≤ P.departureSlot u

lemma isParked_def (P : CommunityParams I N H) (u : Fin N) (t : Fin H) :
    IsParked P u t = (P.arrivalSlot u ≤ t ∧ t ≤ P.departureSlot u) := rfl

@[simp, grind =]
lemma isParked_iff (P : CommunityParams I N H) (u : Fin N) (t : Fin H) :
    IsParked P u t ↔ P.arrivalSlot u ≤ t ∧ t ≤ P.departureSlot u := Iff.rfl

/-- Pre-step battery energy `b_{EV}^{u,t-1}` at slot `t`: equals `P.initSoc u` at the arrival
slot (or at slot `0`), and `V.bEV u (t - 1)` otherwise. -/
def evSocPrev (P : CommunityParams I N H) (V : CommunityVars I N H)
    (u : Fin N) (t : Fin H) : ℝ :=
  if h : t = P.arrivalSlot u ∨ t.val = 0 then P.initSoc u
  else V.bEV u ⟨t.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero (not_or.mp h).2) Nat.zero_lt_one).trans
    t.isLt⟩

lemma evSocPrev_def (P : CommunityParams I N H) (V : CommunityVars I N H)
    (u : Fin N) (t : Fin H) :
    evSocPrev P V u t =
      if h : t = P.arrivalSlot u ∨ t.val = 0 then P.initSoc u
      else V.bEV u ⟨t.val - 1,
        (Nat.sub_lt (Nat.pos_of_ne_zero (not_or.mp h).2) Nat.zero_lt_one).trans t.isLt⟩ := rfl

@[simp, grind =]
lemma evSocPrev_apply (P : CommunityParams I N H) (V : CommunityVars I N H)
    (u : Fin N) (t : Fin H) :
    evSocPrev P V u t =
      if h : t = P.arrivalSlot u ∨ t.val = 0 then P.initSoc u
      else V.bEV u ⟨t.val - 1,
        (Nat.sub_lt (Nat.pos_of_ne_zero (not_or.mp h).2) Nat.zero_lt_one).trans t.isLt⟩ := rfl

lemma evSocPrev_arrival (P : CommunityParams I N H) (V : CommunityVars I N H) (u : Fin N) :
    evSocPrev P V u (P.arrivalSlot u) = P.initSoc u := by
  simp

lemma evSocPrev_zero [NeZero H] (P : CommunityParams I N H) (V : CommunityVars I N H)
    (u : Fin N) : evSocPrev P V u 0 = P.initSoc u := by
  simp

lemma evSocPrev_of_ne_of_pos (P : CommunityParams I N H) (V : CommunityVars I N H)
    {u : Fin N} {t : Fin H} (hne : t ≠ P.arrivalSlot u) (ht : 0 < t.val) :
    evSocPrev P V u t = V.bEV u ⟨t.val - 1, (Nat.sub_lt ht Nat.zero_lt_one).trans t.isLt⟩ := by
  rw [evSocPrev_apply]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨hne, ht.ne'⟩)
  · rfl

/-- Pre-step indoor temperature `T_{InB}^{i,t-1}` at slot `t`: equals `P.initTemp i` at `t = 0`,
and `V.tInB i (t - 1)` for `0 < t.val`. -/
def tempPrev (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i : Fin I) (t : Fin H) : ℝ :=
  if h : t.val = 0 then P.initTemp i
  else V.tInB i ⟨t.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans t.isLt⟩

lemma tempPrev_def (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i : Fin I) (t : Fin H) :
    tempPrev P V i t =
      if h : t.val = 0 then P.initTemp i
      else V.tInB i
        ⟨t.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans t.isLt⟩ := rfl

@[simp, grind =]
lemma tempPrev_apply (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i : Fin I) (t : Fin H) :
    tempPrev P V i t =
      if h : t.val = 0 then P.initTemp i
      else V.tInB i
        ⟨t.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans t.isLt⟩ := rfl

lemma tempPrev_zero [NeZero H] (P : CommunityParams I N H) (V : CommunityVars I N H) (i : Fin I) :
    tempPrev P V i 0 = P.initTemp i := by
  simp

lemma tempPrev_succ (P : CommunityParams I N H) (V : CommunityVars I N H) (i : Fin I)
    {k : ℕ} (hk : k + 1 < H) :
    tempPrev P V i ⟨k + 1, hk⟩ = V.tInB i ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp

/-- One-step building thermal RC transition expressed via `Dynamics.rcStep`. -/
noncomputable def hvacRcStep (P : CommunityParams I N H) (i : Fin I) (t : Fin H)
    (θ pAC : ℝ) : ℝ :=
  Dynamics.rcStep (1 / (P.capAC i * P.resAC i)) (-P.modeAC i * P.dt / P.capAC i)
    θ (P.outTemp i t) pAC 0

lemma hvacRcStep_def (P : CommunityParams I N H) (i : Fin I) (t : Fin H) (θ pAC : ℝ) :
    hvacRcStep P i t θ pAC =
      Dynamics.rcStep (1 / (P.capAC i * P.resAC i)) (-P.modeAC i * P.dt / P.capAC i)
        θ (P.outTemp i t) pAC 0 := rfl

@[simp, grind =]
lemma hvacRcStep_apply (P : CommunityParams I N H) (i : Fin I) (t : Fin H) (θ pAC : ℝ) :
    hvacRcStep P i t θ pAC =
      Dynamics.rcStep (1 / (P.capAC i * P.resAC i)) (-P.modeAC i * P.dt / P.capAC i)
        θ (P.outTemp i t) pAC 0 := rfl

/-- Closed-form equivalence between `hvacRcStep` and the paper's thermal RC update equation
when `P.resAC i ≠ 0`. -/
theorem hvacRcStep_eq (P : CommunityParams I N H) {i : Fin I} (hR : P.resAC i ≠ 0)
    (t : Fin H) (θ pAC : ℝ) :
    hvacRcStep P i t θ pAC =
      θ - (1 / (P.capAC i * P.resAC i)) *
        (θ - P.outTemp i t + P.modeAC i * P.resAC i * pAC * P.dt) := by
  rw [hvacRcStep_apply, Dynamics.rcStep_apply]
  by_cases hC : P.capAC i = 0
  · simp [hC]
  · field_simp [hC, hR]
    ring

end Helpers

/-! ### Community feasibility predicate -/

section Feasibility

variable {I N H : ℕ}

/-- Joint operational feasibility of `V : CommunityVars I N H` under parameters `P`: EV battery
dynamics, terminal desired SOC, SOC bounds, binary charge/discharge exclusion, unparked zeroing,
EVPL net export aggregation, building HVAC thermal dynamics and comfort/power bounds, local PV
usage bounds and building consumption balance, grid import bounds, and residential community net
export balance. -/
def IsCommunityFeasible (P : CommunityParams I N H) (V : CommunityVars I N H) : Prop :=
  (∀ u t, IsParked P u t →
    V.bEV u t = evSocPrev P V u t +
      P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) ∧
  (∀ u, V.bEV u (P.departureSlot u) = P.desSoc u) ∧
  (∀ u t, P.minSoc u ≤ V.bEV u t ∧ V.bEV u t ≤ P.maxSoc u) ∧
  (∀ u t, 0 ≤ V.pEVc u t ∧ V.pEVc u t ≤ P.maxCharge u * (1 - V.xBin u t)) ∧
  (∀ u t, 0 ≤ V.pEVd u t ∧ V.pEVd u t ≤ P.maxDischarge u * V.xBin u t) ∧
  (∀ u t, Optimization.IsBinary (V.xBin u t)) ∧
  (∀ u t, ¬ IsParked P u t → V.pEVc u t = 0 ∧ V.pEVd u t = 0) ∧
  (∀ i t, V.pEVEx i t = ∑ u ∈ evSet P i, (V.pEVd u t - V.pEVc u t)) ∧
  (∀ i t, V.tInB i t = hvacRcStep P i t (tempPrev P V i t) (V.pAC i t)) ∧
  (∀ i t, P.minAC i ≤ V.pAC i t ∧ V.pAC i t ≤ P.maxAC i) ∧
  (∀ i t, P.minTemp i ≤ V.tInB i t ∧ V.tInB i t ≤ P.maxTemp i) ∧
  (∀ i t, 0 ≤ V.pRenew i t ∧ V.pRenew i t ≤ P.maxRenew i t) ∧
  (∀ i t, 0 ≤ V.pGrid i t ∧ V.pGrid i t ≤ P.maxGrid i) ∧
  (∀ i t, 0 ≤ P.bdLoad i t + V.pAC i t - V.pRenew i t) ∧
  (∀ i t, V.pRcEx i t = V.pEVEx i t - (P.bdLoad i t + V.pAC i t - V.pRenew i t))

lemma isCommunityFeasible_def (P : CommunityParams I N H) (V : CommunityVars I N H) :
    IsCommunityFeasible P V =
      ((∀ u t, IsParked P u t →
        V.bEV u t = evSocPrev P V u t +
          P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) ∧
      (∀ u, V.bEV u (P.departureSlot u) = P.desSoc u) ∧
      (∀ u t, P.minSoc u ≤ V.bEV u t ∧ V.bEV u t ≤ P.maxSoc u) ∧
      (∀ u t, 0 ≤ V.pEVc u t ∧ V.pEVc u t ≤ P.maxCharge u * (1 - V.xBin u t)) ∧
      (∀ u t, 0 ≤ V.pEVd u t ∧ V.pEVd u t ≤ P.maxDischarge u * V.xBin u t) ∧
      (∀ u t, Optimization.IsBinary (V.xBin u t)) ∧
      (∀ u t, ¬ IsParked P u t → V.pEVc u t = 0 ∧ V.pEVd u t = 0) ∧
      (∀ i t, V.pEVEx i t = ∑ u ∈ evSet P i, (V.pEVd u t - V.pEVc u t)) ∧
      (∀ i t, V.tInB i t = hvacRcStep P i t (tempPrev P V i t) (V.pAC i t)) ∧
      (∀ i t, P.minAC i ≤ V.pAC i t ∧ V.pAC i t ≤ P.maxAC i) ∧
      (∀ i t, P.minTemp i ≤ V.tInB i t ∧ V.tInB i t ≤ P.maxTemp i) ∧
      (∀ i t, 0 ≤ V.pRenew i t ∧ V.pRenew i t ≤ P.maxRenew i t) ∧
      (∀ i t, 0 ≤ V.pGrid i t ∧ V.pGrid i t ≤ P.maxGrid i) ∧
      (∀ i t, 0 ≤ P.bdLoad i t + V.pAC i t - V.pRenew i t) ∧
      (∀ i t, V.pRcEx i t = V.pEVEx i t - (P.bdLoad i t + V.pAC i t - V.pRenew i t))) := rfl

@[simp, grind =]
lemma isCommunityFeasible_iff (P : CommunityParams I N H) (V : CommunityVars I N H) :
    IsCommunityFeasible P V ↔
      (∀ u t, IsParked P u t →
        V.bEV u t = evSocPrev P V u t +
          P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) ∧
      (∀ u, V.bEV u (P.departureSlot u) = P.desSoc u) ∧
      (∀ u t, P.minSoc u ≤ V.bEV u t ∧ V.bEV u t ≤ P.maxSoc u) ∧
      (∀ u t, 0 ≤ V.pEVc u t ∧ V.pEVc u t ≤ P.maxCharge u * (1 - V.xBin u t)) ∧
      (∀ u t, 0 ≤ V.pEVd u t ∧ V.pEVd u t ≤ P.maxDischarge u * V.xBin u t) ∧
      (∀ u t, Optimization.IsBinary (V.xBin u t)) ∧
      (∀ u t, ¬ IsParked P u t → V.pEVc u t = 0 ∧ V.pEVd u t = 0) ∧
      (∀ i t, V.pEVEx i t = ∑ u ∈ evSet P i, (V.pEVd u t - V.pEVc u t)) ∧
      (∀ i t, V.tInB i t = hvacRcStep P i t (tempPrev P V i t) (V.pAC i t)) ∧
      (∀ i t, P.minAC i ≤ V.pAC i t ∧ V.pAC i t ≤ P.maxAC i) ∧
      (∀ i t, P.minTemp i ≤ V.tInB i t ∧ V.tInB i t ≤ P.maxTemp i) ∧
      (∀ i t, 0 ≤ V.pRenew i t ∧ V.pRenew i t ≤ P.maxRenew i t) ∧
      (∀ i t, 0 ≤ V.pGrid i t ∧ V.pGrid i t ≤ P.maxGrid i) ∧
      (∀ i t, 0 ≤ P.bdLoad i t + V.pAC i t - V.pRenew i t) ∧
      (∀ i t, V.pRcEx i t = V.pEVEx i t - (P.bdLoad i t + V.pAC i t - V.pRenew i t)) := Iff.rfl

section FeasibleProjections
variable {P : CommunityParams I N H} {V : CommunityVars I N H}

lemma IsCommunityFeasible.ev_soc_step (hV : IsCommunityFeasible P V) {u : Fin N} {t : Fin H}
    (hp : IsParked P u t) :
    V.bEV u t = evSocPrev P V u t +
      P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt :=
  hV.1 u t hp

lemma IsCommunityFeasible.ev_soc_departure (hV : IsCommunityFeasible P V) (u : Fin N) :
    V.bEV u (P.departureSlot u) = P.desSoc u := hV.2.1 u

lemma IsCommunityFeasible.ev_soc_bounds (hV : IsCommunityFeasible P V) (u : Fin N) (t : Fin H) :
    P.minSoc u ≤ V.bEV u t ∧ V.bEV u t ≤ P.maxSoc u := hV.2.2.1 u t

lemma IsCommunityFeasible.ev_charge_bounds (hV : IsCommunityFeasible P V) (u : Fin N)
    (t : Fin H) : 0 ≤ V.pEVc u t ∧ V.pEVc u t ≤ P.maxCharge u * (1 - V.xBin u t) :=
  hV.2.2.2.1 u t

lemma IsCommunityFeasible.ev_discharge_bounds (hV : IsCommunityFeasible P V) (u : Fin N)
    (t : Fin H) : 0 ≤ V.pEVd u t ∧ V.pEVd u t ≤ P.maxDischarge u * V.xBin u t :=
  hV.2.2.2.2.1 u t

lemma IsCommunityFeasible.xBin_isBinary (hV : IsCommunityFeasible P V) (u : Fin N) (t : Fin H) :
    Optimization.IsBinary (V.xBin u t) := hV.2.2.2.2.2.1 u t

lemma IsCommunityFeasible.unparked_zero (hV : IsCommunityFeasible P V) {u : Fin N} {t : Fin H}
    (hnp : ¬ IsParked P u t) : V.pEVc u t = 0 ∧ V.pEVd u t = 0 :=
  hV.2.2.2.2.2.2.1 u t hnp

lemma IsCommunityFeasible.ev_export_eq (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    V.pEVEx i t = ∑ u ∈ evSet P i, (V.pEVd u t - V.pEVc u t) := hV.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.hvac_step (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    V.tInB i t = hvacRcStep P i t (tempPrev P V i t) (V.pAC i t) := hV.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.hvac_eq (hV : IsCommunityFeasible P V) {i : Fin I}
    (hR : P.resAC i ≠ 0) (t : Fin H) :
    V.tInB i t = tempPrev P V i t - (1 / (P.capAC i * P.resAC i)) *
      (tempPrev P V i t - P.outTemp i t + P.modeAC i * P.resAC i * V.pAC i t * P.dt) := by
  rw [hV.hvac_step i t, hvacRcStep_eq P hR]

lemma IsCommunityFeasible.ac_bounds (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    P.minAC i ≤ V.pAC i t ∧ V.pAC i t ≤ P.maxAC i := hV.2.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.temp_bounds (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    P.minTemp i ≤ V.tInB i t ∧ V.tInB i t ≤ P.maxTemp i := hV.2.2.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.renew_bounds (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    0 ≤ V.pRenew i t ∧ V.pRenew i t ≤ P.maxRenew i t := hV.2.2.2.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.grid_bounds (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    0 ≤ V.pGrid i t ∧ V.pGrid i t ≤ P.maxGrid i := hV.2.2.2.2.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.pv_balance (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    0 ≤ P.bdLoad i t + V.pAC i t - V.pRenew i t := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t

lemma IsCommunityFeasible.rc_export_eq (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    V.pRcEx i t = V.pEVEx i t - (P.bdLoad i t + V.pAC i t - V.pRenew i t) :=
  hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i t

end FeasibleProjections

end Feasibility

/-! ### Structural theorems: fleet summation, exclusivity, telescoping, and RC rollout -/

section StructuralTheorems

variable {I N H : ℕ}

/-- Total net EVPL power export across all communities equals the sum of net discharge minus
charge across all EVs. -/
theorem sum_evEx_eq_sum_ev {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hV : IsCommunityFeasible P V) (t : Fin H) :
    ∑ i : Fin I, V.pEVEx i t = ∑ u : Fin N, (V.pEVd u t - V.pEVc u t) := by
  calc
    ∑ i : Fin I, V.pEVEx i t
        = ∑ i : Fin I, ∑ u ∈ evSet P i, (V.pEVd u t - V.pEVc u t) := by
          refine Finset.sum_congr rfl fun i _ ↦ hV.ev_export_eq i t
    _ = ∑ u ∈ Finset.univ.biUnion (evSet P), (V.pEVd u t - V.pEVc u t) := by
          symm
          refine Finset.sum_biUnion ?_
          simpa [Finset.coe_univ] using evSet_pairwiseDisjoint P
    _ = ∑ u : Fin N, (V.pEVd u t - V.pEVc u t) := by
          rw [biUnion_evSet_eq_univ]

/-- Simultaneous charging and discharging exclusion: `p_{EVc}^{u,t} * p_{EVd}^{u,t} = 0`. -/
theorem IsCommunityFeasible.ev_charge_mul_discharge_eq_zero {P : CommunityParams I N H}
    {V : CommunityVars I N H} (hV : IsCommunityFeasible P V) (u : Fin N) (t : Fin H) :
    V.pEVc u t * V.pEVd u t = 0 := by
  rcases hV.xBin_isBinary u t with hx0 | hx1
  · have hd := hV.ev_discharge_bounds u t
    rw [hx0, mul_zero] at hd
    have hdz : V.pEVd u t = 0 := le_antisymm hd.2 hd.1
    rw [hdz, mul_zero]
  · have hc := hV.ev_charge_bounds u t
    rw [hx1, sub_self, mul_zero] at hc
    have hcz : V.pEVc u t = 0 := le_antisymm hc.2 hc.1
    rw [hcz, zero_mul]

/-- Closed-form telescoping battery SOC identity over any consecutive sub-interval `[a, b]`
contained in EV `u`'s parking window `[arrivalSlot u, departureSlot u]`. -/
theorem evSoc_telescope {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hV : IsCommunityFeasible P V) (u : Fin N) {a b : Fin H}
    (ha : P.arrivalSlot u ≤ a) (hab : a ≤ b) (hb : b ≤ P.departureSlot u) :
    V.bEV u b = evSocPrev P V u a +
      ∑ t ∈ Finset.Icc a b,
        (P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) := by
  let step : Fin H → ℝ := fun t ↦
    P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt
  have hnat : ∀ k : ℕ, ∀ hk : a.val + k < H,
      (⟨a.val + k, hk⟩ : Fin H) ≤ P.departureSlot u →
      V.bEV u ⟨a.val + k, hk⟩ = evSocPrev P V u a +
        ∑ t ∈ Finset.Icc a ⟨a.val + k, hk⟩, step t := by
    intro k
    induction k with
    | zero =>
      intro hk hdep
      have haeq : (⟨a.val + 0, hk⟩ : Fin H) = a := Fin.ext (Nat.add_zero a.val)
      have hpark : IsParked P u a := ⟨ha, haeq ▸ hdep⟩
      rw [haeq, Finset.Icc_self, Finset.sum_singleton]
      simpa [step, add_sub_assoc] using hV.ev_soc_step hpark
    | succ k ih =>
      intro hk hdep
      have hk_lt : a.val + k < H := Nat.lt_of_succ_lt hk
      let curr : Fin H := ⟨a.val + (k + 1), hk⟩
      let prev : Fin H := ⟨a.val + k, hk_lt⟩
      have hprev_lt : prev < curr := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hprev_dep : prev ≤ P.departureSlot u := le_trans hprev_lt.le hdep
      have hcurr_arr : P.arrivalSlot u < curr := lt_of_le_of_lt ha (by
        change a.val < a.val + (k + 1)
        omega)
      have hcurr_park : IsParked P u curr := ⟨hcurr_arr.le, hdep⟩
      have hprev_eq : evSocPrev P V u curr = V.bEV u prev := by
        simpa [curr, prev] using evSocPrev_of_ne_of_pos P V hcurr_arr.ne' (by omega)
      have hstep_curr := hV.ev_soc_step hcurr_park
      rw [hprev_eq] at hstep_curr
      have hih := ih hk_lt hprev_dep
      have hnot : curr ∉ Finset.Icc a prev := by
        simp only [Finset.mem_Icc, not_and, not_le]
        intro _
        exact hprev_lt
      have hIcc : Finset.Icc a curr = insert curr (Finset.Icc a prev) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, curr, prev]
        omega
      calc
        V.bEV u curr = V.bEV u prev + step curr := by
          simpa [step, add_sub_assoc] using hstep_curr
        _ = evSocPrev P V u a + ∑ t ∈ Finset.Icc a prev, step t + step curr := by
          rw [hih]
        _ = evSocPrev P V u a + (step curr + ∑ t ∈ Finset.Icc a prev, step t) := by
          ring
        _ = evSocPrev P V u a + ∑ t ∈ Finset.Icc a curr, step t := by
          rw [hIcc, Finset.sum_insert hnot]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  have hb_eq : (⟨a.val + k, hk ▸ b.isLt⟩ : Fin H) = b := Fin.ext hk.symm
  have hres := hnat k (hk ▸ b.isLt) (hb_eq.symm ▸ hb)
  simpa only [step, hb_eq] using hres

/-- Full-parking SOC evolution from arrival `P.arrivalSlot u` to any parked slot `b`. -/
theorem evSoc_eq_initSoc_add_sum {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hV : IsCommunityFeasible P V) (u : Fin N) {b : Fin H}
    (hab : P.arrivalSlot u ≤ b) (hb : b ≤ P.departureSlot u) :
    V.bEV u b = P.initSoc u +
      ∑ t ∈ Finset.Icc (P.arrivalSlot u) b,
        (P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) := by
  simpa [evSocPrev_arrival] using evSoc_telescope hV u le_rfl hab hb

/-- Terminal desired-SOC balance across `[arrivalSlot u, departureSlot u]`. -/
theorem desSoc_eq_initSoc_add_sum {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V) (u : Fin N) :
    P.desSoc u = P.initSoc u +
      ∑ t ∈ Finset.Icc (P.arrivalSlot u) (P.departureSlot u),
        (P.chargeEff u * V.pEVc u t * P.dt - (1 / P.dischargeEff u) * V.pEVd u t * P.dt) := by
  rw [← hV.ev_soc_departure u]
  exact evSoc_eq_initSoc_add_sum hV u (hP.arrival_le_departure u) le_rfl

/-- Indoor building temperature trajectory `V.tInB i t` matches `Dynamics.stateRollout` of
`hvacRcStep P i` from `P.initTemp i` under HVAC power control `V.pAC i`, shifted by one step
(`t.val + 1`) because `stateRollout ... 0 = P.initTemp i`. -/
theorem hvacTrajectory_eq_stateRollout {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hV : IsCommunityFeasible P V) (i : Fin I) (t : Fin H) :
    V.tInB i t =
      Dynamics.stateRollout
        (fun k θ p ↦ if hk : k < H then hvacRcStep P i ⟨k, hk⟩ θ p else θ)
        (P.initTemp i)
        (fun k ↦ if hk : k < H then V.pAC i ⟨k, hk⟩ else 0)
        (t.val + 1) := by
  let f : ℕ → ℝ → ℝ → ℝ := fun k θ p ↦ if hk : k < H then hvacRcStep P i ⟨k, hk⟩ θ p else θ
  let u : ℕ → ℝ := fun k ↦ if hk : k < H then V.pAC i ⟨k, hk⟩ else 0
  let x : ℕ → ℝ
    | 0 => P.initTemp i
    | k + 1 => if hk : k < H then V.tInB i ⟨k, hk⟩ else 0
  have hx0 : x 0 = P.initTemp i := rfl
  have hstep : ∀ k < H, x (k + 1) = f k (x k) (u k) := by
    intro k hk
    have hdyn := hV.hvac_step i ⟨k, hk⟩
    have hx_prev : x k = tempPrev P V i ⟨k, hk⟩ := by
      cases k with
      | zero => simp [x, tempPrev_apply]
      | succ m =>
        have hm : m < H := Nat.lt_of_succ_lt hk
        simp [x, hm, tempPrev_apply]
    simpa [x, f, u, hk, hx_prev] using hdyn
  have hroll := Dynamics.eq_stateRollout_of_lt hx0 hstep (Nat.succ_le_of_lt t.isLt)
  have hx_val : x (t.val + 1) = V.tInB i t := by simp only [x, t.isLt, ↓reduceDIte]
  exact hx_val.symm.trans hroll

end StructuralTheorems

/-! ### Cost functionals, nonnegativity, and convexity -/

section Costs

variable {I N H : ℕ}

/-- EV battery degradation cost `C_{battery}^t` at slot `t`. -/
def batteryDegradationCostAt (P : CommunityParams I N H) (V : CommunityVars I N H)
    (t : Fin H) : ℝ :=
  P.alphaB * ∑ u : Fin N, ((V.pEVd u t * P.dt) ^ 2 + (V.pEVc u t * P.dt) ^ 2)

lemma batteryDegradationCostAt_def (P : CommunityParams I N H) (V : CommunityVars I N H)
    (t : Fin H) :
    batteryDegradationCostAt P V t =
      P.alphaB * ∑ u : Fin N, ((V.pEVd u t * P.dt) ^ 2 + (V.pEVc u t * P.dt) ^ 2) := rfl

@[simp, grind =]
lemma batteryDegradationCostAt_apply (P : CommunityParams I N H) (V : CommunityVars I N H)
    (t : Fin H) :
    batteryDegradationCostAt P V t =
      P.alphaB * ∑ u : Fin N, ((V.pEVd u t * P.dt) ^ 2 + (V.pEVc u t * P.dt) ^ 2) := rfl

lemma batteryDegradationCostAt_nonneg {P : CommunityParams I N H}
    (hP : IsPhysicalCommunityParams P) (V : CommunityVars I N H) (t : Fin H) :
    0 ≤ batteryDegradationCostAt P V t := by
  rw [batteryDegradationCostAt_apply]
  refine mul_nonneg hP.alphaB_nonneg (Finset.sum_nonneg fun u _ ↦ ?_)
  positivity

/-- Literal thermal discomfort expression from line 307 of the source with free index `i₀`. -/
def discomfortCostAtLiteral (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) : ℝ :=
  P.betaAC i₀ * ∑ i : Fin I, (V.tInB i t - P.prefTemp i) ^ 2

lemma discomfortCostAtLiteral_def (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) :
    discomfortCostAtLiteral P V i₀ t =
      P.betaAC i₀ * ∑ i : Fin I, (V.tInB i t - P.prefTemp i) ^ 2 := rfl

@[simp, grind =]
lemma discomfortCostAtLiteral_apply (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) :
    discomfortCostAtLiteral P V i₀ t =
      P.betaAC i₀ * ∑ i : Fin I, (V.tInB i t - P.prefTemp i) ^ 2 := rfl

lemma discomfortCostAtLiteral_nonneg {P : CommunityParams I N H}
    (hP : IsPhysicalCommunityParams P) (V : CommunityVars I N H) (i₀ : Fin I) (t : Fin H) :
    0 ≤ discomfortCostAtLiteral P V i₀ t := by
  rw [discomfortCostAtLiteral_apply]
  refine mul_nonneg (hP.betaAC_nonneg i₀) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Repaired thermal discomfort cost `C_{AC}^t = ∑ i, β^i (T_{InB}^{i,t} - T_{InB}^{i,Pref})^2`
at slot `t`. -/
def discomfortCostAt (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) : ℝ :=
  ∑ i : Fin I, P.betaAC i * (V.tInB i t - P.prefTemp i) ^ 2

lemma discomfortCostAt_def (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    discomfortCostAt P V t = ∑ i : Fin I, P.betaAC i * (V.tInB i t - P.prefTemp i) ^ 2 := rfl

@[simp, grind =]
lemma discomfortCostAt_apply (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    discomfortCostAt P V t = ∑ i : Fin I, P.betaAC i * (V.tInB i t - P.prefTemp i) ^ 2 := rfl

lemma discomfortCostAt_nonneg {P : CommunityParams I N H} (hP : IsPhysicalCommunityParams P)
    (V : CommunityVars I N H) (t : Fin H) : 0 ≤ discomfortCostAt P V t := by
  rw [discomfortCostAt_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.betaAC_nonneg i) (sq_nonneg _)

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have ha' : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact ha'.add hs'

private lemma convexOn_sub_sq_proj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ (L x - c) ^ 2) := by
  have hsq : ConvexOn ℝ Set.univ (fun r : ℝ ↦ r ^ 2) := even_two.convexOn_pow
  have hshift : ConvexOn ℝ Set.univ (fun r : ℝ ↦ (r - c) ^ 2) := by
    simpa [Function.comp_def, sub_eq_neg_add] using hsq.translate_right (-c)
  simpa [Function.comp_def] using hshift.comp_linearMap L

/-- Convexity of the per-slot battery degradation cost in the EV charge/discharge vector
`(pEVc · t, pEVd · t) : (Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem convexOn_batteryDegradationCostAt (P : CommunityParams I N H) (hα : 0 ≤ P.alphaB) :
    ConvexOn ℝ Set.univ fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      P.alphaB * ∑ u : Fin N, ((x.2 u * P.dt) ^ 2 + (x.1 u * P.dt) ^ 2) := by
  have hsum : ConvexOn ℝ Set.univ fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∑ u : Fin N, ((x.2 u * P.dt) ^ 2 + (x.1 u * P.dt) ^ 2) := by
    refine convexOn_finset_sum Finset.univ fun u _ ↦ ?_
    let Lc : (Fin N → ℝ) × (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      P.dt • ((LinearMap.proj u).comp (LinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)))
    let Ld : (Fin N → ℝ) × (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      P.dt • ((LinearMap.proj u).comp (LinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))
    have hc : ConvexOn ℝ Set.univ fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (x.1 u * P.dt) ^ 2 := by
      simpa [Lc, smul_eq_mul, mul_comm] using convexOn_sub_sq_proj Lc 0
    have hd : ConvexOn ℝ Set.univ fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ (x.2 u * P.dt) ^ 2 := by
      simpa [Ld, smul_eq_mul, mul_comm] using convexOn_sub_sq_proj Ld 0
    exact hd.add hc
  simpa [smul_eq_mul] using hsum.smul hα

/-- Convexity of the repaired per-slot thermal discomfort cost in the building temperature vector
`θ : Fin I → ℝ`. -/
theorem convexOn_discomfortCostAt (P : CommunityParams I N H)
    (hβ : ∀ i : Fin I, 0 ≤ P.betaAC i) :
    ConvexOn ℝ Set.univ fun θ : Fin I → ℝ ↦
      ∑ i : Fin I, P.betaAC i * (θ i - P.prefTemp i) ^ 2 := by
  refine convexOn_finset_sum Finset.univ fun i _ ↦ ?_
  have hsq : ConvexOn ℝ Set.univ fun θ : Fin I → ℝ ↦ (θ i - P.prefTemp i) ^ 2 := by
    simpa using convexOn_sub_sq_proj (LinearMap.proj i : (Fin I → ℝ) →ₗ[ℝ] ℝ) (P.prefTemp i)
  simpa [smul_eq_mul] using hsq.smul (hβ i)

/-- Per-slot TOU grid electricity cost `∑ i, π_g^t p_{grid}^{i,t} Δt`. -/
def gridCostAtTOU (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) : ℝ :=
  ∑ i : Fin I, P.touPrice t * V.pGrid i t * P.dt

lemma gridCostAtTOU_def (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    gridCostAtTOU P V t = ∑ i : Fin I, P.touPrice t * V.pGrid i t * P.dt := rfl

@[simp, grind =]
lemma gridCostAtTOU_apply (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    gridCostAtTOU P V t = ∑ i : Fin I, P.touPrice t * V.pGrid i t * P.dt := rfl

lemma gridCostAtTOU_nonneg {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V) (t : Fin H) :
    0 ≤ gridCostAtTOU P V t := by
  rw [gridCostAtTOU_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hP.touPrice_nonneg t) (hV.grid_bounds i t).1) hP.dt_pos.le

/-- Total horizon TOU grid electricity cost `∑ t, gridCostAtTOU P V t`. -/
def totalGridCostTOU (P : CommunityParams I N H) (V : CommunityVars I N H) : ℝ :=
  ∑ t : Fin H, gridCostAtTOU P V t

lemma totalGridCostTOU_def (P : CommunityParams I N H) (V : CommunityVars I N H) :
    totalGridCostTOU P V = ∑ t : Fin H, gridCostAtTOU P V t := rfl

@[simp, grind =]
lemma totalGridCostTOU_apply (P : CommunityParams I N H) (V : CommunityVars I N H) :
    totalGridCostTOU P V = ∑ t : Fin H, gridCostAtTOU P V t := rfl

lemma totalGridCostTOU_nonneg {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V) :
    0 ≤ totalGridCostTOU P V := by
  rw [totalGridCostTOU_apply]
  exact Finset.sum_nonneg fun t _ ↦ gridCostAtTOU_nonneg hP hV t

/-- Second-branch interpretation of the literal per-slot TPT formula (lines 334–337 of the
source) with community index `i₀`, adding the peak price whenever `V.pGrid i₀ t` attains the
global grid peak across `(i, s) : Fin I × Fin H`. -/
noncomputable def gridCostAtTPTBranch (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) : ℝ :=
  P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt) +
    P.tptPeakPrice *
      (if V.pGrid i₀ t =
          Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩ (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
        then Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩ (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
        else 0)

lemma gridCostAtTPTBranch_def (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) :
    gridCostAtTPTBranch P V i₀ t =
      P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt) +
        P.tptPeakPrice *
          (if V.pGrid i₀ t =
              Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩
                (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
            then Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩
              (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
            else 0) := rfl

@[simp, grind =]
lemma gridCostAtTPTBranch_apply (P : CommunityParams I N H) (V : CommunityVars I N H)
    (i₀ : Fin I) (t : Fin H) :
    gridCostAtTPTBranch P V i₀ t =
      P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt) +
        P.tptPeakPrice *
          (if V.pGrid i₀ t =
              Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩
                (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
            then Finset.univ.sup' ⟨(i₀, t), Finset.mem_univ _⟩
              (fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
            else 0) := rfl

lemma gridCostAtTPTBranch_nonneg {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V)
    (i₀ : Fin I) (t : Fin H) : 0 ≤ gridCostAtTPTBranch P V i₀ t := by
  rw [gridCostAtTPTBranch_apply]
  refine add_nonneg ?_ ?_
  · refine mul_nonneg hP.tptEnergyPrice_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (hV.grid_bounds i t).1 hP.dt_pos.le
  · refine mul_nonneg hP.tptPeakPrice_nonneg ?_
    split_ifs with heq
    · exact Finset.le_sup'_of_le (f := fun p : Fin I × Fin H ↦ V.pGrid p.1 p.2)
        (Finset.mem_univ (i₀, t)) (hV.grid_bounds i₀ t).1
    · exact le_rfl

/-- Per-slot TPT volumetric energy cost `π_g ∑ i, p_{grid}^{i,t} Δt`. -/
def tptEnergyCostAt (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) : ℝ :=
  P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt)

lemma tptEnergyCostAt_def (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    tptEnergyCostAt P V t = P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt) := rfl

@[simp, grind =]
lemma tptEnergyCostAt_apply (P : CommunityParams I N H) (V : CommunityVars I N H) (t : Fin H) :
    tptEnergyCostAt P V t = P.tptEnergyPrice * (∑ i : Fin I, V.pGrid i t * P.dt) := rfl

/-- Horizon peak aggregate grid demand `max_{t ∈ Fin H} ∑ i, p_{grid}^{i,t}`. -/
noncomputable def tptPeakDemand [Nonempty (Fin H)] (V : CommunityVars I N H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t

lemma tptPeakDemand_def [Nonempty (Fin H)] (V : CommunityVars I N H) :
    tptPeakDemand V =
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t := rfl

@[simp, grind =]
lemma tptPeakDemand_apply [Nonempty (Fin H)] (V : CommunityVars I N H) :
    tptPeakDemand V =
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t := rfl

lemma le_tptPeakDemand [Nonempty (Fin H)] (V : CommunityVars I N H) (t : Fin H) :
    ∑ i : Fin I, V.pGrid i t ≤ tptPeakDemand V := by
  rw [tptPeakDemand_apply]
  exact Finset.le_sup' (fun s : Fin H ↦ ∑ i : Fin I, V.pGrid i s) (Finset.mem_univ t)

/-- Horizon-wide two-part tariff (TPT) electricity bill: volumetric energy charge summed over the
horizon plus a single peak-demand charge on the horizon maximum aggregate grid load. -/
noncomputable def totalGridCostTPT [Nonempty (Fin H)]
    (P : CommunityParams I N H) (V : CommunityVars I N H) : ℝ :=
  P.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, V.pGrid i t * P.dt) +
    P.tptPeakPrice *
      (Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t)

lemma totalGridCostTPT_def [Nonempty (Fin H)]
    (P : CommunityParams I N H) (V : CommunityVars I N H) :
    totalGridCostTPT P V =
      P.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, V.pGrid i t * P.dt) +
        P.tptPeakPrice *
          (Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t) := rfl

@[simp, grind =]
lemma totalGridCostTPT_apply [Nonempty (Fin H)]
    (P : CommunityParams I N H) (V : CommunityVars I N H) :
    totalGridCostTPT P V =
      P.tptEnergyPrice * (∑ t : Fin H, ∑ i : Fin I, V.pGrid i t * P.dt) +
        P.tptPeakPrice *
          (Finset.univ.sup' Finset.univ_nonempty fun t : Fin H ↦ ∑ i : Fin I, V.pGrid i t) := rfl

/-- Decomposition of the horizon TPT bill into summed per-slot volumetric energy costs plus the
horizon peak demand charge. -/
theorem totalGridCostTPT_eq_sum_energy_add_peak [Nonempty (Fin H)]
    (P : CommunityParams I N H) (V : CommunityVars I N H) :
    totalGridCostTPT P V =
      (∑ t : Fin H, tptEnergyCostAt P V t) + P.tptPeakPrice * tptPeakDemand V := by
  rw [totalGridCostTPT_apply, tptPeakDemand_apply, Finset.mul_sum]
  simp only [tptEnergyCostAt_apply]

lemma totalGridCostTPT_nonneg [Nonempty (Fin H)]
    {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V) :
    0 ≤ totalGridCostTPT P V := by
  rw [totalGridCostTPT_eq_sum_energy_add_peak]
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (mul_nonneg hP.tptPeakPrice_nonneg ?_)
  · exact mul_nonneg hP.tptEnergyPrice_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV.grid_bounds i t).1 hP.dt_pos.le)
  · obtain ⟨t₀⟩ := ‹Nonempty (Fin H)›
    exact (Finset.sum_nonneg fun i _ ↦ (hV.grid_bounds i t₀).1).trans (le_tptPeakDemand V t₀)

/-- Every single-slot energy charge plus that slot's aggregate demand weighted by `π_{peak}` is
bounded above by `totalGridCostTPT P V` when parameters and variables are feasible. -/
theorem tptEnergyCostAt_add_peak_le_totalGridCostTPT [Nonempty (Fin H)]
    {P : CommunityParams I N H} {V : CommunityVars I N H}
    (hP : IsPhysicalCommunityParams P) (hV : IsCommunityFeasible P V) (t : Fin H) :
    tptEnergyCostAt P V t + P.tptPeakPrice * (∑ i : Fin I, V.pGrid i t) ≤
      totalGridCostTPT P V := by
  rw [totalGridCostTPT_eq_sum_energy_add_peak]
  have hsingle : tptEnergyCostAt P V t ≤ ∑ s : Fin H, tptEnergyCostAt P V s :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg hP.tptEnergyPrice_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV.grid_bounds i s).1 hP.dt_pos.le))
      (Finset.mem_univ t)
  have hpeak : P.tptPeakPrice * (∑ i : Fin I, V.pGrid i t) ≤ P.tptPeakPrice * tptPeakDemand V :=
    mul_le_mul_of_nonneg_left (le_tptPeakDemand V t) hP.tptPeakPrice_nonneg
  exact add_le_add hsingle hpeak

end Costs

/-! ### Discrepancy separation and joint feasibility witnesses -/

section Witnesses

/-- Under physical and feasible parameters with heterogeneous discomfort sensitivities `β^0 ≠ β^1`,
the literal free-index discomfort cost from line 307 differs from `discomfortCostAt` for every
choice of `i₀ : Fin 2`. -/
theorem discomfortCostAtLiteral_ne_discomfortCostAt_witness :
    ∃ (P : CommunityParams 2 1 1) (V : CommunityVars 2 1 1),
      IsPhysicalCommunityParams P ∧ IsCommunityFeasible P V ∧
        ∀ i₀ : Fin 2, discomfortCostAtLiteral P V i₀ 0 ≠ discomfortCostAt P V 0 := by
  let P : CommunityParams 2 1 1 :=
    { dt := 1
      evGroup := fun _ ↦ 0
      arrivalSlot := fun _ ↦ 0
      departureSlot := fun _ ↦ 0
      initSoc := fun _ ↦ 0
      desSoc := fun _ ↦ 0
      minSoc := fun _ ↦ 0
      maxSoc := fun _ ↦ 0
      maxCharge := fun _ ↦ 0
      maxDischarge := fun _ ↦ 0
      chargeEff := fun _ ↦ 1
      dischargeEff := fun _ ↦ 1
      alphaB := 0
      bdLoad := fun _ _ ↦ 0
      outTemp := fun _ _ ↦ 1
      initTemp := fun _ ↦ 1
      prefTemp := fun _ ↦ 0
      capAC := fun _ ↦ 1
      resAC := fun _ ↦ 1
      modeAC := fun _ ↦ 1
      minAC := fun _ ↦ 0
      maxAC := fun _ ↦ 0
      betaAC := ![1, 2]
      minTemp := fun _ ↦ 0
      maxTemp := fun _ ↦ 2
      maxRenew := fun _ _ ↦ 0
      maxGrid := fun _ ↦ 0
      touPrice := fun _ ↦ 0
      tptEnergyPrice := 0
      tptPeakPrice := 0 }
  let V : CommunityVars 2 1 1 :=
    { pEVc := fun _ _ ↦ 0
      pEVd := fun _ _ ↦ 0
      bEV := fun _ _ ↦ 0
      xBin := fun _ _ ↦ 0
      pEVEx := fun _ _ ↦ 0
      pAC := fun _ _ ↦ 0
      tInB := fun _ _ ↦ 1
      pRenew := fun _ _ ↦ 0
      pGrid := fun _ _ ↦ 0
      pRcEx := fun _ _ ↦ 0 }
  refine ⟨P, V, ?_, ?_, ?_⟩
  · simp only [isPhysicalCommunityParams_iff, P]
    refine ⟨by norm_num, le_rfl, fun u ↦ ?_, fun i ↦ ?_, le_rfl, le_rfl, fun _ ↦ le_rfl⟩
    · fin_cases u; norm_num
    · fin_cases i <;> norm_num
  · simp only [isCommunityFeasible_iff, P, V]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t _; fin_cases u; fin_cases t; simp [evSocPrev_apply]
    · intro u; fin_cases u; trivial
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; norm_num
    · intro u t; fin_cases u; fin_cases t; exact Optimization.isBinary_zero
    · intro u t hnp; fin_cases u; fin_cases t; exact absurd (by simp [isParked_iff]) hnp
    · intro i t; fin_cases i <;> fin_cases t <;> simp [evSet_def]
    · intro i t; fin_cases i <;> fin_cases t <;>
        simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
  · intro i₀
    fin_cases i₀ <;> simp [discomfortCostAtLiteral_apply, discomfortCostAt_apply, P, V]
    norm_num

/-- Under physical and feasible parameters across `2` communities and `2` time slots, summing
`gridCostAtTPTBranch P V i₀ t` over `t` disagrees with `totalGridCostTPT P V` for every `i₀`. -/
theorem totalGridCostTPT_ne_perSlotBranch_witness :
    ∃ (P : CommunityParams 2 1 2) (V : CommunityVars 2 1 2),
      IsPhysicalCommunityParams P ∧ IsCommunityFeasible P V ∧
        ∀ i₀ : Fin 2, ∑ t : Fin 2, gridCostAtTPTBranch P V i₀ t ≠ totalGridCostTPT P V := by
  let P : CommunityParams 2 1 2 :=
    { dt := 1
      evGroup := fun _ ↦ 0
      arrivalSlot := fun _ ↦ 0
      departureSlot := fun _ ↦ 0
      initSoc := fun _ ↦ 0
      desSoc := fun _ ↦ 0
      minSoc := fun _ ↦ 0
      maxSoc := fun _ ↦ 0
      maxCharge := fun _ ↦ 0
      maxDischarge := fun _ ↦ 0
      chargeEff := fun _ ↦ 1
      dischargeEff := fun _ ↦ 1
      alphaB := 0
      bdLoad := ![fun _ ↦ 2, fun _ ↦ 0]
      outTemp := fun _ _ ↦ 0
      initTemp := fun _ ↦ 0
      prefTemp := fun _ ↦ 0
      capAC := fun _ ↦ 1
      resAC := fun _ ↦ 1
      modeAC := fun _ ↦ 1
      minAC := fun _ ↦ 0
      maxAC := fun _ ↦ 0
      betaAC := fun _ ↦ 0
      minTemp := fun _ ↦ 0
      maxTemp := fun _ ↦ 0
      maxRenew := fun _ _ ↦ 0
      maxGrid := fun _ ↦ 2
      touPrice := fun _ ↦ 1
      tptEnergyPrice := 1
      tptPeakPrice := 1 }
  let V : CommunityVars 2 1 2 :=
    { pEVc := fun _ _ ↦ 0
      pEVd := fun _ _ ↦ 0
      bEV := fun _ _ ↦ 0
      xBin := fun _ _ ↦ 0
      pEVEx := fun _ _ ↦ 0
      pAC := fun _ _ ↦ 0
      tInB := fun _ _ ↦ 0
      pRenew := fun _ _ ↦ 0
      pGrid := ![fun _ ↦ 2, fun _ ↦ 0]
      pRcEx := ![fun _ ↦ -2, fun _ ↦ 0] }
  refine ⟨P, V, ?_, ?_, ?_⟩
  · simp only [isPhysicalCommunityParams_iff, P]
    refine ⟨by norm_num, le_rfl, fun u ↦ ?_, fun i ↦ ?_,
      by norm_num, by norm_num, fun _ ↦ by norm_num⟩
    · fin_cases u; norm_num
    · fin_cases i
      · refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num,
          fun t ↦ by fin_cases t <;> norm_num⟩
      · refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num,
          fun t ↦ by fin_cases t <;> norm_num⟩
  · simp only [isCommunityFeasible_iff, P, V]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t _; fin_cases u; fin_cases t <;> simp [evSocPrev_apply]
    · intro u; fin_cases u; trivial
    · intro u t; fin_cases u; fin_cases t <;> norm_num
    · intro u t; fin_cases u; fin_cases t <;> norm_num
    · intro u t; fin_cases u; fin_cases t <;> norm_num
    · intro u t; fin_cases u; fin_cases t <;> exact Optimization.isBinary_zero
    · intro u t hnp; fin_cases u; fin_cases t
      · exact absurd (by simp [isParked_iff]) hnp
      · norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> simp [evSet_def]
    · intro i t; fin_cases i <;> fin_cases t <;>
        simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply]
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
  · intro i₀
    have hbranch : ∀ (j s : Fin 2),
        gridCostAtTPTBranch P V j s =
          P.tptEnergyPrice * (∑ i : Fin 2, V.pGrid i s * P.dt) +
            P.tptPeakPrice * (if V.pGrid j s = 2 then 2 else 0) := by
      intro j s
      rw [gridCostAtTPTBranch_apply]
      have hsup : Finset.univ.sup' ⟨(j, s), Finset.mem_univ _⟩
          (fun p : Fin 2 × Fin 2 ↦ V.pGrid p.1 p.2) = 2 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun ⟨i, t⟩ _ ↦ ?_
          fin_cases i <;> fin_cases t <;> simp [V]
        · exact Finset.le_sup'_of_le (f := fun p : Fin 2 × Fin 2 ↦ V.pGrid p.1 p.2)
            (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))) (by simp [V])
      rw [hsup]
    have htot : totalGridCostTPT P V = 6 := by
      rw [totalGridCostTPT_apply]
      have hpeak : (Finset.univ.sup' Finset.univ_nonempty
          fun t : Fin 2 ↦ ∑ i : Fin 2, V.pGrid i t) = 2 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun t _ ↦ ?_
          fin_cases t <;> simp [Fin.sum_univ_two, V]
        · exact Finset.le_sup'_of_le (f := fun t : Fin 2 ↦ ∑ i : Fin 2, V.pGrid i t)
            (Finset.mem_univ (0 : Fin 2)) (by simp [Fin.sum_univ_two, V])
      rw [hpeak]
      simp [Fin.sum_univ_two, P, V]
      norm_num
    rw [htot]
    simp_rw [hbranch]
    fin_cases i₀ <;> simp [Fin.sum_univ_two, P, V] <;> norm_num

/-- Non-degenerate joint physical admissibility and community feasibility witness for `I = 2`
communities, `N = 3` EVs, and `H = 4` time slots, exhibiting nonzero charging followed by nonzero
discharging, nonzero local PV generation, nonzero HVAC load, and nonconstant TOU prices. -/
theorem exists_communityFeasible_witness :
    ∃ (P : CommunityParams 2 3 4) (V : CommunityVars 2 3 4),
      IsPhysicalCommunityParams P ∧ IsCommunityFeasible P V ∧
        (∃ u : Fin 3, ∃ t₁ t₂ : Fin 4, t₁ < t₂ ∧ 0 < V.pEVc u t₁ ∧ 0 < V.pEVd u t₂) ∧
        (∃ i : Fin 2, ∃ t : Fin 4, 0 < V.pRenew i t) ∧
        (∃ i : Fin 2, ∃ t : Fin 4, 0 < V.pAC i t) ∧
        (∃ t₁ t₂ : Fin 4, P.touPrice t₁ ≠ P.touPrice t₂) := by
  let P : CommunityParams 2 3 4 :=
    { dt := 1
      evGroup := ![0, 0, 1]
      arrivalSlot := ![0, 1, 1]
      departureSlot := ![3, 2, 3]
      initSoc := ![4, 3, 2]
      desSoc := ![4, 4, 3]
      minSoc := ![1, 1, 1]
      maxSoc := ![10, 10, 10]
      maxCharge := ![5, 5, 5]
      maxDischarge := ![5, 5, 5]
      chargeEff := ![1 / 2, 1, 1]
      dischargeEff := ![1 / 2, 1, 1]
      alphaB := 1
      bdLoad := ![![3, 3, 3, 3], ![1, 1, 1, 1]]
      outTemp := ![![26, 26, 26, 26], ![20, 20, 20, 20]]
      initTemp := ![24, 22]
      prefTemp := ![24, 22]
      capAC := ![2, 2]
      resAC := ![1, 1]
      modeAC := ![1, -1]
      minAC := ![0, 0]
      maxAC := ![4, 4]
      betaAC := ![1, 2]
      minTemp := ![20, 18]
      maxTemp := ![28, 26]
      maxRenew := ![![2, 2, 2, 2], ![2, 2, 2, 2]]
      maxGrid := ![10, 10]
      touPrice := ![1, 2, 3, 1]
      tptEnergyPrice := 1
      tptPeakPrice := 2 }
  let V : CommunityVars 2 3 4 :=
    { pEVc := ![![4, 0, 0, 0], ![0, 2, 0, 0], ![0, 1, 0, 0]]
      pEVd := ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]
      bEV := ![![6, 6, 4, 4], ![3, 5, 4, 4], ![2, 3, 3, 3]]
      xBin := ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]
      pEVEx := ![![-4, -2, 2, 0], ![0, -1, 0, 0]]
      pAC := ![![2, 2, 2, 2], ![2, 2, 2, 2]]
      tInB := ![![24, 24, 24, 24], ![22, 22, 22, 22]]
      pRenew := ![![1, 2, 1, 1], ![1, 1, 2, 1]]
      pGrid := ![![8, 5, 2, 4], ![2, 3, 1, 2]]
      pRcEx := ![![-8, -5, -2, -4], ![-2, -3, -1, -2]] }
  refine ⟨P, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isPhysicalCommunityParams_iff, P]
    refine ⟨by norm_num, by norm_num, fun u ↦ ?_, fun i ↦ ?_, by norm_num, by norm_num,
      fun t ↦ by fin_cases t <;> norm_num⟩
    · fin_cases u <;> norm_num
    · fin_cases i
      · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, fun t ↦ by fin_cases t <;> norm_num⟩
      · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, fun t ↦ by fin_cases t <;> norm_num⟩
  · simp only [isCommunityFeasible_iff, P, V]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u t hpark
      fin_cases u <;> fin_cases t <;>
        simp [isParked_iff, evSocPrev_apply] at hpark ⊢ <;> norm_num
    · intro u; fin_cases u <;> simp
    · intro u t; fin_cases u <;> fin_cases t <;> norm_num
    · intro u t; fin_cases u <;> fin_cases t <;> norm_num
    · intro u t; fin_cases u <;> fin_cases t <;> norm_num
    · intro u t; fin_cases u <;> fin_cases t <;> simp [Optimization.isBinary_iff]
    · intro u t hnp
      fin_cases u <;> fin_cases t <;> simp [isParked_iff] at hnp ⊢
    · intro i t
      fin_cases i <;> fin_cases t <;>
        simp [evSet_def, Finset.sum_filter, Fin.sum_univ_three]
      norm_num
    · intro i t
      fin_cases i <;> fin_cases t <;>
        simp [hvacRcStep_apply, Dynamics.rcStep_apply, tempPrev_apply] <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
  · exact ⟨0, 0, 2, by decide, by norm_num [V], by norm_num [V]⟩
  · exact ⟨0, 0, by norm_num [V]⟩
  · exact ⟨0, 0, by norm_num [V]⟩
  · exact ⟨0, 2, by norm_num [P]⟩

end Witnesses

end Papers.arxiv_2502_09290
