module

/- Source paper attribution (adapted work):
Title: Quantum-Assisted Space Logistics Mission Planning
Authors: Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen
Source: arXiv:2501.05046 (v1), https://arxiv.org/abs/2501.05046v1, DOI: 10.2514/6.2025-1107
Copyright: Copyright (c) 2025 Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert,
Wesley Dyk, Hao Chen
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_05046.HamiltonianEncoding

/-!
# Earth–Moon–Mars Network Topology, Parameters, and Experimental Data Tables

This module formalizes (under standard Lean axioms) the seven-depot, two-commodity, six-step
Earth–Moon–Mars orbital logistics network, parameter tables, supply/demand profiles, and
experimental schedule tables from Section IV of *Quantum-Assisted Space Logistics Mission Planning*
by Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, and Hao Chen
(`arXiv:2501.05046v1`).

## Main declarations

- `Papers.arxiv_2501_05046.SpaceDepot`, `Papers.arxiv_2501_05046.PayloadCommodity`,
  `Papers.arxiv_2501_05046.spaceArcs`, `Papers.arxiv_2501_05046.spaceLoadSize`,
  `Papers.arxiv_2501_05046.spaceVehicleCap`, `Papers.arxiv_2501_05046.spaceNetwork`:
  depots, payload commodities, eight directed orbital routes, and parameterized network.
- `Papers.arxiv_2501_05046.spaceDepotRole`, `Papers.arxiv_2501_05046.spaceTimeRole`,
  `Papers.arxiv_2501_05046.table1UnitMultiplicity`,
  `Papers.arxiv_2501_05046.table1SupplyDemand`,
  `Papers.arxiv_2501_05046.sum_table1SupplyDemand`: nodal roles and multi-unit nodal
  supply/demand table with balanced horizon sum.
- `Papers.arxiv_2501_05046.unitSupplyDemand_ne_table1SupplyDemand`,
  `Papers.arxiv_2501_05046.sum_space_unitSupplyDemand_neg`,
  `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_space_unitSupplyDemand`,
  `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_static_unitSupplyDemand`: global
  supply-deficit infeasibility of literal single-unit nodal supply/demand for every `deltaV`.
- `Papers.arxiv_2501_05046.table4Vehicles`, `Papers.arxiv_2501_05046.sum_table4Vehicles`,
  `Papers.arxiv_2501_05046.table5PrintedCargo`, `Papers.arxiv_2501_05046.table5RestoredCargo`,
  `Papers.arxiv_2501_05046.table6Inventory`, `Papers.arxiv_2501_05046.diracDepartureFlow`,
  `Papers.arxiv_2501_05046.diracDepartureVehicles`,
  `Papers.arxiv_2501_05046.sum_diracDepartureVehicles`,
  `Papers.arxiv_2501_05046.diracArrivalFlow`,
  `Papers.arxiv_2501_05046.shiftVehiclesRight_diracDepartureVehicles`: verbatim experimental
  tables and underlying departure/arrival schedules.

## Source correspondence

- **Problem settings and network parameters (`main.tex`,
  Section IV.A, lines 162–221, Equation (6))**: `SpaceDepot`, `PayloadCommodity`, `spaceArcs`,
  `spaceLoadSize`, `spaceVehicleCap`, `spaceNetwork`, `spaceDepotRole`, `spaceTimeRole`,
  `table1UnitMultiplicity`, and `table1SupplyDemand`.
- **Quantum tables (`quantumresults.tex`, Section IV.B,
  lines 87–161)**: `table4Vehicles`, `table5PrintedCargo`, `table5RestoredCargo`,
  `table6Inventory`, `diracDepartureFlow`, `diracDepartureVehicles`, and `diracArrivalFlow`.

## Formalization Notes

- **Single-unit role formula versus multi-unit Table 1 (`main.tex`, lines 133–140 vs.
  Table 1, lines 183–200)**: Evaluating the literal single-unit formula
  $d_{ki}^t \in \{+L_k, -L_k, 0\}$ on the active origin/destination slots of Table 1 yields total
  horizon sum $-2 L_k < 0$ (`sum_space_unitSupplyDemand_neg`), admitting no MCNF-feasible schedule
  for any route-cost assignment (`not_exists_isMCNFFeasible_space_unitSupplyDemand`). Table 1
  instead uses integer unit multiplicities `table1UnitMultiplicity` summing to zero
  (`sum_table1SupplyDemand`).
-/

public section

namespace Papers.arxiv_2501_05046

/-! ### 1. Earth–Moon–Mars Depots, Payload Commodities, Routes, and Network Parameters -/

/-- Orbital and planetary depots in the Earth–Moon–Mars space logistics network:
Earth (`earth`, $N_1$), Low Earth Orbit (`leo`, $N_2$), Lunar Transfer Orbit (`lto`, $N_3$),
Low Lunar Orbit (`llo`, $N_4$), Lunar Surface (`ls`, $N_5$), Low Mars Orbit (`lmo`, $N_6$),
and Mars (`mars`, $N_7$). -/
inductive SpaceDepot where
  /-- Earth surface launch depot ($N_1$). -/
  | earth
  /-- Low Earth Orbit staging depot ($N_2$). -/
  | leo
  /-- Lunar Transfer Orbit staging depot ($N_3$). -/
  | lto
  /-- Low Lunar Orbit staging depot ($N_4$). -/
  | llo
  /-- Lunar Surface destination depot ($N_5$). -/
  | ls
  /-- Low Mars Orbit staging depot ($N_6$). -/
  | lmo
  /-- Mars surface destination depot ($N_7$). -/
  | mars
  deriving DecidableEq, Repr

/-- Default `SpaceDepot` is `.earth`. -/
instance instInhabitedSpaceDepot : Inhabited SpaceDepot := ⟨.earth⟩

/-- Finite enumeration of the seven depots in `SpaceDepot`. -/
instance instFintypeSpaceDepot : Fintype SpaceDepot where
  elems := {.earth, .leo, .lto, .llo, .ls, .lmo, .mars}
  complete i := by cases i <;> simp

/-- `SpaceDepot` has exactly `7` depots. -/
@[simp] theorem card_spaceDepot : Fintype.card SpaceDepot = 7 := rfl

/-- Payload commodity classes transported across the Earth–Moon–Mars network ($L_1$ and $L_2$). -/
inductive PayloadCommodity where
  /-- First payload commodity class ($L_1$, load size `10` per unit). -/
  | c1
  /-- Second payload commodity class ($L_2$, load size `20` per unit). -/
  | c2
  deriving DecidableEq, Repr

/-- Default `PayloadCommodity` is `.c1`. -/
instance instInhabitedPayloadCommodity : Inhabited PayloadCommodity := ⟨.c1⟩

/-- Finite enumeration of the two payload commodities in `PayloadCommodity`. -/
instance instFintypePayloadCommodity : Fintype PayloadCommodity where
  elems := {.c1, .c2}
  complete k := by cases k <;> simp

/-- `PayloadCommodity` has exactly `2` commodity classes. -/
@[simp] theorem card_payloadCommodity : Fintype.card PayloadCommodity = 2 := rfl

/-- Explicit two-term expansion of a sum over `PayloadCommodity`. -/
theorem sum_payloadCommodity {M : Type*} [AddCommMonoid M] (f : PayloadCommodity → M) :
    ∑ k : PayloadCommodity, f k = f .c1 + f .c2 := by
  change ∑ k ∈ ({.c1, .c2} : Finset PayloadCommodity), f k = _; simp

/-- Eight directed orbital routes connecting `SpaceDepot` locations in the Earth–Moon–Mars
network. -/
@[expose] def spaceArcs : Finset (SpaceDepot × SpaceDepot) :=
  {(.earth, .leo), (.leo, .lto), (.leo, .llo), (.lto, .lmo),
   (.lto, .llo), (.llo, .ls), (.lmo, .mars), (.llo, .lto)}

theorem spaceArcs_def : spaceArcs =
    {(.earth, .leo), (.leo, .lto), (.leo, .llo), (.lto, .lmo),
     (.lto, .llo), (.llo, .ls), (.lmo, .mars), (.llo, .lto)} := rfl

/-- `spaceArcs` contains exactly `8` directed orbital routes. -/
@[simp] theorem card_spaceArcs : spaceArcs.card = 8 := rfl

/-- Explicit eight-term expansion of a sum over `spaceArcs`. -/
theorem sum_spaceArcs {M : Type*} [AddCommMonoid M] (f : SpaceDepot × SpaceDepot → M) :
    ∑ e ∈ spaceArcs, f e =
      f (.earth, .leo) + f (.leo, .lto) + f (.leo, .llo) + f (.lto, .lmo) +
        f (.lto, .llo) + f (.llo, .ls) + f (.lmo, .mars) + f (.llo, .lto) := by
  rw [spaceArcs_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, and_false,
    false_and, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  abel_nf

/-- Membership characterization for `spaceArcs`. -/
theorem mem_spaceArcs_iff (e : SpaceDepot × SpaceDepot) :
    e ∈ spaceArcs ↔
      e = (.earth, .leo) ∨ e = (.leo, .lto) ∨ e = (.leo, .llo) ∨ e = (.lto, .lmo) ∨
        e = (.lto, .llo) ∨ e = (.llo, .ls) ∨ e = (.lmo, .mars) ∨ e = (.llo, .lto) := by
  rw [spaceArcs_def]; simp

/-- Per-unit payload load size (`10` for `.c1` and `20` for `.c2`). -/
@[expose] def spaceLoadSize : PayloadCommodity → ℝ
  | .c1 => 10
  | .c2 => 20

theorem spaceLoadSize_def (k : PayloadCommodity) :
    spaceLoadSize k = match k with | .c1 => 10 | .c2 => 20 := rfl

@[simp, grind =] theorem spaceLoadSize_c1 : spaceLoadSize .c1 = 10 := rfl
@[simp, grind =] theorem spaceLoadSize_c2 : spaceLoadSize .c2 = 20 := rfl

/-- Both payload commodity classes have strictly positive unit load size. -/
theorem spaceLoadSize_pos (k : PayloadCommodity) : 0 < spaceLoadSize k := by
  cases k <;> norm_num

/-- Vehicle payload capacity (`100` units) in the Earth–Moon–Mars case study. -/
@[expose] def spaceVehicleCap : ℝ := 100

theorem spaceVehicleCap_def : spaceVehicleCap = 100 := rfl

/-- The case-study vehicle payload capacity `spaceVehicleCap` is strictly positive. -/
theorem spaceVehicleCap_pos : 0 < spaceVehicleCap := by rw [spaceVehicleCap_def]; norm_num

/-- Earth–Moon–Mars logistics network parameterized by per-arc velocity-change costs `deltaV`,
with directed routes `spaceArcs`, uniform unit transit time `1`, vehicle capacity `100`, and
commodity load sizes `spaceLoadSize`. -/
@[expose] def spaceNetwork (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    LogisticsNetwork SpaceDepot PayloadCommodity where
  arcs := spaceArcs
  arcCost := deltaV
  transitTime _ := 1
  vehicleCap := spaceVehicleCap
  loadSize := spaceLoadSize

theorem spaceNetwork_def (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    spaceNetwork deltaV = {
      arcs := spaceArcs, arcCost := deltaV, transitTime := fun _ ↦ 1,
      vehicleCap := spaceVehicleCap, loadSize := spaceLoadSize } := rfl

@[simp, grind =] theorem spaceNetwork_arcs (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    (spaceNetwork deltaV).arcs = spaceArcs := rfl

@[simp, grind =] theorem spaceNetwork_arcCost (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    (spaceNetwork deltaV).arcCost = deltaV := rfl

@[simp, grind =] theorem spaceNetwork_transitTime (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (e : SpaceDepot × SpaceDepot) : (spaceNetwork deltaV).transitTime e = 1 := rfl

@[simp, grind =] theorem spaceNetwork_vehicleCap (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    (spaceNetwork deltaV).vehicleCap = spaceVehicleCap := rfl

@[simp, grind =] theorem spaceNetwork_loadSize (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    (spaceNetwork deltaV).loadSize = spaceLoadSize := rfl

/-- Explicit two-commodity expansion of `arcCargoLoad` on `spaceNetwork deltaV`. -/
theorem arcCargoLoad_spaceNetwork {T : ℕ} (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin T → SpaceDepot × SpaceDepot → ℤ) (t : Fin T)
    (e : SpaceDepot × SpaceDepot) :
    arcCargoLoad (spaceNetwork deltaV) flow t e =
      (flow .c1 t e : ℝ) * 10 + (flow .c2 t e : ℝ) * 20 := by
  rw [arcCargoLoad_def, sum_payloadCommodity]; simp

/-- Explicit depot-wise outflow expansion on `spaceNetwork deltaV`. -/
theorem outflowLoad_spaceNetwork {T : ℕ} (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin T → SpaceDepot × SpaceDepot → ℤ) (k : PayloadCommodity)
    (t : Fin T) (i : SpaceDepot) :
    outflowLoad (spaceNetwork deltaV) flow k t i =
      (match i with
        | .earth => (flow k t (.earth, .leo) : ℝ)
        | .leo => (flow k t (.leo, .lto) : ℝ) + (flow k t (.leo, .llo) : ℝ)
        | .lto => (flow k t (.lto, .lmo) : ℝ) + (flow k t (.lto, .llo) : ℝ)
        | .llo => (flow k t (.llo, .ls) : ℝ) + (flow k t (.llo, .lto) : ℝ)
        | .ls => 0
        | .lmo => (flow k t (.lmo, .mars) : ℝ)
        | .mars => 0) * spaceLoadSize k := by
  rw [outflowLoad_def, spaceNetwork_arcs, spaceNetwork_loadSize]
  cases i
  · change ∑ e ∈ ({(.earth, .leo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]
  · change ∑ e ∈ ({(.leo, .lto), (.leo, .llo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_pair (by decide), add_mul]
  · change ∑ e ∈ ({(.lto, .lmo), (.lto, .llo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_pair (by decide), add_mul]
  · change ∑ e ∈ ({(.llo, .ls), (.llo, .lto)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_pair (by decide), add_mul]
  · change ∑ e ∈ (∅ : Finset (SpaceDepot × SpaceDepot)), _ = _; simp
  · change ∑ e ∈ ({(.lmo, .mars)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]
  · change ∑ e ∈ (∅ : Finset (SpaceDepot × SpaceDepot)), _ = _; simp

/-- Every incoming arc in `spaceNetwork deltaV` has unit transit time `1`. -/
theorem transitTime_spaceNetwork (deltaV : SpaceDepot × SpaceDepot → ℝ) (i : SpaceDepot) :
    ∀ e ∈ (spaceNetwork deltaV).arcs, e.2 = i → (spaceNetwork deltaV).transitTime e = 1 :=
  fun _ _ _ ↦ rfl

/-- Initial-step delayed inflow on `spaceNetwork deltaV` vanishes identically. -/
theorem delayedInflowLoad_spaceNetwork_zero {T : ℕ} (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin (T + 1) → SpaceDepot × SpaceDepot → ℤ) (k : PayloadCommodity)
    (i : SpaceDepot) : delayedInflowLoad (spaceNetwork deltaV) flow k 0 i = 0 :=
  delayedInflowLoad_eq_zero_of_lt (spaceNetwork deltaV) flow k 0 i (fun _ _ _ ↦ by simp)

/-- Explicit depot-wise delayed inflow expansion on `spaceNetwork deltaV` for `s + 1 = t`. -/
theorem delayedInflowLoad_spaceNetwork_step (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ) (k : PayloadCommodity)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) (i : SpaceDepot) :
    delayedInflowLoad (spaceNetwork deltaV) flow k t i =
      (match i with
        | .earth => 0
        | .leo => (flow k s (.earth, .leo) : ℝ)
        | .lto => (flow k s (.leo, .lto) : ℝ) + (flow k s (.llo, .lto) : ℝ)
        | .llo => (flow k s (.leo, .llo) : ℝ) + (flow k s (.lto, .llo) : ℝ)
        | .ls => (flow k s (.llo, .ls) : ℝ)
        | .lmo => (flow k s (.lto, .lmo) : ℝ)
        | .mars => (flow k s (.lmo, .mars) : ℝ)) * spaceLoadSize k := by
  rw [delayedInflowLoad_eq_of_transitTime_eq (spaceNetwork deltaV) flow k t i
    (transitTime_spaceNetwork deltaV i) (by omega), spaceNetwork_arcs, spaceNetwork_loadSize]
  have hs : (⟨t.1 - 1, by omega⟩ : Fin 6) = s := Fin.ext (by dsimp; omega)
  simp_rw [hs]
  cases i
  · change ∑ e ∈ (∅ : Finset (SpaceDepot × SpaceDepot)), _ = _; simp
  · change ∑ e ∈ ({(.earth, .leo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]
  · change ∑ e ∈ ({(.leo, .lto), (.llo, .lto)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_pair (by decide), add_mul]
  · change ∑ e ∈ ({(.leo, .llo), (.lto, .llo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_pair (by decide), add_mul]
  · change ∑ e ∈ ({(.llo, .ls)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]
  · change ∑ e ∈ ({(.lto, .lmo)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]
  · change ∑ e ∈ ({(.lmo, .mars)} : Finset (SpaceDepot × SpaceDepot)), _ = _
    rw [Finset.sum_singleton]

/-! ### 2. Nodal Roles, Table 1 Supply/Demand, and the Single-Unit Infeasibility Theorem -/

/-- Static depot classification from Table 1: `.earth` is `.origin`, `.ls` and `.mars` are
`.destination`, and `.leo`, `.lto`, `.llo`, `.lmo` are `.intermediate`. -/
@[expose] def spaceDepotRole : SpaceDepot → DepotRole
  | .earth => .origin
  | .ls | .mars => .destination
  | .leo | .lto | .llo | .lmo => .intermediate

theorem spaceDepotRole_def (i : SpaceDepot) :
    spaceDepotRole i = match i with
      | .earth => .origin | .ls | .mars => .destination
      | .leo | .lto | .llo | .lmo => .intermediate := rfl

@[simp, grind =] theorem spaceDepotRole_earth : spaceDepotRole .earth = .origin := rfl
@[simp, grind =] theorem spaceDepotRole_leo : spaceDepotRole .leo = .intermediate := rfl
@[simp, grind =] theorem spaceDepotRole_lto : spaceDepotRole .lto = .intermediate := rfl
@[simp, grind =] theorem spaceDepotRole_llo : spaceDepotRole .llo = .intermediate := rfl
@[simp, grind =] theorem spaceDepotRole_ls : spaceDepotRole .ls = .destination := rfl
@[simp, grind =] theorem spaceDepotRole_lmo : spaceDepotRole .lmo = .intermediate := rfl
@[simp, grind =] theorem spaceDepotRole_mars : spaceDepotRole .mars = .destination := rfl

/-- Time-indexed active depot roles over `Fin 6` corresponding to the nonzero supply/demand slots
of Table 1: `.origin` at `.earth` for `t = 0, 1`, `.destination` at `.ls` and `.mars` for
`t = 4, 5`, and `.intermediate` otherwise. -/
@[expose] def spaceTimeRole (_ : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) : DepotRole :=
  match i, t.1 with
  | .earth, 0 | .earth, 1 => .origin
  | .ls, 4 | .ls, 5 | .mars, 4 | .mars, 5 => .destination
  | _, _ => .intermediate

theorem spaceTimeRole_def (k : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) :
    spaceTimeRole k t i = match i, t.1 with
      | .earth, 0 | .earth, 1 => .origin
      | .ls, 4 | .ls, 5 | .mars, 4 | .mars, 5 => .destination
      | _, _ => .intermediate := rfl

/-- Every active slot of `spaceTimeRole` agrees with the depot's static `spaceDepotRole`. -/
theorem spaceTimeRole_eq_spaceDepotRole_or_intermediate (k : PayloadCommodity) (t : Fin 6)
    (i : SpaceDepot) :
    spaceTimeRole k t i = spaceDepotRole i ∨ spaceTimeRole k t i = .intermediate := by
  fin_cases t <;> cases i <;> simp [spaceTimeRole_def]

/-- Signed integer unit multiplicities underlying Table 1: `+4` and `+6` at `.earth` (`t = 0, 1`),
`-2` and `-3` at `.ls` and `.mars` (`t = 4, 5`), and `0` elsewhere. -/
@[expose] def table1UnitMultiplicity (_ : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) : ℤ :=
  match i, t.1 with
  | .earth, 0 => 4 | .earth, 1 => 6
  | .ls, 4 | .mars, 4 => -2 | .ls, 5 | .mars, 5 => -3
  | _, _ => 0

theorem table1UnitMultiplicity_def (k : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) :
    table1UnitMultiplicity k t i = match i, t.1 with
      | .earth, 0 => 4 | .earth, 1 => 6
      | .ls, 4 | .mars, 4 => -2 | .ls, 5 | .mars, 5 => -3
      | _, _ => 0 := rfl

/-- Nodal supply/demand schedule from Table 1, defined as
`multiUnitSupplyDemand table1UnitMultiplicity spaceLoadSize`. -/
@[expose] def table1SupplyDemand : PayloadCommodity → Fin 6 → SpaceDepot → ℝ :=
  multiUnitSupplyDemand table1UnitMultiplicity spaceLoadSize

theorem table1SupplyDemand_def :
    table1SupplyDemand = multiUnitSupplyDemand table1UnitMultiplicity spaceLoadSize := rfl

@[simp, grind =] theorem table1SupplyDemand_apply (k : PayloadCommodity) (t : Fin 6)
    (i : SpaceDepot) :
    table1SupplyDemand k t i = (table1UnitMultiplicity k t i : ℝ) * spaceLoadSize k := rfl

/-- Exact Table 1 supply values `(+40, +80)` and `(+60, +120)` at Earth (`t = 0, 1`) and demand
values `(-20, -40)` and `(-30, -60)` at Lunar Surface and Mars (`t = 4, 5`). -/
theorem table1SupplyDemand_values :
    (table1SupplyDemand .c1 0 .earth = 40 ∧ table1SupplyDemand .c2 0 .earth = 80) ∧
    (table1SupplyDemand .c1 1 .earth = 60 ∧ table1SupplyDemand .c2 1 .earth = 120) ∧
    (table1SupplyDemand .c1 4 .ls = -20 ∧ table1SupplyDemand .c2 4 .ls = -40) ∧
    (table1SupplyDemand .c1 5 .ls = -30 ∧ table1SupplyDemand .c2 5 .ls = -60) ∧
    (table1SupplyDemand .c1 4 .mars = -20 ∧ table1SupplyDemand .c2 4 .mars = -40) ∧
    (table1SupplyDemand .c1 5 .mars = -30 ∧ table1SupplyDemand .c2 5 .mars = -60) := by
  norm_num [table1UnitMultiplicity_def]

/-- Total supply and demand in Table 1 balance to `0` across `Fin 6 × SpaceDepot` for each payload
commodity. -/
theorem sum_table1SupplyDemand (k : PayloadCommodity) :
    ∑ t : Fin 6, ∑ i : SpaceDepot, table1SupplyDemand k t i = 0 := by
  rw [table1SupplyDemand_def, sum_multiUnitSupplyDemand]
  have hsum : (∑ t : Fin 6, ∑ i : SpaceDepot, table1UnitMultiplicity k t i) = 0 := by
    cases k <;> decide
  rw [hsum, Int.cast_zero, zero_mul]

/-- The single-unit nodal formula `unitSupplyDemand spaceTimeRole spaceLoadSize` does not equal
`table1SupplyDemand` (evaluating to `10` rather than `40` for `.c1` at Earth at `t = 0`). -/
theorem unitSupplyDemand_ne_table1SupplyDemand :
    unitSupplyDemand spaceTimeRole spaceLoadSize ≠ table1SupplyDemand := by
  intro h
  have h0 := congrFun (congrFun (congrFun h .c1) 0) .earth
  norm_num [spaceTimeRole_def, table1UnitMultiplicity_def] at h0

/-- Across `Fin 6 × SpaceDepot`, the literal single-unit supply/demand formula on `spaceTimeRole`
has net deficit `-2 * spaceLoadSize k` (two active origin slots versus four active destination
slots). -/
theorem sum_space_unitSupplyDemand (k : PayloadCommodity) :
    ∑ t : Fin 6, ∑ i : SpaceDepot, unitSupplyDemand spaceTimeRole spaceLoadSize k t i =
      -2 * spaceLoadSize k := by
  rw [unitSupplyDemand_eq_multiUnitSupplyDemand, sum_multiUnitSupplyDemand]
  have hsum : (∑ t : Fin 6, ∑ i : SpaceDepot, roleSign (spaceTimeRole k t i)) = -2 := by
    cases k <;> decide
  rw [hsum]; norm_num

/-- Total horizon supply plus demand under `unitSupplyDemand spaceTimeRole spaceLoadSize` is
strictly negative for every commodity `k`. -/
theorem sum_space_unitSupplyDemand_neg (k : PayloadCommodity) :
    ∑ t : Fin 6, ∑ i : SpaceDepot, unitSupplyDemand spaceTimeRole spaceLoadSize k t i < 0 := by
  rw [sum_space_unitSupplyDemand]; linarith [spaceLoadSize_pos k]

/-- Global supply-deficit infeasibility of the literal single-unit nodal formula: for every route
cost assignment `deltaV`, no MCNF-feasible schedule exists on `spaceNetwork deltaV` for
`unitSupplyDemand spaceTimeRole spaceLoadSize`. -/
theorem not_exists_isMCNFFeasible_space_unitSupplyDemand (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    ¬ ∃ flow vehicles, IsMCNFFeasible (spaceNetwork deltaV)
      (unitSupplyDemand spaceTimeRole spaceLoadSize) flow vehicles :=
  not_exists_isMCNFFeasible_of_sum_supplyDemand_neg (spaceNetwork deltaV)
    (unitSupplyDemand spaceTimeRole spaceLoadSize) (k := .c1) (spaceLoadSize_pos .c1).le
    (sum_space_unitSupplyDemand_neg .c1)

/-- Applying the static depot roles `spaceDepotRole` at every step of `Fin 6` likewise yields a
strictly negative horizon sum (`-6 * spaceLoadSize k < 0`) and admits no MCNF-feasible schedule for
any `deltaV`. -/
theorem not_exists_isMCNFFeasible_static_unitSupplyDemand (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    ¬ ∃ flow vehicles, IsMCNFFeasible (spaceNetwork deltaV)
      (unitSupplyDemand (fun _ (_ : Fin 6) i ↦ spaceDepotRole i) spaceLoadSize) flow vehicles := by
  refine not_exists_isMCNFFeasible_of_sum_supplyDemand_neg (spaceNetwork deltaV)
    (unitSupplyDemand (fun _ (_ : Fin 6) i ↦ spaceDepotRole i) spaceLoadSize) (k := .c1)
    (spaceLoadSize_pos .c1).le ?_
  rw [unitSupplyDemand_eq_multiUnitSupplyDemand, sum_multiUnitSupplyDemand]
  have hsum : (∑ _t : Fin 6, ∑ i : SpaceDepot, roleSign (spaceDepotRole i)) = -6 := by decide
  rw [hsum]; norm_num

/-! ### 3. Tables 4–6, Departure–Arrival Shift, Post-Processing, and Table 5 Column Shift -/

/-- Vehicle-arc traversal counts verbatim from printed Table 4 (`Fin 6` indexing printed Time
`1..6`). -/
@[expose] def table4Vehicles (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℤ :=
  match e, t.1 with
  | (.earth, .leo), 1 | (.earth, .leo), 2 => 2
  | (.leo, .lto), 2 | (.leo, .lto), 3 => 2
  | (.lto, .lmo), 3 | (.lto, .lmo), 4 => 1
  | (.lto, .llo), 3 => 2 | (.lto, .llo), 4 => 1
  | (.llo, .ls), 4 | (.llo, .ls), 5 => 1
  | (.lmo, .mars), 4 | (.lmo, .mars), 5 => 1
  | _, _ => 0

theorem table4Vehicles_def (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    table4Vehicles t e = match e, t.1 with
      | (.earth, .leo), 1 | (.earth, .leo), 2 => 2
      | (.leo, .lto), 2 | (.leo, .lto), 3 => 2
      | (.lto, .lmo), 3 | (.lto, .lmo), 4 => 1
      | (.lto, .llo), 3 => 2 | (.lto, .llo), 4 => 1
      | (.llo, .ls), 4 | (.llo, .ls), 5 => 1
      | (.lmo, .mars), 4 | (.lmo, .mars), 5 => 1
      | _, _ => 0 := rfl

/-- Printed Table 4 schedules a total of `17` vehicle-arc traversals across `Fin 6 × spaceArcs`. -/
theorem sum_table4Vehicles : (∑ t : Fin 6, ∑ e ∈ spaceArcs, table4Vehicles t e) = 17 := by decide

/-- Total cargo movement entries verbatim from printed Table 5 (`Fin 6` indexing printed Time
`1..6`), in which rows `(.lto, .lmo)` and `(.lto, .llo)` appear shifted right to steps `4, 5`
(printed Times `5, 6`). -/
@[expose] def table5PrintedCargo (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℝ :=
  match e, t.1 with
  | (.earth, .leo), 1 => 120 | (.earth, .leo), 2 => 180
  | (.leo, .lto), 2 => 120   | (.leo, .lto), 3 => 180
  | (.lto, .lmo), 4 | (.lto, .llo), 4 | (.llo, .ls), 4 | (.lmo, .mars), 4 => 60
  | (.lto, .lmo), 5 | (.lto, .llo), 5 | (.llo, .ls), 5 | (.lmo, .mars), 5 => 90
  | _, _ => 0

theorem table5PrintedCargo_def (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    table5PrintedCargo t e = match e, t.1 with
      | (.earth, .leo), 1 => 120 | (.earth, .leo), 2 => 180
      | (.leo, .lto), 2 => 120   | (.leo, .lto), 3 => 180
      | (.lto, .lmo), 4 | (.lto, .llo), 4 | (.llo, .ls), 4 | (.lmo, .mars), 4 => 60
      | (.lto, .lmo), 5 | (.lto, .llo), 5 | (.llo, .ls), 5 | (.lmo, .mars), 5 => 90
      | _, _ => 0 := rfl

/-- Restored cargo movement table with rows `(.lto, .lmo)` and `(.lto, .llo)` unshifted to steps
`3, 4` (printed Times `4, 5`), aligning with `table4Vehicles` and Table 6. -/
@[expose] def table5RestoredCargo (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℝ :=
  match e, t.1 with
  | (.earth, .leo), 1 => 120 | (.earth, .leo), 2 => 180
  | (.leo, .lto), 2 => 120   | (.leo, .lto), 3 => 180
  | (.lto, .lmo), 3 | (.lto, .llo), 3 => 60
  | (.lto, .lmo), 4 | (.lto, .llo), 4 => 90
  | (.llo, .ls), 4 | (.lmo, .mars), 4 => 60
  | (.llo, .ls), 5 | (.lmo, .mars), 5 => 90
  | _, _ => 0

theorem table5RestoredCargo_def (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    table5RestoredCargo t e = match e, t.1 with
      | (.earth, .leo), 1 => 120 | (.earth, .leo), 2 => 180
      | (.leo, .lto), 2 => 120   | (.leo, .lto), 3 => 180
      | (.lto, .lmo), 3 | (.lto, .llo), 3 => 60
      | (.lto, .lmo), 4 | (.lto, .llo), 4 => 90
      | (.llo, .ls), 4 | (.lmo, .mars), 4 => 60
      | (.llo, .ls), 5 | (.lmo, .mars), 5 => 90
      | _, _ => 0 := rfl

/-- End-of-step depot commodity inventory verbatim across all 84 entries (`14` rows × `6` time
steps) of printed Table 6, with destination demands retained in inventory at `.ls` and `.mars`. -/
@[expose] def table6Inventory (k : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) : ℝ :=
  match k, i, t.1 with
  | .c1, .earth, 0 => 40 | .c1, .earth, 1 => 60 | .c1, .leo, 1 => 40  | .c1, .leo, 2 => 60
  | .c1, .lto, 2 => 40   | .c1, .lto, 3 => 60   | .c1, .llo, 3 => 20  | .c1, .llo, 4 => 30
  | .c1, .ls, 4 => 20    | .c1, .ls, 5 => 50    | .c1, .lmo, 3 => 20  | .c1, .lmo, 4 => 30
  | .c1, .mars, 4 => 20  | .c1, .mars, 5 => 50
  | .c2, .earth, 0 => 80 | .c2, .earth, 1 => 120 | .c2, .leo, 1 => 80 | .c2, .leo, 2 => 120
  | .c2, .lto, 2 => 80   | .c2, .lto, 3 => 120  | .c2, .llo, 3 => 40  | .c2, .llo, 4 => 60
  | .c2, .ls, 4 => 40    | .c2, .ls, 5 => 100   | .c2, .lmo, 3 => 40  | .c2, .lmo, 4 => 60
  | .c2, .mars, 4 => 40  | .c2, .mars, 5 => 100
  | _, _, _ => 0

theorem table6Inventory_def (k : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) :
    table6Inventory k t i = match k, i, t.1 with
      | .c1, .earth, 0 => 40 | .c1, .earth, 1 => 60 | .c1, .leo, 1 => 40  | .c1, .leo, 2 => 60
      | .c1, .lto, 2 => 40   | .c1, .lto, 3 => 60   | .c1, .llo, 3 => 20  | .c1, .llo, 4 => 30
      | .c1, .ls, 4 => 20    | .c1, .ls, 5 => 50    | .c1, .lmo, 3 => 20  | .c1, .lmo, 4 => 30
      | .c1, .mars, 4 => 20  | .c1, .mars, 5 => 50
      | .c2, .earth, 0 => 80 | .c2, .earth, 1 => 120 | .c2, .leo, 1 => 80 | .c2, .leo, 2 => 120
      | .c2, .lto, 2 => 80   | .c2, .lto, 3 => 120  | .c2, .llo, 3 => 40  | .c2, .llo, 4 => 60
      | .c2, .ls, 4 => 40    | .c2, .ls, 5 => 100   | .c2, .lmo, 3 => 40  | .c2, .lmo, 4 => 60
      | .c2, .mars, 4 => 40  | .c2, .mars, 5 => 100
      | _, _, _ => 0 := rfl

/-- Departure-indexed unit commodity flow schedule underlying the post-processed Dirac-3 solution:
for both commodities, `4` and `6` units depart on `(.earth, .leo)` at `t = 0, 1` and on
`(.leo, .lto)` at `t = 1, 2`, splitting into `2` and `3` units on `(.lto, .lmo)` and
`(.lto, .llo)` at `t = 2, 3`, and `2` and `3` units on `(.llo, .ls)` and `(.lmo, .mars)` at
`t = 3, 4`. -/
@[expose] def diracDepartureFlow (_ : PayloadCommodity) (t : Fin 6)
    (e : SpaceDepot × SpaceDepot) : ℤ :=
  match e, t.1 with
  | (.earth, .leo), 0 => 4 | (.earth, .leo), 1 => 6
  | (.leo, .lto), 1 => 4   | (.leo, .lto), 2 => 6
  | (.lto, .lmo), 2 | (.lto, .llo), 2 => 2
  | (.lto, .lmo), 3 | (.lto, .llo), 3 => 3
  | (.llo, .ls), 3 | (.lmo, .mars), 3 => 2
  | (.llo, .ls), 4 | (.lmo, .mars), 4 => 3
  | _, _ => 0

theorem diracDepartureFlow_def (k : PayloadCommodity) (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    diracDepartureFlow k t e = match e, t.1 with
      | (.earth, .leo), 0 => 4 | (.earth, .leo), 1 => 6
      | (.leo, .lto), 1 => 4   | (.leo, .lto), 2 => 6
      | (.lto, .lmo), 2 | (.lto, .llo), 2 => 2
      | (.lto, .lmo), 3 | (.lto, .llo), 3 => 3
      | (.llo, .ls), 3 | (.lmo, .mars), 3 => 2
      | (.llo, .ls), 4 | (.lmo, .mars), 4 => 3
      | _, _ => 0 := rfl

/-- Departure-indexed 17-vehicle schedule obtained from `table4Vehicles` via `shiftVehiclesLeft`. -/
@[expose] def diracDepartureVehicles : Fin 6 → SpaceDepot × SpaceDepot → ℤ :=
  shiftVehiclesLeft table4Vehicles

theorem diracDepartureVehicles_def : diracDepartureVehicles = shiftVehiclesLeft table4Vehicles :=
  rfl

@[simp, grind =] theorem diracDepartureVehicles_apply (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    diracDepartureVehicles t e = shiftVehiclesLeft table4Vehicles t e := rfl

/-- `diracDepartureVehicles` deploys `17` vehicle-arc traversals across `Fin 6 × spaceArcs`. -/
theorem sum_diracDepartureVehicles :
    (∑ t : Fin 6, ∑ e ∈ spaceArcs, diracDepartureVehicles t e) = 17 := by decide

/-- Arrival-indexed commodity flow `shiftVehiclesRight (diracDepartureFlow k)`. -/
@[expose] def diracArrivalFlow (k : PayloadCommodity) : Fin 6 → SpaceDepot × SpaceDepot → ℤ :=
  shiftVehiclesRight (diracDepartureFlow k)

theorem diracArrivalFlow_def (k : PayloadCommodity) :
    diracArrivalFlow k = shiftVehiclesRight (diracDepartureFlow k) := rfl

@[simp, grind =] theorem diracArrivalFlow_apply (k : PayloadCommodity) (t : Fin 6)
    (e : SpaceDepot × SpaceDepot) :
    diracArrivalFlow k t e = shiftVehiclesRight (diracDepartureFlow k) t e := rfl

/-- Printed Table 4 schedules zero vehicle-arc traversals at initial time step `0`. -/
@[simp] theorem table4Vehicles_zero (e : SpaceDepot × SpaceDepot) : table4Vehicles 0 e = 0 := by
  rcases e with ⟨i, j⟩; cases i <;> cases j <;> rfl

/-- Shifting `diracDepartureVehicles` forward by one step recovers `table4Vehicles` identically. -/
theorem shiftVehiclesRight_diracDepartureVehicles :
    shiftVehiclesRight diracDepartureVehicles = table4Vehicles := by
  ext t e; rw [diracDepartureVehicles_def]
  exact shiftVehiclesRight_shiftVehiclesLeft_of_zero_eq_zero table4Vehicles
    (table4Vehicles_zero e) t


end Papers.arxiv_2501_05046
