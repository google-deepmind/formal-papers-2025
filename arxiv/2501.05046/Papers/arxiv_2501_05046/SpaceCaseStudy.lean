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

public import Papers.arxiv_2501_05046.SimplexEncoding
public import Papers.arxiv_2501_05046.SpaceNetworkData

/-!
# Earth–Moon–Mars Space Logistics Optimality, Post-Processing, and Ground-State Synthesis

This module formalizes (under standard Lean axioms) the feasibility, post-processing, table
consistency, schedule optimality, full-Hamiltonian dynamic-range comparison, and
continuous-simplex Dirac-3 ground-state theorems on the seven-depot, two-commodity, six-step
Earth–Moon–Mars logistics network from Section IV of *Quantum-Assisted Space Logistics Mission
Planning* by Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, and Hao Chen
(`arXiv:2501.05046v1`).

## Main declarations

- `Papers.arxiv_2501_05046.two_le_vehicles_zero_earth_leo`,
  `Papers.arxiv_2501_05046.not_isMCNFFeasible_unshifted_table4Vehicles`,
  `Papers.arxiv_2501_05046.isMCNFFeasible_diracDeparture`,
  `Papers.arxiv_2501_05046.objectiveCost_diracDeparture_eq_table4`,
  `Papers.arxiv_2501_05046.diracRawArrivalFlow`,
  `Papers.arxiv_2501_05046.not_isCapacityFeasible_diracRawArrivalFlow`,
  `Papers.arxiv_2501_05046.zeroUnscheduledFlow_diracRawArrivalFlow`: departure-versus-arrival
  time indexing and unscheduled-flow post-processing.
- `Papers.arxiv_2501_05046.table5PrintedCargo_violates_table4_capacity`,
  `Papers.arxiv_2501_05046.not_exists_flow_table5PrintedCargo_capacityFeasible`,
  `Papers.arxiv_2501_05046.arcCargoLoad_diracArrivalFlow_eq_table5Restored`,
  `Papers.arxiv_2501_05046.isCapacityFeasible_diracArrivalFlow_table4`,
  `Papers.arxiv_2501_05046.spaceRetainDemand`,
  `Papers.arxiv_2501_05046.cumulativeArrivalInventory_diracArrival_eq_table6`: column-shift
  analysis for printed cargo movements and exact 84-entry reproduction of depot inventory.
- `Papers.arxiv_2501_05046.improvedDepartureVehicles`,
  `Papers.arxiv_2501_05046.isMCNFFeasible_improvedDeparture`,
  `Papers.arxiv_2501_05046.objectiveCost_improvedDeparture`,
  `Papers.arxiv_2501_05046.not_isMCNFOptimal_diracDeparture`,
  `Papers.arxiv_2501_05046.isMCNFOptimal_improvedDeparture`,
  `Papers.arxiv_2501_05046.exists_deltaV_not_isMCNFOptimal_improvedDeparture`,
  `Papers.arxiv_2501_05046.improvedDeparture_objectiveCost_bounds_of_table4_eq`: 16-vehicle
  schedule, strict suboptimality of the 17-vehicle schedule, global optimality under nonnegative
  costs satisfying `deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)`, sharpness of
  the transfer-shortcut triangle inequality, and source-constrained cost bounds independent of
  `space.drawio.png`.
- `Papers.arxiv_2501_05046.benchmarkDeltaV`,
  `Papers.arxiv_2501_05046.smallCostArcs_benchmarkDeltaV`,
  `Papers.arxiv_2501_05046.objectiveCost_benchmark_table4`,
  `Papers.arxiv_2501_05046.objectiveCost_benchmark_improved`,
  `Papers.arxiv_2501_05046.isMCNFOptimal_benchmark_improved`,
  `Papers.arxiv_2501_05046.dynamicRangeDb_benchmark_strict_increase`,
  `Papers.arxiv_2501_05046.withoutSmallSpaceCosts`,
  `Papers.arxiv_2501_05046.dynamicRangeDb_mcnfHamiltonian_strict_increase`,
  `Papers.arxiv_2501_05046.dynamicRangeDb_mcnfHamiltonian_benchmark_strict_increase`: rational `ΔV`
  realizability witness, `62.08` vs. `61.22` Km/s costs, and strict decibel dynamic-range
  inflation on both route costs and the full penalty Hamiltonian `P_1 + α P_2`.
- `Papers.arxiv_2501_05046.isIntegrallyScaled_spaceNetwork`,
  `Papers.arxiv_2501_05046.improvedCapacitySlack`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_space_improved`,
  `Papers.arxiv_2501_05046.not_isMCNFGroundState_space_diracDeparture`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_benchmark_improved`,
  `Papers.arxiv_2501_05046.exists_scaledSimplex_space_improved_diracQuintic`: end-to-end
  penalty-Hamiltonian and continuous-simplex Dirac-3 ground-state optimality on the
  Earth–Moon–Mars network.

## Source correspondence

- **Quantum results, post-processing, and tables
  (`quantumresults.tex`, Section IV.B, lines 24–161)**:
  `diracRawArrivalFlow`, `zeroUnscheduledFlow_diracRawArrivalFlow`,
  `table5PrintedCargo_violates_table4_capacity`, `arcCargoLoad_diracArrivalFlow_eq_table5Restored`,
  `spaceRetainDemand`, and `cumulativeArrivalInventory_diracArrival_eq_table6`.
- **Excess-vehicle suboptimality, global optimality, and dynamic range (`quantumresults.tex`,
  line 24)**: `improvedDepartureVehicles`, `not_isMCNFOptimal_diracDeparture`,
  `isMCNFOptimal_improvedDeparture`, `improvedDeparture_objectiveCost_bounds_of_table4_eq`,
  `benchmarkDeltaV`, `smallCostArcs_benchmarkDeltaV`, `objectiveCost_benchmark_table4`,
  `objectiveCost_benchmark_improved`, `dynamicRangeDb_benchmark_strict_increase`,
  `dynamicRangeDb_mcnfHamiltonian_strict_increase`, and
  `exists_scaledSimplex_space_improved_diracQuintic`.

## Formalization Notes

- **Table 5 column shift on `(N_3, N_6)` and `(N_3, N_4)` and
  arrival-versus-departure indexing (`quantumresults.tex`, lines 93–160 vs. `main.tex`,
  Equations (2)–(3))**: Rows `(.lto, .lmo)` and `(.lto, .llo)` in `table5PrintedCargo` appear
  shifted right by one column to printed Times `5, 6`, placing `90` cargo units on zero-vehicle
  slots at Time `6` (`table5PrintedCargo_violates_table4_capacity`,
  `not_exists_flow_table5PrintedCargo_capacityFeasible`). Unshifting to `table5RestoredCargo`
  aligns with `diracArrivalFlow` (`arcCargoLoad_diracArrivalFlow_eq_table5Restored`) and reproduces
  all 84 entries of Table 6 (`cumulativeArrivalInventory_diracArrival_eq_table6`).
- **Graphical velocity-change parameters (`main.tex`, Section IV.A, Equation (6) and Figure 1)**:
  Because `space.drawio.png` is not bundled in `arXiv:2501.05046`, optimality, cost-bound,
  full-Hamiltonian dynamic-range, and continuous-simplex ground-state theorems are proved
  universally over `deltaV : SpaceDepot × SpaceDepot → ℝ` (with
  `improvedDeparture_objectiveCost_bounds_of_table4_eq` and
  `dynamicRangeDb_mcnfHamiltonian_strict_increase` depending only on printed `quantumresults.tex`
  data) and instantiated at the explicit rational realizability witness `benchmarkDeltaV`.
-/

public section

open Optimization.SimplexPolynomial

namespace Papers.arxiv_2501_05046

private lemma le_vehicles_of_cargo_le {T : ℕ} {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin T → SpaceDepot × SpaceDepot → ℤ}
    {vehicles : Fin T → SpaceDepot × SpaceDepot → ℤ}
    (hCap : IsCapacityFeasible (spaceNetwork deltaV) flow vehicles)
    {t : Fin T} {e : SpaceDepot × SpaceDepot} (he : e ∈ spaceArcs) {c : ℝ} {m : ℤ}
    (hc : c ≤ arcCargoLoad (spaceNetwork deltaV) flow t e)
    (hm : ((m - 1 : ℤ) : ℝ) * 100 < c) : m ≤ vehicles t e := by
  have hle := (isCapacityFeasible_iff _ _ _).mp hCap t e (by simpa using he)
  rw [spaceNetwork_vehicleCap, spaceVehicleCap_def] at hle
  have hlt : ((m - 1 : ℤ) : ℝ) < (vehicles t e : ℝ) := by linarith
  have hltℤ : m - 1 < vehicles t e := Int.cast_lt.mp hlt
  omega

private lemma le_add_vehicles_of_cargo_le {T : ℕ} {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin T → SpaceDepot × SpaceDepot → ℤ}
    {vehicles : Fin T → SpaceDepot × SpaceDepot → ℤ}
    (hCap : IsCapacityFeasible (spaceNetwork deltaV) flow vehicles)
    {t : Fin T} {e₁ e₂ : SpaceDepot × SpaceDepot} (he₁ : e₁ ∈ spaceArcs) (he₂ : e₂ ∈ spaceArcs)
    {c : ℝ} {m : ℤ}
    (hc : c ≤ arcCargoLoad (spaceNetwork deltaV) flow t e₁ +
      arcCargoLoad (spaceNetwork deltaV) flow t e₂)
    (hm : ((m - 1 : ℤ) : ℝ) * 100 < c) : m ≤ vehicles t e₁ + vehicles t e₂ := by
  have hle₁ := (isCapacityFeasible_iff _ _ _).mp hCap t e₁ (by simpa using he₁)
  have hle₂ := (isCapacityFeasible_iff _ _ _).mp hCap t e₂ (by simpa using he₂)
  rw [spaceNetwork_vehicleCap, spaceVehicleCap_def] at hle₁ hle₂
  have hlt : ((m - 1 : ℤ) : ℝ) < ((vehicles t e₁ + vehicles t e₂ : ℤ) : ℝ) := by
    push_cast at hm ⊢; linarith
  have hltℤ : m - 1 < vehicles t e₁ + vehicles t e₂ := Int.cast_lt.mp hlt
  omega

private lemma earth_cargo_eq {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow) (t : Fin 6) :
    arcCargoLoad (spaceNetwork deltaV) flow t (.earth, .leo) =
      table1SupplyDemand .c1 t .earth + table1SupplyDemand .c2 t .earth := by
  have hk : ∀ k, (flow k t (.earth, .leo) : ℝ) * spaceLoadSize k = table1SupplyDemand k t .earth :=
    fun k ↦ by
      have h := (isFlowConserved_iff _ _ _).mp hCons k t .earth
      rw [outflowLoad_spaceNetwork, delayedInflowLoad_def, spaceNetwork_arcs] at h
      have hemp : spaceArcs.filter (fun e ↦ e.2 = .earth) = ∅ := rfl
      rw [hemp, Finset.sum_empty, sub_zero] at h; exact h
  have h1 := hk .c1; have h2 := hk .c2
  simp only [spaceLoadSize_c1, spaceLoadSize_c2] at h1 h2
  rw [arcCargoLoad_spaceNetwork]; linarith

/-- Every MCNF-feasible departure schedule for `table1SupplyDemand` on `spaceNetwork deltaV` must
deploy at least `2` vehicles on `(.earth, .leo)` at initial time step `0` (carrying cargo load
`40 + 80 = 120` under capacity `100`). -/
theorem two_le_vehicles_zero_earth_leo {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    {vehicles : Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hFeas : IsMCNFFeasible (spaceNetwork deltaV) table1SupplyDemand flow vehicles) :
    2 ≤ vehicles 0 (.earth, .leo) := by
  rcases (isMCNFFeasible_iff _ _ _ _).mp hFeas with ⟨hCons, hCap, _⟩
  refine le_vehicles_of_cargo_le hCap (by decide) (c := 120) ?_ (by norm_num)
  rw [earth_cargo_eq hCons 0]; norm_num [table1UnitMultiplicity_def]

/-- Because `table4Vehicles 0 (.earth, .leo) = 0`, `table4Vehicles` cannot be MCNF-feasible directly
as an unshifted departure schedule for any `deltaV` and `flow`. -/
theorem not_isMCNFFeasible_unshifted_table4Vehicles (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ) :
    ¬ IsMCNFFeasible (spaceNetwork deltaV) table1SupplyDemand flow table4Vehicles := by
  intro hFeas
  have h2 := two_le_vehicles_zero_earth_leo hFeas
  norm_num [table4Vehicles_def] at h2

private lemma check_flow_conserved_six (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ)
    (h0 : ∀ k i, outflowLoad (spaceNetwork deltaV) flow k 0 i = table1SupplyDemand k 0 i)
    (hStep : ∀ k (s : Fin 5) i,
      outflowLoad (spaceNetwork deltaV) flow k s.succ i -
        delayedInflowLoad (spaceNetwork deltaV) flow k s.succ i =
        table1SupplyDemand k s.succ i) :
    IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow := by
  rw [isFlowConserved_iff]
  intro k t i
  refine Fin.cases ?_ (fun s ↦ hStep k s i) t
  rw [delayedInflowLoad_spaceNetwork_zero, sub_zero]; exact h0 k i

/-- `diracDepartureFlow` satisfies nodal flow conservation for `table1SupplyDemand` on
`spaceNetwork deltaV` for every `deltaV`. -/
theorem isFlowConserved_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow := by
  refine check_flow_conserved_six deltaV diracDepartureFlow (fun k i ↦ ?_) (fun k s i ↦ ?_)
  · rw [outflowLoad_spaceNetwork]
    cases i <;> cases k <;> norm_num [diracDepartureFlow_def, table1UnitMultiplicity_def]
  · rw [outflowLoad_spaceNetwork, delayedInflowLoad_spaceNetwork_step deltaV _ k
      (s := s.castSucc) (t := s.succ) (by simp)]
    fin_cases s <;> cases i <;> cases k <;>
      norm_num [diracDepartureFlow_def, table1UnitMultiplicity_def]

/-- `(diracDepartureFlow, diracDepartureVehicles)` satisfies per-arc vehicle capacity on
`spaceNetwork deltaV` for every `deltaV`. -/
theorem isCapacityFeasible_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsCapacityFeasible (spaceNetwork deltaV) diracDepartureFlow diracDepartureVehicles := by
  rw [isCapacityFeasible_iff]
  intro t e he
  rw [arcCargoLoad_spaceNetwork, spaceNetwork_vehicleCap, spaceVehicleCap_def,
    diracDepartureVehicles_apply, shiftVehiclesLeft_def]
  rw [spaceNetwork_arcs, mem_spaceArcs_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases t <;> norm_num [diracDepartureFlow_def, table4Vehicles_def]

/-- `(diracDepartureFlow, diracDepartureVehicles)` has nonnegative integer flows and vehicle counts
on `spaceNetwork deltaV`. -/
theorem isNonnegSchedule_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsNonnegSchedule (spaceNetwork deltaV) diracDepartureFlow diracDepartureVehicles := by
  rw [isNonnegSchedule_iff]
  refine ⟨fun k t e he ↦ ?_, fun t e he ↦ ?_⟩ <;>
    (rw [spaceNetwork_arcs, mem_spaceArcs_iff] at he;
     rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals try (cases k <;> fin_cases t <;> decide)
  all_goals (fin_cases t <;> decide)

/-- The shifted departure schedule `(diracDepartureFlow, diracDepartureVehicles)` is MCNF-feasible
for `table1SupplyDemand` on `spaceNetwork deltaV` for every `deltaV`. -/
theorem isMCNFFeasible_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsMCNFFeasible (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
      diracDepartureVehicles :=
  (isMCNFFeasible_iff _ _ _ _).mpr ⟨isFlowConserved_diracDeparture deltaV,
    isCapacityFeasible_diracDeparture deltaV, isNonnegSchedule_diracDeparture deltaV⟩

/-- `diracDepartureVehicles` and `table4Vehicles` have identical `objectiveCost` for every
`deltaV`. -/
theorem objectiveCost_diracDeparture_eq_table4 (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    objectiveCost (spaceNetwork deltaV) diracDepartureVehicles =
      objectiveCost (spaceNetwork deltaV) table4Vehicles := by
  rw [diracDepartureVehicles_def]
  exact objectiveCost_shiftVehiclesLeft_eq (spaceNetwork deltaV) table4Vehicles
    (fun e _ ↦ table4Vehicles_zero e)

/-- Raw pre-postprocessing arrival-indexed commodity flow described in Section IV.B, containing
spurious unit flows of `.c1` on `(.earth, .leo)`, `(.leo, .lto)`, and `(.lto, .llo)` at printed
Times `4, 5, 6` (`t = 3, 4, 5`) and `.c2` on `(.leo, .lto)` at printed Time `5` (`t = 4`). -/
@[expose] def diracRawArrivalFlow (k : PayloadCommodity) (t : Fin 6)
    (e : SpaceDepot × SpaceDepot) : ℤ :=
  diracArrivalFlow k t e +
    match k, e, t.1 with
    | .c1, (.earth, .leo), 3 | .c1, (.leo, .lto), 4 | .c1, (.lto, .llo), 5 => 1
    | .c2, (.leo, .lto), 4 => 1
    | _, _, _ => 0

theorem diracRawArrivalFlow_def (k : PayloadCommodity) (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    diracRawArrivalFlow k t e = diracArrivalFlow k t e +
      match k, e, t.1 with
      | .c1, (.earth, .leo), 3 | .c1, (.leo, .lto), 4 | .c1, (.lto, .llo), 5 => 1
      | .c2, (.leo, .lto), 4 => 1
      | _, _, _ => 0 := rfl

/-- Prior to post-processing, `diracRawArrivalFlow` violates vehicle capacity under
`table4Vehicles` (carrying positive cargo on unscheduled zero-vehicle slots). -/
theorem not_isCapacityFeasible_diracRawArrivalFlow (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    ¬ IsCapacityFeasible (spaceNetwork deltaV) diracRawArrivalFlow table4Vehicles := by
  rw [isCapacityFeasible_iff]
  intro hCap
  have h := hCap 3 (.earth, .leo) (by rw [spaceNetwork_arcs]; decide)
  rw [arcCargoLoad_spaceNetwork, spaceNetwork_vehicleCap, spaceVehicleCap_def] at h
  norm_num [diracRawArrivalFlow_def, shiftVehiclesRight_def, diracDepartureFlow_def,
    table4Vehicles_def] at h

/-- Applying `zeroUnscheduledFlow table4Vehicles` to `diracRawArrivalFlow` eliminates all four
spurious movements and recovers `diracArrivalFlow` identically. -/
theorem zeroUnscheduledFlow_diracRawArrivalFlow :
    zeroUnscheduledFlow table4Vehicles diracRawArrivalFlow = diracArrivalFlow := by
  ext k t e
  rw [zeroUnscheduledFlow_def, diracRawArrivalFlow_def, diracArrivalFlow_def]
  rcases e with ⟨i, j⟩
  cases k <;> fin_cases t <;> cases i <;> cases j <;>
    simp [table4Vehicles_def, diracDepartureFlow_def]

/-- Printed Table 5 violates Table 4 vehicle capacity at step `5` (printed Time `6`) on both
`(.lto, .lmo)` and `(.lto, .llo)`, where `table5PrintedCargo` lists `90` while `table4Vehicles`
deploys `0` vehicles. -/
theorem table5PrintedCargo_violates_table4_capacity :
    (table4Vehicles 5 (.lto, .lmo) : ℝ) * spaceVehicleCap < table5PrintedCargo 5 (.lto, .lmo) ∧
      (table4Vehicles 5 (.lto, .llo) : ℝ) * spaceVehicleCap <
        table5PrintedCargo 5 (.lto, .llo) := by
  norm_num [table4Vehicles_def, table5PrintedCargo_def, spaceVehicleCap_def]

/-- No commodity flow schedule realizing `table5PrintedCargo` on `spaceArcs` can satisfy
`IsCapacityFeasible` with `table4Vehicles` for any `deltaV`. -/
theorem not_exists_flow_table5PrintedCargo_capacityFeasible
    (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    ¬ ∃ arrFlow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ,
      (∀ (t : Fin 6), ∀ e ∈ spaceArcs,
        arcCargoLoad (spaceNetwork deltaV) arrFlow t e = table5PrintedCargo t e) ∧
        IsCapacityFeasible (spaceNetwork deltaV) arrFlow table4Vehicles := by
  rintro ⟨arrFlow, hCargo, hCap⟩
  have hle := (isCapacityFeasible_iff _ _ _).mp hCap 5 (.lto, .lmo)
    (by rw [spaceNetwork_arcs]; decide)
  rw [hCargo 5 (.lto, .lmo) (by decide), spaceNetwork_vehicleCap] at hle
  linarith [table5PrintedCargo_violates_table4_capacity.1]

/-- Under `diracArrivalFlow`, `arcCargoLoad` on every route in `spaceArcs` equals the unshifted
cargo schedule `table5RestoredCargo`. -/
theorem arcCargoLoad_diracArrivalFlow_eq_table5Restored (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (t : Fin 6) {e : SpaceDepot × SpaceDepot} (he : e ∈ spaceArcs) :
    arcCargoLoad (spaceNetwork deltaV) diracArrivalFlow t e = table5RestoredCargo t e := by
  rw [arcCargoLoad_spaceNetwork, mem_spaceArcs_iff] at *
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases t <;>
    norm_num [diracArrivalFlow_apply, shiftVehiclesRight_def, diracDepartureFlow_def,
      table5RestoredCargo_def]

/-- `diracArrivalFlow` is capacity-feasible with `table4Vehicles` on `spaceNetwork deltaV` for
every `deltaV`. -/
theorem isCapacityFeasible_diracArrivalFlow_table4 (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsCapacityFeasible (spaceNetwork deltaV) diracArrivalFlow table4Vehicles := by
  rw [← shiftVehiclesRight_diracDepartureVehicles]
  exact (isCapacityFeasible_diracDeparture deltaV).shiftVehiclesRight

/-- Destination-demand retention flag for Table 6 (`true` at `.ls` and `.mars`, `false` at all
other depots). -/
@[expose] def spaceRetainDemand (i : SpaceDepot) : Bool := (i == .ls) || (i == .mars)

theorem spaceRetainDemand_def (i : SpaceDepot) :
    spaceRetainDemand i = ((i == .ls) || (i == .mars)) := rfl

@[simp, grind =] theorem spaceRetainDemand_earth : spaceRetainDemand .earth = false := rfl
@[simp, grind =] theorem spaceRetainDemand_leo : spaceRetainDemand .leo = false := rfl
@[simp, grind =] theorem spaceRetainDemand_lto : spaceRetainDemand .lto = false := rfl
@[simp, grind =] theorem spaceRetainDemand_llo : spaceRetainDemand .llo = false := rfl
@[simp, grind =] theorem spaceRetainDemand_ls : spaceRetainDemand .ls = true := rfl
@[simp, grind =] theorem spaceRetainDemand_lmo : spaceRetainDemand .lmo = false := rfl
@[simp, grind =] theorem spaceRetainDemand_mars : spaceRetainDemand .mars = true := rfl

/-- Exact 84-entry reproduction of Table 6: for every `deltaV`, commodity `k`, time step `t`, and
depot `i`, `cumulativeArrivalInventory` of `diracArrivalFlow` under `table1SupplyDemand` and
`spaceRetainDemand` equals `table6Inventory k t i`. -/
theorem cumulativeArrivalInventory_diracArrival_eq_table6 (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (k : PayloadCommodity) (t : Fin 6) (i : SpaceDepot) :
    cumulativeArrivalInventory (spaceNetwork deltaV) table1SupplyDemand spaceRetainDemand
      diracArrivalFlow k t i = table6Inventory k t i := by
  have hArr : diracArrivalFlow = fun k' ↦ shiftVehiclesRight (diracDepartureFlow k') := rfl
  rw [hArr]
  by_cases hRet : spaceRetainDemand i = true
  · have hi : i = .ls ∨ i = .mars := by cases i <;> simp_all
    rcases hi with rfl | rfl
    · rw [cumulativeArrivalInventory_shiftVehiclesRight_destination
        (isFlowConserved_diracDeparture deltaV) k t .ls rfl
        (fun τ ↦ by cases k <;> fin_cases τ <;> norm_num [table1UnitMultiplicity_def])
        (fun e he ↦ by rw [spaceNetwork_arcs] at he; revert e; decide)
        (transitTime_spaceNetwork deltaV .ls), Finset.sum_filter, Fin.sum_univ_six]
      simp only [← Fin.val_fin_le]
      cases k <;> fin_cases t <;> norm_num [table1UnitMultiplicity_def, table6Inventory_def]
    · rw [cumulativeArrivalInventory_shiftVehiclesRight_destination
        (isFlowConserved_diracDeparture deltaV) k t .mars rfl
        (fun τ ↦ by cases k <;> fin_cases τ <;> norm_num [table1UnitMultiplicity_def])
        (fun e he ↦ by rw [spaceNetwork_arcs] at he; revert e; decide)
        (transitTime_spaceNetwork deltaV .mars), Finset.sum_filter, Fin.sum_univ_six]
      simp only [← Fin.val_fin_le]
      cases k <;> fin_cases t <;> norm_num [table1UnitMultiplicity_def, table6Inventory_def]
  · have hFalse : spaceRetainDemand i = false := Bool.eq_false_iff.mpr hRet
    rw [cumulativeArrivalInventory_shiftVehiclesRight_of_retainDemand_false
      (isFlowConserved_diracDeparture deltaV) k t i hFalse (transitTime_spaceNetwork deltaV i),
      outflowLoad_spaceNetwork]
    cases i <;> simp_all only [spaceRetainDemand_ls, spaceRetainDemand_mars,
      Bool.true_eq_false] <;>
      cases k <;> fin_cases t <;> norm_num [diracDepartureFlow_def, table6Inventory_def]

/-! ### 4. Suboptimality of the 17-Vehicle Schedule and Global Optimality of the 16-Vehicle Schedule
-/

/-- Tight 16-vehicle departure schedule removing the single excess vehicle on `(.lto, .llo)` at
departure step `2` (which corresponds to arrival Time `4`, i.e. index `3 : Fin 6`, in Table 4). -/
@[expose] def improvedDepartureVehicles (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℤ :=
  match e, t.1 with
  | (.earth, .leo), 0 | (.earth, .leo), 1 => 2
  | (.leo, .lto), 1 | (.leo, .lto), 2 => 2
  | (.lto, .lmo), 2 | (.lto, .lmo), 3 => 1
  | (.lto, .llo), 2 | (.lto, .llo), 3 => 1
  | (.llo, .ls), 3 | (.llo, .ls), 4 => 1
  | (.lmo, .mars), 3 | (.lmo, .mars), 4 => 1
  | _, _ => 0

theorem improvedDepartureVehicles_def (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    improvedDepartureVehicles t e = match e, t.1 with
      | (.earth, .leo), 0 | (.earth, .leo), 1 => 2
      | (.leo, .lto), 1 | (.leo, .lto), 2 => 2
      | (.lto, .lmo), 2 | (.lto, .lmo), 3 => 1
      | (.lto, .llo), 2 | (.lto, .llo), 3 => 1
      | (.llo, .ls), 3 | (.llo, .ls), 4 => 1
      | (.lmo, .mars), 3 | (.lmo, .mars), 4 => 1
      | _, _ => 0 := rfl

/-- `improvedDepartureVehicles` deploys `16` vehicle-arc traversals across `Fin 6 × spaceArcs`. -/
theorem sum_improvedDepartureVehicles :
    (∑ t : Fin 6, ∑ e ∈ spaceArcs, improvedDepartureVehicles t e) = 16 := by decide

/-- Pointwise agreement of `improvedDepartureVehicles` with the minimal ceiling schedule
`minVehicles (spaceNetwork deltaV) diracDepartureFlow` across all time steps and depot pairs. -/
theorem improvedDepartureVehicles_eq_minVehicles (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    improvedDepartureVehicles t e =
      minVehicles (spaceNetwork deltaV) diracDepartureFlow t e := by
  rw [minVehicles_def, arcCargoLoad_spaceNetwork, spaceNetwork_vehicleCap, spaceVehicleCap_def]
  rcases e with ⟨i, j⟩
  fin_cases t <;> cases i <;> cases j <;>
    norm_num [improvedDepartureVehicles_def, diracDepartureFlow_def]

/-- `(diracDepartureFlow, improvedDepartureVehicles)` is MCNF-feasible for `table1SupplyDemand` on
`spaceNetwork deltaV` for every `deltaV`. -/
theorem isMCNFFeasible_improvedDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsMCNFFeasible (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
      improvedDepartureVehicles := by
  have hEq : improvedDepartureVehicles =
      minVehicles (spaceNetwork deltaV) diracDepartureFlow := by
    ext t e; exact improvedDepartureVehicles_eq_minVehicles deltaV t e
  rw [hEq]
  exact (isMCNFFeasible_diracDeparture deltaV).minVehicles spaceVehicleCap_pos

private lemma objectiveCost_improvedDeparture_explicit (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles =
      4 * deltaV (.earth, .leo) + 4 * deltaV (.leo, .lto) + 2 * deltaV (.lto, .lmo) +
        2 * deltaV (.lto, .llo) + 2 * deltaV (.llo, .ls) + 2 * deltaV (.lmo, .mars) := by
  rw [objectiveCost_def, spaceNetwork_arcs, spaceNetwork_arcCost, Fin.sum_univ_six]
  simp only [sum_spaceArcs, improvedDepartureVehicles_def]
  norm_num; ring

/-- Removing the excess vehicle on `(.lto, .llo)` at departure step `2` reduces `objectiveCost` by
`deltaV (.lto, .llo)` for every route-cost assignment `deltaV`. -/
theorem objectiveCost_improvedDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles =
      objectiveCost (spaceNetwork deltaV) diracDepartureVehicles - deltaV (.lto, .llo) := by
  have hDiff : objectiveCost (spaceNetwork deltaV)
      (diracDepartureVehicles - improvedDepartureVehicles) = deltaV (.lto, .llo) := by
    rw [objectiveCost_def, spaceNetwork_arcs, spaceNetwork_arcCost, Fin.sum_univ_six]
    simp only [sum_spaceArcs, Pi.sub_apply, diracDepartureVehicles_apply, shiftVehiclesLeft_def,
      table4Vehicles_def, improvedDepartureVehicles_def]
    norm_num
  rw [objectiveCost_sub] at hDiff; linarith

/-- Whenever `0 < deltaV (.lto, .llo)`, the 17-vehicle Dirac-3 schedule
`(diracDepartureFlow, diracDepartureVehicles)` is strictly suboptimal. -/
theorem not_isMCNFOptimal_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (hPos : 0 < deltaV (.lto, .llo)) :
    ¬ IsMCNFOptimal (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
      diracDepartureVehicles := by
  rw [isMCNFOptimal_iff]
  rintro ⟨_, hMin⟩
  have hLe := hMin diracDepartureFlow improvedDepartureVehicles
    (isMCNFFeasible_improvedDeparture deltaV)
  linarith [objectiveCost_improvedDeparture deltaV]

private lemma sum_fin6_two_le {v : Fin 6 → ℤ} (hNonneg : ∀ t : Fin 6, 0 ≤ v t)
    {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂) :
    (v t₁ : ℝ) + (v t₂ : ℝ) ≤ ∑ t : Fin 6, (v t : ℝ) := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({t₁, t₂} : Finset (Fin 6)))
    (fun t _ _ ↦ (Int.cast_nonneg (hNonneg t) : (0 : ℝ) ≤ (v t : ℝ)))
  rwa [Finset.sum_pair hne] at hle

private lemma nodal_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    (t : Fin 6) (i : SpaceDepot) :
    (∑ k : PayloadCommodity, outflowLoad (spaceNetwork deltaV) flow k t i) -
      (∑ k : PayloadCommodity, delayedInflowLoad (spaceNetwork deltaV) flow k t i) =
      table1SupplyDemand .c1 t i + table1SupplyDemand .c2 t i := by
  have h1 := (isFlowConserved_iff _ _ _).mp hCons .c1 t i
  have h2 := (isFlowConserved_iff _ _ _).mp hCons .c2 t i
  simp only [sum_payloadCommodity]; linarith

private lemma leo_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) :
    arcCargoLoad (spaceNetwork deltaV) flow t (.leo, .lto) +
      arcCargoLoad (spaceNetwork deltaV) flow t (.leo, .llo) =
      arcCargoLoad (spaceNetwork deltaV) flow s (.earth, .leo) := by
  have h := nodal_cargo_step hCons t .leo
  simp only [sum_payloadCommodity, outflowLoad_spaceNetwork,
    delayedInflowLoad_spaceNetwork_step deltaV flow _ hst, spaceLoadSize_c1, spaceLoadSize_c2,
    arcCargoLoad_spaceNetwork, table1SupplyDemand_apply, table1UnitMultiplicity_def,
    Int.cast_zero, zero_mul, add_zero] at h ⊢
  linarith

private lemma mars_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) :
    arcCargoLoad (spaceNetwork deltaV) flow s (.lmo, .mars) =
      -(table1SupplyDemand .c1 t .mars + table1SupplyDemand .c2 t .mars) := by
  have h := nodal_cargo_step hCons t .mars
  simp only [sum_payloadCommodity, outflowLoad_spaceNetwork,
    delayedInflowLoad_spaceNetwork_step deltaV flow _ hst, spaceLoadSize_c1, spaceLoadSize_c2,
    arcCargoLoad_spaceNetwork] at h ⊢
  linarith

private lemma lmo_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) :
    arcCargoLoad (spaceNetwork deltaV) flow s (.lto, .lmo) =
      arcCargoLoad (spaceNetwork deltaV) flow t (.lmo, .mars) := by
  have h := nodal_cargo_step hCons t .lmo
  simp only [sum_payloadCommodity, outflowLoad_spaceNetwork,
    delayedInflowLoad_spaceNetwork_step deltaV flow _ hst, spaceLoadSize_c1, spaceLoadSize_c2,
    arcCargoLoad_spaceNetwork, table1SupplyDemand_apply, table1UnitMultiplicity_def,
    Int.cast_zero, zero_mul, add_zero] at h ⊢
  linarith

private lemma ls_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) :
    arcCargoLoad (spaceNetwork deltaV) flow s (.llo, .ls) =
      -(table1SupplyDemand .c1 t .ls + table1SupplyDemand .c2 t .ls) := by
  have h := nodal_cargo_step hCons t .ls
  simp only [sum_payloadCommodity, outflowLoad_spaceNetwork,
    delayedInflowLoad_spaceNetwork_step deltaV flow _ hst, spaceLoadSize_c1, spaceLoadSize_c2,
    arcCargoLoad_spaceNetwork] at h ⊢
  linarith

private lemma llo_cargo_step {deltaV : SpaceDepot × SpaceDepot → ℝ}
    {flow : PayloadCommodity → Fin 6 → SpaceDepot × SpaceDepot → ℤ}
    (hCons : IsFlowConserved (spaceNetwork deltaV) table1SupplyDemand flow)
    (hFlowNonneg : ∀ k t, ∀ e ∈ spaceArcs, 0 ≤ flow k t e)
    {s t : Fin 6} (hst : s.1 + 1 = t.1) :
    arcCargoLoad (spaceNetwork deltaV) flow t (.llo, .ls) ≤
      arcCargoLoad (spaceNetwork deltaV) flow s (.leo, .llo) +
        arcCargoLoad (spaceNetwork deltaV) flow s (.lto, .llo) := by
  have h := nodal_cargo_step hCons t .llo
  have hnn := arcCargoLoad_nonneg (spaceNetwork deltaV) flow t (.llo, .lto)
    (fun k ↦ (spaceLoadSize_pos k).le) (fun k ↦ hFlowNonneg k t (.llo, .lto) (by decide))
  simp only [sum_payloadCommodity, outflowLoad_spaceNetwork,
    delayedInflowLoad_spaceNetwork_step deltaV flow _ hst, spaceLoadSize_c1, spaceLoadSize_c2,
    arcCargoLoad_spaceNetwork, table1SupplyDemand_apply, table1UnitMultiplicity_def,
    Int.cast_zero, zero_mul, add_zero] at h hnn ⊢
  linarith

/-- Global optimality of `(diracDepartureFlow, improvedDepartureVehicles)`: for every nonnegative
route-cost assignment `deltaV` on `spaceArcs` satisfying the transfer-shortcut triangle inequality
`deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)`, the 16-vehicle schedule
minimizes `objectiveCost` over all MCNF-feasible schedules for `table1SupplyDemand`. -/
theorem isMCNFOptimal_improvedDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (hNonneg : ∀ e ∈ spaceArcs, 0 ≤ deltaV e)
    (hTri : deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)) :
    IsMCNFOptimal (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
      improvedDepartureVehicles := by
  rw [isMCNFOptimal_iff]
  refine ⟨isMCNFFeasible_improvedDeparture deltaV, fun flow vehicles hFeas ↦ ?_⟩
  rcases (isMCNFFeasible_iff _ _ _ _).mp hFeas with ⟨hCons, hCap, hNonnegSched⟩
  rcases (isNonnegSchedule_iff _ _ _).mp hNonnegSched with ⟨hFlowNonneg, hVehNonneg⟩
  rw [spaceNetwork_arcs] at hFlowNonneg hVehNonneg
  have hv_earth_0 : 2 ≤ vehicles 0 (.earth, .leo) := two_le_vehicles_zero_earth_leo hFeas
  have hv_earth_1 : 2 ≤ vehicles 1 (.earth, .leo) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 180) ?_ (by norm_num)
    rw [earth_cargo_eq hCons 1]; norm_num [table1UnitMultiplicity_def]
  have hCargo_earth_2 : arcCargoLoad (spaceNetwork deltaV) flow 2 (.earth, .leo) = 0 := by
    rw [earth_cargo_eq hCons 2]; norm_num [table1UnitMultiplicity_def]
  have hv_leo_1 : 2 ≤ vehicles 1 (.leo, .lto) + vehicles 1 (.leo, .llo) := by
    refine le_add_vehicles_of_cargo_le hCap (by decide) (by decide) (c := 120) ?_ (by norm_num)
    rw [leo_cargo_step hCons (s := 0) (t := 1) rfl, earth_cargo_eq hCons 0]
    norm_num [table1UnitMultiplicity_def]
  have hv_leo_2 : 2 ≤ vehicles 2 (.leo, .lto) + vehicles 2 (.leo, .llo) := by
    refine le_add_vehicles_of_cargo_le hCap (by decide) (by decide) (c := 180) ?_ (by norm_num)
    rw [leo_cargo_step hCons (s := 1) (t := 2) rfl, earth_cargo_eq hCons 1]
    norm_num [table1UnitMultiplicity_def]
  have hCargo_leo_llo_3 : arcCargoLoad (spaceNetwork deltaV) flow 3 (.leo, .llo) = 0 := by
    have hsum := leo_cargo_step hCons (s := 2) (t := 3) rfl
    rw [hCargo_earth_2] at hsum
    have hnn1 := arcCargoLoad_nonneg (spaceNetwork deltaV) flow 3 (.leo, .lto)
      (fun k ↦ (spaceLoadSize_pos k).le) (fun k ↦ hFlowNonneg k 3 (.leo, .lto) (by decide))
    have hnn2 := arcCargoLoad_nonneg (spaceNetwork deltaV) flow 3 (.leo, .llo)
      (fun k ↦ (spaceLoadSize_pos k).le) (fun k ↦ hFlowNonneg k 3 (.leo, .llo) (by decide))
    linarith
  have hv_mars_3 : 1 ≤ vehicles 3 (.lmo, .mars) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 60) ?_ (by norm_num)
    rw [mars_cargo_step hCons (s := 3) (t := 4) rfl]; norm_num [table1UnitMultiplicity_def]
  have hv_mars_4 : 1 ≤ vehicles 4 (.lmo, .mars) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 90) ?_ (by norm_num)
    rw [mars_cargo_step hCons (s := 4) (t := 5) rfl]; norm_num [table1UnitMultiplicity_def]
  have hv_lmo_2 : 1 ≤ vehicles 2 (.lto, .lmo) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 60) ?_ (by norm_num)
    rw [lmo_cargo_step hCons (s := 2) (t := 3) rfl, mars_cargo_step hCons (s := 3) (t := 4) rfl]
    norm_num [table1UnitMultiplicity_def]
  have hv_lmo_3 : 1 ≤ vehicles 3 (.lto, .lmo) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 90) ?_ (by norm_num)
    rw [lmo_cargo_step hCons (s := 3) (t := 4) rfl, mars_cargo_step hCons (s := 4) (t := 5) rfl]
    norm_num [table1UnitMultiplicity_def]
  have hv_ls_3 : 1 ≤ vehicles 3 (.llo, .ls) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 60) ?_ (by norm_num)
    rw [ls_cargo_step hCons (s := 3) (t := 4) rfl]; norm_num [table1UnitMultiplicity_def]
  have hv_ls_4 : 1 ≤ vehicles 4 (.llo, .ls) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 90) ?_ (by norm_num)
    rw [ls_cargo_step hCons (s := 4) (t := 5) rfl]; norm_num [table1UnitMultiplicity_def]
  have hv_llo_2 : 1 ≤ vehicles 2 (.leo, .llo) + vehicles 2 (.lto, .llo) := by
    refine le_add_vehicles_of_cargo_le hCap (by decide) (by decide) (c := 60) ?_ (by norm_num)
    have h := llo_cargo_step hCons hFlowNonneg (s := 2) (t := 3) rfl
    rw [ls_cargo_step hCons (s := 3) (t := 4) rfl] at h
    norm_num [table1UnitMultiplicity_def] at h; exact h
  have hv_llo_3 : 1 ≤ vehicles 3 (.lto, .llo) := by
    refine le_vehicles_of_cargo_le hCap (by decide) (c := 90) ?_ (by norm_num)
    have h := llo_cargo_step hCons hFlowNonneg (s := 3) (t := 4) rfl
    rw [hCargo_leo_llo_3, zero_add, ls_cargo_step hCons (s := 4) (t := 5) rfl] at h
    norm_num [table1UnitMultiplicity_def] at h; exact h
  rw [objectiveCost_improvedDeparture_explicit, objectiveCost_def, spaceNetwork_arcs,
    spaceNetwork_arcCost, Finset.sum_comm, sum_spaceArcs]
  simp only [← Finset.mul_sum]
  have hS12 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.earth, .leo) (by decide))
    (t₁ := 0) (t₂ := 1) (by decide)
  have hS23 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.leo, .lto) (by decide))
    (t₁ := 1) (t₂ := 2) (by decide)
  have hS24 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.leo, .llo) (by decide))
    (t₁ := 1) (t₂ := 2) (by decide)
  have hS36 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.lto, .lmo) (by decide))
    (t₁ := 2) (t₂ := 3) (by decide)
  have hS34 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.lto, .llo) (by decide))
    (t₁ := 2) (t₂ := 3) (by decide)
  have hS45 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.llo, .ls) (by decide))
    (t₁ := 3) (t₂ := 4) (by decide)
  have hS67 := sum_fin6_two_le (fun t ↦ hVehNonneg t (.lmo, .mars) (by decide))
    (t₁ := 3) (t₂ := 4) (by decide)
  have hS43 : (0 : ℝ) ≤ ∑ t : Fin 6, (vehicles t (.llo, .lto) : ℝ) :=
    Finset.sum_nonneg fun t _ ↦ Int.cast_nonneg (hVehNonneg t (.llo, .lto) (by decide))
  have hc12 := hNonneg (.earth, .leo) (by decide)
  have hc23 := hNonneg (.leo, .lto) (by decide)
  have hc24 := hNonneg (.leo, .llo) (by decide)
  have hc36 := hNonneg (.lto, .lmo) (by decide)
  have hc34 := hNonneg (.lto, .llo) (by decide)
  have hc45 := hNonneg (.llo, .ls) (by decide)
  have hc67 := hNonneg (.lmo, .mars) (by decide)
  have hc43 := hNonneg (.llo, .lto) (by decide)
  have hr_earth_0 : (2 : ℝ) ≤ (vehicles 0 (.earth, .leo) : ℝ) := by exact_mod_cast hv_earth_0
  have hr_earth_1 : (2 : ℝ) ≤ (vehicles 1 (.earth, .leo) : ℝ) := by exact_mod_cast hv_earth_1
  have hr_lmo_2 : (1 : ℝ) ≤ (vehicles 2 (.lto, .lmo) : ℝ) := by exact_mod_cast hv_lmo_2
  have hr_lmo_3 : (1 : ℝ) ≤ (vehicles 3 (.lto, .lmo) : ℝ) := by exact_mod_cast hv_lmo_3
  have hr_ls_3 : (1 : ℝ) ≤ (vehicles 3 (.llo, .ls) : ℝ) := by exact_mod_cast hv_ls_3
  have hr_ls_4 : (1 : ℝ) ≤ (vehicles 4 (.llo, .ls) : ℝ) := by exact_mod_cast hv_ls_4
  have hr_mars_3 : (1 : ℝ) ≤ (vehicles 3 (.lmo, .mars) : ℝ) := by exact_mod_cast hv_mars_3
  have hr_mars_4 : (1 : ℝ) ≤ (vehicles 4 (.lmo, .mars) : ℝ) := by exact_mod_cast hv_mars_4
  have hv24_1 : (0 : ℝ) ≤ (vehicles 1 (.leo, .llo) : ℝ) :=
    Int.cast_nonneg (hVehNonneg 1 (.leo, .llo) (by decide))
  have hv24_2 : (0 : ℝ) ≤ (vehicles 2 (.leo, .llo) : ℝ) :=
    Int.cast_nonneg (hVehNonneg 2 (.leo, .llo) (by decide))
  have hr_leo_1 : (2 : ℝ) ≤ (vehicles 1 (.leo, .lto) : ℝ) + (vehicles 1 (.leo, .llo) : ℝ) := by
    exact_mod_cast hv_leo_1
  have hr_leo_2 : (2 : ℝ) ≤ (vehicles 2 (.leo, .lto) : ℝ) + (vehicles 2 (.leo, .llo) : ℝ) := by
    exact_mod_cast hv_leo_2
  have hr_llo_2 : (1 : ℝ) ≤ (vehicles 2 (.leo, .llo) : ℝ) + (vehicles 2 (.lto, .llo) : ℝ) := by
    exact_mod_cast hv_llo_2
  have hr_llo_3 : (1 : ℝ) ≤ (vehicles 3 (.lto, .llo) : ℝ) := by exact_mod_cast hv_llo_3
  nlinarith

private def shortcutDeltaV : SpaceDepot × SpaceDepot → ℝ
  | (.leo, .lto) | (.lto, .llo) => 10
  | _ => 1

private def shortcutFlow (_ : PayloadCommodity) (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℤ :=
  match e, t.1 with
  | (.earth, .leo), 0 => 4 | (.earth, .leo), 1 => 6
  | (.leo, .lto), 1 => 2   | (.leo, .llo), 1 => 2
  | (.leo, .lto), 2 => 4   | (.leo, .llo), 2 => 2
  | (.lto, .lmo), 2 => 2   | (.llo, .lto), 2 => 2
  | (.lto, .lmo), 3 | (.lto, .llo), 3 => 3
  | (.llo, .ls), 3 | (.lmo, .mars), 3 => 2
  | (.llo, .ls), 4 | (.lmo, .mars), 4 => 3
  | _, _ => 0

private def shortcutVehicles (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℤ :=
  match e, t.1 with
  | (.earth, .leo), 0 | (.earth, .leo), 1 => 2
  | (.leo, .lto), 1 | (.leo, .llo), 1 => 1
  | (.leo, .lto), 2 => 2
  | (.leo, .llo), 2 | (.lto, .lmo), 2 | (.llo, .lto), 2 => 1
  | (.lto, .lmo), 3 | (.lto, .llo), 3 | (.llo, .ls), 3 | (.lmo, .mars), 3 => 1
  | (.llo, .ls), 4 | (.lmo, .mars), 4 => 1
  | _, _ => 0

private lemma isFlowConserved_shortcutFlow :
    IsFlowConserved (spaceNetwork shortcutDeltaV) table1SupplyDemand shortcutFlow := by
  refine check_flow_conserved_six shortcutDeltaV shortcutFlow (fun k i ↦ ?_) (fun k s i ↦ ?_)
  · rw [outflowLoad_spaceNetwork]
    cases i <;> cases k <;> norm_num [shortcutFlow, table1UnitMultiplicity_def]
  · rw [outflowLoad_spaceNetwork, delayedInflowLoad_spaceNetwork_step shortcutDeltaV _ k
      (s := s.castSucc) (t := s.succ) (by simp)]
    fin_cases s <;> cases i <;> cases k <;>
      norm_num [shortcutFlow, table1UnitMultiplicity_def]

private lemma isMCNFFeasible_shortcut :
    IsMCNFFeasible (spaceNetwork shortcutDeltaV) table1SupplyDemand
      shortcutFlow shortcutVehicles := by
  rw [isMCNFFeasible_iff, isCapacityFeasible_iff, isNonnegSchedule_iff]
  refine ⟨isFlowConserved_shortcutFlow, fun t e he ↦ ?_, ⟨fun k t e he ↦ ?_, fun t e he ↦ ?_⟩⟩
  · rw [arcCargoLoad_spaceNetwork, spaceNetwork_vehicleCap, spaceVehicleCap_def]
    rw [spaceNetwork_arcs, mem_spaceArcs_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases t <;> norm_num [shortcutFlow, shortcutVehicles]
  · rw [spaceNetwork_arcs, mem_spaceArcs_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases k <;> fin_cases t <;> decide
  · rw [spaceNetwork_arcs, mem_spaceArcs_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases t <;> decide

/-- Sharpness of the triangle-inequality hypothesis in `isMCNFOptimal_improvedDeparture`: there
exists a strictly positive route-cost assignment `deltaV` on `spaceArcs` violating
`deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)` for which
`(diracDepartureFlow, improvedDepartureVehicles)` is not MCNF-optimal. -/
theorem exists_deltaV_not_isMCNFOptimal_improvedDeparture :
    ∃ deltaV : SpaceDepot × SpaceDepot → ℝ,
      (∀ e ∈ spaceArcs, 0 < deltaV e) ∧
      ¬ IsMCNFOptimal (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
        improvedDepartureVehicles := by
  refine ⟨shortcutDeltaV, fun e he ↦ ?_, ?_⟩
  · rw [mem_spaceArcs_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [shortcutDeltaV]
  · rw [isMCNFOptimal_iff]
    rintro ⟨_, hMin⟩
    have hLe := hMin shortcutFlow shortcutVehicles isMCNFFeasible_shortcut
    rw [objectiveCost_improvedDeparture_explicit, objectiveCost_def, spaceNetwork_arcs,
      spaceNetwork_arcCost, Fin.sum_univ_six] at hLe
    simp only [sum_spaceArcs] at hLe
    norm_num [shortcutDeltaV, shortcutVehicles] at hLe

/-- Model-level cost bounds implied solely by the reported `quantumresults.tex` (line 24) data
(`objectiveCost table4Vehicles = 62.08` Km/s and `0 < deltaV (.lto, .llo) ≤ 0.86` Km/s), without
requiring the unbundled `space.drawio.png` figure: the 16-vehicle schedule satisfies
`61.22 ≤ objectiveCost improvedDepartureVehicles < 62.08`. -/
theorem improvedDeparture_objectiveCost_bounds_of_table4_eq
    (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (hTable4 : objectiveCost (spaceNetwork deltaV) table4Vehicles = 6208 / 100)
    (hPos : 0 < deltaV (.lto, .llo)) (hLe : deltaV (.lto, .llo) ≤ 86 / 100) :
    (6122 / 100 : ℝ) ≤ objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles ∧
      objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < 6208 / 100 := by
  have h1 := objectiveCost_diracDeparture_eq_table4 deltaV
  have h2 := objectiveCost_improvedDeparture deltaV
  constructor <;> linarith

/-! ### 5. Benchmark `ΔV` Realizability Witness (`benchmarkDeltaV`) and Dynamic Range Inflation -/

/-- Explicit rational velocity-change realizability witness (in Km/s) on `spaceArcs` (supplied
because `space.drawio.png` is unbundled in the source archive) matching the reported `62.08` Km/s
Dirac-3 objective value, `61.22` Km/s global optimum, and small-cost arc subset
`{(.lto, .llo), (.lmo, .mars)}` at threshold `0.86` Km/s. -/
@[expose] noncomputable def benchmarkDeltaV : SpaceDepot × SpaceDepot → ℝ
  | (.earth, .leo) => 95 / 10
  | (.leo, .lto) => 32 / 10
  | (.leo, .llo) => 41 / 10
  | (.lto, .lmo) => 16 / 10
  | (.lto, .llo) => 86 / 100
  | (.llo, .ls) => 19 / 10
  | (.lmo, .mars) => 85 / 100
  | (.llo, .lto) => 9 / 10
  | _ => 0

theorem benchmarkDeltaV_def (e : SpaceDepot × SpaceDepot) :
    benchmarkDeltaV e = match e with
      | (.earth, .leo) => 95 / 10 | (.leo, .lto) => 32 / 10
      | (.leo, .llo) => 41 / 10   | (.lto, .lmo) => 16 / 10
      | (.lto, .llo) => 86 / 100  | (.llo, .ls) => 19 / 10
      | (.lmo, .mars) => 85 / 100 | (.llo, .lto) => 9 / 10
      | _ => 0 := rfl

@[simp, grind =] theorem benchmarkDeltaV_earth_leo : benchmarkDeltaV (.earth, .leo) = 95 / 10 := rfl
@[simp, grind =] theorem benchmarkDeltaV_leo_lto : benchmarkDeltaV (.leo, .lto) = 32 / 10 := rfl
@[simp, grind =] theorem benchmarkDeltaV_leo_llo : benchmarkDeltaV (.leo, .llo) = 41 / 10 := rfl
@[simp, grind =] theorem benchmarkDeltaV_lto_lmo : benchmarkDeltaV (.lto, .lmo) = 16 / 10 := rfl
@[simp, grind =] theorem benchmarkDeltaV_lto_llo : benchmarkDeltaV (.lto, .llo) = 86 / 100 := rfl
@[simp, grind =] theorem benchmarkDeltaV_llo_ls : benchmarkDeltaV (.llo, .ls) = 19 / 10 := rfl
@[simp, grind =] theorem benchmarkDeltaV_lmo_mars : benchmarkDeltaV (.lmo, .mars) = 85 / 100 := rfl
@[simp, grind =] theorem benchmarkDeltaV_llo_lto : benchmarkDeltaV (.llo, .lto) = 9 / 10 := rfl

/-- Every route in `spaceArcs` has strictly positive velocity-change cost under
`benchmarkDeltaV`. -/
theorem benchmarkDeltaV_pos {e : SpaceDepot × SpaceDepot} (he : e ∈ spaceArcs) :
    0 < benchmarkDeltaV e := by
  rw [mem_spaceArcs_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Filtering `spaceArcs` by `benchmarkDeltaV e ≤ 86 / 100` (`0.86` Km/s) selects precisely the
two small-cost routes `(.lto, .llo)` ($N_3 \to N_4$) and `(.lmo, .mars)` ($N_6 \to N_7$). -/
theorem smallCostArcs_benchmarkDeltaV :
    spaceArcs.filter (fun e ↦ benchmarkDeltaV e ≤ 86 / 100) =
      {(.lto, .llo), (.lmo, .mars)} := by
  ext e
  simp only [Finset.mem_filter, mem_spaceArcs_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hle⟩
    all_goals norm_num at hle
    all_goals simp
  · rintro (rfl | rfl) <;> norm_num

/-- Under `benchmarkDeltaV`, the 16-vehicle schedule `improvedDepartureVehicles` achieves exact
objective value `6122 / 100` (`61.22` Km/s). -/
theorem objectiveCost_benchmark_improved :
    objectiveCost (spaceNetwork benchmarkDeltaV) improvedDepartureVehicles = 6122 / 100 := by
  rw [objectiveCost_improvedDeparture_explicit]; norm_num

/-- Under `benchmarkDeltaV`, the 17-vehicle schedule `table4Vehicles` achieves exact objective
value `6208 / 100` (`62.08` Km/s). -/
theorem objectiveCost_benchmark_table4 :
    objectiveCost (spaceNetwork benchmarkDeltaV) table4Vehicles = 6208 / 100 := by
  have h1 := objectiveCost_diracDeparture_eq_table4 benchmarkDeltaV
  have h2 := objectiveCost_improvedDeparture benchmarkDeltaV
  have h3 := objectiveCost_benchmark_improved
  rw [benchmarkDeltaV_lto_llo] at h2
  linarith

/-- Under `benchmarkDeltaV`, the 17-vehicle Dirac-3 schedule
`(diracDepartureFlow, diracDepartureVehicles)` is strictly suboptimal. -/
theorem not_isMCNFOptimal_benchmark_diracDeparture :
    ¬ IsMCNFOptimal (spaceNetwork benchmarkDeltaV) table1SupplyDemand diracDepartureFlow
      diracDepartureVehicles :=
  not_isMCNFOptimal_diracDeparture benchmarkDeltaV (by norm_num)

/-- Under `benchmarkDeltaV`, `(diracDepartureFlow, improvedDepartureVehicles)` is globally
MCNF-optimal for `table1SupplyDemand`. -/
theorem isMCNFOptimal_benchmark_improved :
    IsMCNFOptimal (spaceNetwork benchmarkDeltaV) table1SupplyDemand diracDepartureFlow
      improvedDepartureVehicles :=
  isMCNFOptimal_improvedDeparture benchmarkDeltaV
    (fun _ he ↦ (benchmarkDeltaV_pos he).le) (by norm_num)

/-- Including the small-cost routes (`benchmarkDeltaV e ≤ 86 / 100`) strictly increases the
decibel coefficient dynamic range `Optimization.SimplexPolynomial.dynamicRangeDb` of the route-cost
spectrum on `spaceArcs`. -/
theorem dynamicRangeDb_benchmark_strict_increase :
    let largeCosts := (spaceArcs.filter (fun e ↦ 86 / 100 < benchmarkDeltaV e)).image
      benchmarkDeltaV
    let allCosts := spaceArcs.image benchmarkDeltaV
    Optimization.SimplexPolynomial.dynamicRangeDb largeCosts <
      Optimization.SimplexPolynomial.dynamicRangeDb allCosts := by
  dsimp only
  set largeCosts : Finset ℝ :=
    (spaceArcs.filter (fun e ↦ 86 / 100 < benchmarkDeltaV e)).image benchmarkDeltaV
  set allCosts : Finset ℝ := spaceArcs.image benchmarkDeltaV
  have hMem95 : (95 / 10 : ℝ) ∈ largeCosts.filter (· ≠ 0) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(.earth, .leo),
      Finset.mem_filter.mpr ⟨by decide, by norm_num⟩, rfl⟩, by norm_num⟩
  have hne₁ : (largeCosts.filter (· ≠ 0)).Nonempty := ⟨95 / 10, hMem95⟩
  have hlt : Optimization.SimplexPolynomial.dynamicRangeDb largeCosts <
      Optimization.SimplexPolynomial.dynamicRangeDb (insert (86 / 100) largeCosts) := by
    refine Optimization.SimplexPolynomial.dynamicRangeDb_lt_of_abs_lt_min hne₁ (by norm_num)
      fun y hy _ ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    have hgt : (86 / 100 : ℝ) < benchmarkDeltaV e := (Finset.mem_filter.mp he).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 86 / 100),
      abs_of_pos ((by norm_num : (0 : ℝ) < 86 / 100).trans hgt)]
    exact hgt
  have hsub : insert (86 / 100) largeCosts ⊆ allCosts := by
    refine Finset.insert_subset (Finset.mem_image.mpr ⟨(.lto, .llo), by decide, rfl⟩)
      (Finset.image_subset_image (Finset.filter_subset _ _))
  have hne_ins : ((insert (86 / 100) largeCosts).filter (· ≠ 0)).Nonempty :=
    hne₁.mono (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  exact hlt.trans_le (Optimization.SimplexPolynomial.dynamicRangeDb_mono hsub hne_ins)

/-- Route-cost profile obtained from `deltaV` by suppressing the two small-cost routes
`(.lto, .llo)` ($N_3 \to N_4$) and `(.lmo, .mars)` ($N_6 \to N_7$). -/
@[expose] def withoutSmallSpaceCosts (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    SpaceDepot × SpaceDepot → ℝ :=
  fun e ↦ if e = (.lto, .llo) ∨ e = (.lmo, .mars) then 0 else deltaV e

theorem withoutSmallSpaceCosts_def (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (e : SpaceDepot × SpaceDepot) :
    withoutSmallSpaceCosts deltaV e =
      if e = (.lto, .llo) ∨ e = (.lmo, .mars) then 0 else deltaV e := rfl

private lemma mcnfMatrix_spaceNetwork_int (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (c : MCNFConstraint SpaceDepot PayloadCommodity 6 (spaceNetwork deltaV).arcs)
    (v : MCNFVar SpaceDepot PayloadCommodity 6 (spaceNetwork deltaV).arcs) :
    ∃ m : ℤ, mcnfMatrix (spaceNetwork deltaV) c v = (m : ℝ) := by
  rcases c with ⟨k, t, i⟩ | ⟨t, e⟩
  · rcases v with ⟨k', t', e'⟩ | q
    · rw [mcnfMatrix_inl_inl, spaceNetwork_loadSize]
      by_cases hk : k' = k
      · cases k
        · simp only [hk, ↓reduceIte, spaceLoadSize_c1]
          split_ifs <;> [exact ⟨0, by norm_num⟩; exact ⟨10, by norm_num⟩;
            exact ⟨-10, by norm_num⟩; exact ⟨0, by norm_num⟩]
        · simp only [hk, ↓reduceIte, spaceLoadSize_c2]
          split_ifs <;> [exact ⟨0, by norm_num⟩; exact ⟨20, by norm_num⟩;
            exact ⟨-20, by norm_num⟩; exact ⟨0, by norm_num⟩]
      · exact ⟨0, by simp [hk]⟩
    · exact ⟨0, by rw [mcnfMatrix_inl_inr]; norm_num⟩
  · rcases v with ⟨k', t', e'⟩ | ⟨t', e'⟩ | ⟨t', e'⟩
    · rw [mcnfMatrix_inr_inl, spaceNetwork_loadSize]
      cases k'
      · split_ifs <;> [exact ⟨10, by norm_num⟩; exact ⟨0, by norm_num⟩]
      · split_ifs <;> [exact ⟨20, by norm_num⟩; exact ⟨0, by norm_num⟩]
    · rw [mcnfMatrix_inr_inr_inl, spaceNetwork_vehicleCap, spaceVehicleCap_def]
      split_ifs <;> [exact ⟨-100, by norm_num⟩; exact ⟨0, by norm_num⟩]
    · rw [mcnfMatrix_inr_inr_inr]
      split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]

private lemma mcnfRhs_spaceNetwork_int (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (c : MCNFConstraint SpaceDepot PayloadCommodity 6 (spaceNetwork deltaV).arcs) :
    ∃ m : ℤ, mcnfRhs (spaceNetwork deltaV) table1SupplyDemand c = (m : ℝ) := by
  rcases c with ⟨k, t, i⟩ | p
  · cases k
    · exact ⟨table1UnitMultiplicity .c1 t i * 10, by
        rw [mcnfRhs_inl, table1SupplyDemand_apply]; simp⟩
    · exact ⟨table1UnitMultiplicity .c2 t i * 20, by
        rw [mcnfRhs_inl, table1SupplyDemand_apply]; simp⟩
  · exact ⟨0, by rw [mcnfRhs_inr]; simp⟩

private lemma exists_int_sum {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ x : ι, ∃ m : ℤ, f x = (m : ℝ)) : ∃ m : ℤ, (∑ x : ι, f x) = (m : ℝ) :=
  Finset.sum_induction f (fun s ↦ ∃ m : ℤ, s = (m : ℝ))
    (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by push_cast [ha, hb]; rfl⟩)
    ⟨0, by simp⟩ fun x _ ↦ hf x

private lemma mcnfQuboMatrix_spaceNetwork_int_mul (deltaV : SpaceDepot × SpaceDepot → ℝ) (α : ℝ)
    (u v : MCNFVar SpaceDepot PayloadCommodity 6 (spaceNetwork deltaV).arcs) :
    ∃ m : ℤ, mcnfQuboMatrix (spaceNetwork deltaV) α u v = α * (m : ℝ) := by
  rw [mcnfQuboMatrix_apply]
  obtain ⟨m, hm⟩ := exists_int_sum
    (f := fun c ↦ mcnfMatrix (spaceNetwork deltaV) c u * mcnfMatrix (spaceNetwork deltaV) c v)
    fun c ↦ by
      obtain ⟨a, ha⟩ := mcnfMatrix_spaceNetwork_int deltaV c u
      obtain ⟨b, hb⟩ := mcnfMatrix_spaceNetwork_int deltaV c v
      exact ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
  exact ⟨m, by rw [hm]⟩

private lemma mcnfQuboLinear_flow_spaceNetwork_int_mul (deltaV : SpaceDepot × SpaceDepot → ℝ)
    (α : ℝ) (p : PayloadCommodity × Fin 6 × MCNFArc (spaceNetwork deltaV).arcs) :
    ∃ m : ℤ, mcnfQuboLinear (spaceNetwork deltaV) table1SupplyDemand α (Sum.inl p) =
      α * (m : ℝ) := by
  rw [mcnfQuboLinear_inl]
  obtain ⟨m, hm⟩ := exists_int_sum
    (f := fun c ↦ mcnfMatrix (spaceNetwork deltaV) c (Sum.inl p) *
      mcnfRhs (spaceNetwork deltaV) table1SupplyDemand c)
    fun c ↦ by
      obtain ⟨a, ha⟩ := mcnfMatrix_spaceNetwork_int deltaV c (Sum.inl p)
      obtain ⟨b, hb⟩ := mcnfRhs_spaceNetwork_int deltaV c
      exact ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
  refine ⟨-(2 * m), ?_⟩
  rw [hm]
  push_cast
  ring

private lemma abs_lt_of_eq_mul_int {α y : ℝ} {m : ℤ} (hα : (86 / 100 : ℝ) < |α|)
    (hy : y = α * (m : ℝ)) (hy0 : y ≠ 0) : (86 / 100 : ℝ) < |y| := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_zero] at hy
    exact hy0 hy
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  rw [hy, abs_mul]
  nlinarith [abs_nonneg α]

/-- Universal full-Hamiltonian dynamic-range inflation theorem: for any `deltaV` with small route
cost `0 < deltaV (.lto, .llo) ≤ 86 / 100` (`0.86` Km/s), all remaining six routes having
`86 / 100 < |deltaV e|`, and penalty multiplier `86 / 100 < |α|`, restoring the two small-cost
routes (`(.lto, .llo)` and `(.lmo, .mars)`) strictly increases `dynamicRangeDb` of the full
penalty Hamiltonian coefficient set `mcnfHamiltonianCoeffSet (spaceNetwork deltaV) ... α`
(`P_1(z) + α P_2(x, z, s)`), independently of the unbundled `space.drawio.png` figure. -/
theorem dynamicRangeDb_mcnfHamiltonian_strict_increase
    (deltaV : SpaceDepot × SpaceDepot → ℝ) {α : ℝ}
    (hPosLto : 0 < deltaV (.lto, .llo)) (hLeLto : deltaV (.lto, .llo) ≤ 86 / 100)
    (hLarge : ∀ e ∈ spaceArcs, e ≠ (.lto, .llo) → e ≠ (.lmo, .mars) → 86 / 100 < |deltaV e|)
    (hα : (86 / 100 : ℝ) < |α|) :
    dynamicRangeDb
        (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
          table1SupplyDemand α) <
      dynamicRangeDb
        (mcnfHamiltonianCoeffSet (spaceNetwork deltaV) table1SupplyDemand α) := by
  have hEarthVal : mcnfQuboLinear (spaceNetwork (withoutSmallSpaceCosts deltaV)) table1SupplyDemand
      α (Sum.inr (Sum.inl (0, ⟨(.earth, .leo), by rw [spaceNetwork_arcs]; decide⟩))) =
      deltaV (.earth, .leo) := by
    rw [mcnfQuboLinear_vehicle]
    simp [spaceNetwork_arcCost, withoutSmallSpaceCosts]
  have hMemEarth : deltaV (.earth, .leo) ∈
      mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
        table1SupplyDemand α := by
    rw [← hEarthVal]
    exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
  have hEarthNe : deltaV (.earth, .leo) ≠ 0 := by
    have hgt := hLarge (.earth, .leo) (by decide) (by decide) (by decide)
    intro h0; rw [h0, abs_zero] at hgt; norm_num at hgt
  have hne₁ : ((mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
      table1SupplyDemand α).filter (· ≠ 0)).Nonempty :=
    ⟨deltaV (.earth, .leo), Finset.mem_filter.mpr ⟨hMemEarth, hEarthNe⟩⟩
  have hlt : dynamicRangeDb
      (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
        table1SupplyDemand α) <
      dynamicRangeDb (insert (deltaV (.lto, .llo))
        (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
          table1SupplyDemand α)) := by
    refine dynamicRangeDb_lt_of_abs_lt_min hne₁ hPosLto.ne' fun y hy hy0 ↦ ?_
    have hy86 : (86 / 100 : ℝ) < |y| := by
      rcases (mem_mcnfHamiltonianCoeffSet_iff _ _ _ _).mp hy with ⟨v, rfl⟩ | ⟨u, v, rfl⟩
      · rcases v with p | ⟨t, e⟩ | ⟨t, e⟩
        · obtain ⟨m, hm⟩ :=
            mcnfQuboLinear_flow_spaceNetwork_int_mul (withoutSmallSpaceCosts deltaV) α p
          exact abs_lt_of_eq_mul_int hα hm hy0
        · rw [mcnfQuboLinear_vehicle] at hy0 ⊢
          simp only [spaceNetwork_arcCost, withoutSmallSpaceCosts_def] at hy0 ⊢
          split_ifs at hy0 ⊢ with hsm
          · exact absurd rfl hy0
          · rw [not_or] at hsm
            exact hLarge e.1 (by simpa [spaceNetwork_arcs] using e.2) hsm.1 hsm.2
        · rw [mcnfQuboLinear_slack] at hy0
          exact absurd rfl hy0
      · obtain ⟨m, hm⟩ := mcnfQuboMatrix_spaceNetwork_int_mul (withoutSmallSpaceCosts deltaV) α u v
        exact abs_lt_of_eq_mul_int hα hm hy0
    rw [abs_of_pos hPosLto]
    exact hLeLto.trans_lt hy86
  have hsub : insert (deltaV (.lto, .llo))
      (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
        table1SupplyDemand α) ⊆
      mcnfHamiltonianCoeffSet (spaceNetwork deltaV) table1SupplyDemand α := by
    refine Finset.insert_subset ?_ ?_
    · have hlto : mcnfQuboLinear (spaceNetwork deltaV) table1SupplyDemand α
          (Sum.inr (Sum.inl (0, ⟨(.lto, .llo), by rw [spaceNetwork_arcs]; decide⟩))) =
          deltaV (.lto, .llo) := by
        rw [mcnfQuboLinear_vehicle]; rfl
      rw [← hlto]
      exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
    · rw [spaceNetwork_def, spaceNetwork_def]
      refine mcnfHamiltonianCoeffSet_mk_subset spaceArcs (withoutSmallSpaceCosts deltaV) deltaV
        (fun _ ↦ 1) spaceVehicleCap spaceLoadSize table1SupplyDemand α fun e _ ↦ ?_
      rw [withoutSmallSpaceCosts_def]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hne_ins : ((insert (deltaV (.lto, .llo))
      (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts deltaV))
        table1SupplyDemand α)).filter (· ≠ 0)).Nonempty :=
    hne₁.mono (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  exact hlt.trans_le (dynamicRangeDb_mono hsub hne_ins)

/-- Under `benchmarkDeltaV` and any penalty multiplier `86 / 100 < α` (in particular for every
ground-state penalty `6122 / 100 < α`), restoring the small-cost routes `(.lto, .llo)` and
`(.lmo, .mars)` strictly increases `dynamicRangeDb` of the full penalty Hamiltonian coefficient
set `mcnfHamiltonianCoeffSet (spaceNetwork benchmarkDeltaV) table1SupplyDemand α`. -/
theorem dynamicRangeDb_mcnfHamiltonian_benchmark_strict_increase {α : ℝ}
    (hα : (86 / 100 : ℝ) < α) :
    dynamicRangeDb
        (mcnfHamiltonianCoeffSet (spaceNetwork (withoutSmallSpaceCosts benchmarkDeltaV))
          table1SupplyDemand α) <
      dynamicRangeDb
        (mcnfHamiltonianCoeffSet (spaceNetwork benchmarkDeltaV) table1SupplyDemand α) := by
  refine dynamicRangeDb_mcnfHamiltonian_strict_increase benchmarkDeltaV
    (by norm_num) (by norm_num) (fun e he h1 h2 ↦ ?_) ?_
  · rw [mem_spaceArcs_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num
  · exact hα.trans_le (le_abs_self α)

/-! ### 6. Penalty-Hamiltonian Ground-State Synthesis on the Earth–Moon–Mars Network -/

/-- For every velocity-change profile `deltaV`, `(spaceNetwork deltaV, table1SupplyDemand)` is
integrally scaled (`W = 100`, `L_1 = 10`, `L_2 = 20`, and integer nodal supplies/demands). -/
theorem isIntegrallyScaled_spaceNetwork (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    IsIntegrallyScaled (spaceNetwork deltaV) table1SupplyDemand := by
  rw [isIntegrallyScaled_iff]
  refine ⟨⟨100, by norm_num [spaceNetwork_vehicleCap, spaceVehicleCap_def]⟩, fun k ↦ ?_,
    fun k t i ↦ ?_⟩
  · cases k <;> [exact ⟨10, by norm_num⟩; exact ⟨20, by norm_num⟩]
  · cases k
    · exact ⟨table1UnitMultiplicity .c1 t i * 10, by simp⟩
    · exact ⟨table1UnitMultiplicity .c2 t i * 20, by simp⟩

/-- Canonical integer capacity-slack schedule on `spaceArcs` for
`(diracDepartureFlow, improvedDepartureVehicles)`. -/
@[expose] def improvedCapacitySlack (t : Fin 6) (e : SpaceDepot × SpaceDepot) : ℤ :=
  100 * improvedDepartureVehicles t e -
    (10 * diracDepartureFlow .c1 t e + 20 * diracDepartureFlow .c2 t e)

theorem improvedCapacitySlack_def (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    improvedCapacitySlack t e =
      100 * improvedDepartureVehicles t e -
        (10 * diracDepartureFlow .c1 t e + 20 * diracDepartureFlow .c2 t e) := rfl

@[simp, grind =] theorem improvedCapacitySlack_apply (t : Fin 6) (e : SpaceDepot × SpaceDepot) :
    improvedCapacitySlack t e =
      100 * improvedDepartureVehicles t e -
        (10 * diracDepartureFlow .c1 t e + 20 * diracDepartureFlow .c2 t e) := rfl

/-- `improvedCapacitySlack` is nonnegative on every route in `spaceArcs` across all time steps. -/
theorem isNonnegSlack_improvedCapacitySlack : IsNonnegSlack spaceArcs improvedCapacitySlack := by
  rw [isNonnegSlack_iff]
  decide

/-- `(diracDepartureFlow, improvedDepartureVehicles, improvedCapacitySlack)` achieves zero
`mcnfConstraintPenalty` on `spaceNetwork deltaV` for every `deltaV`. -/
theorem mcnfConstraintPenalty_space_improved_eq_zero (deltaV : SpaceDepot × SpaceDepot → ℝ) :
    mcnfConstraintPenalty (spaceNetwork deltaV) table1SupplyDemand diracDepartureFlow
      improvedDepartureVehicles improvedCapacitySlack = 0 := by
  rw [mcnfConstraintPenalty_eq_zero_iff]
  refine ⟨(isMCNFFeasible_iff _ _ _ _).mp (isMCNFFeasible_improvedDeparture deltaV) |>.1,
    fun t e _ ↦ ?_⟩
  rw [arcCargoLoad_spaceNetwork, improvedCapacitySlack_apply]
  change _ = (improvedDepartureVehicles t e : ℝ) * 100
  push_cast; ring

/-- End-to-end ground-state optimality on the Earth–Moon–Mars network: for any nonnegative `deltaV`
satisfying `deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)` and any penalty
multiplier `objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α`, the 16-vehicle
schedule `(diracDepartureFlow, improvedDepartureVehicles, improvedCapacitySlack)` is a global
ground state of `mcnfHamiltonian`. -/
theorem isMCNFGroundState_space_improved (deltaV : SpaceDepot × SpaceDepot → ℝ) {α : ℝ}
    (hNonneg : ∀ e ∈ spaceArcs, 0 ≤ deltaV e)
    (hTri : deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo))
    (hα : objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α) :
    IsMCNFGroundState (spaceNetwork deltaV) table1SupplyDemand α diracDepartureFlow
      improvedDepartureVehicles improvedCapacitySlack :=
  (isMCNFGroundState_iff_isMCNFOptimal (isIntegrallyScaled_spaceNetwork deltaV) hNonneg
    (isMCNFFeasible_improvedDeparture deltaV) hα diracDepartureFlow
    improvedDepartureVehicles improvedCapacitySlack).mpr
    ⟨isMCNFOptimal_improvedDeparture deltaV hNonneg hTri, isNonnegSlack_improvedCapacitySlack,
      mcnfConstraintPenalty_space_improved_eq_zero deltaV⟩

/-- Whenever `0 < deltaV (.lto, .llo)`, route costs on `spaceArcs` are nonnegative, and
`objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α`, the 17-vehicle Dirac-3
schedule `(diracDepartureFlow, diracDepartureVehicles, slack)` is not a ground state of
`mcnfHamiltonian` for any slack assignment `slack`. -/
theorem not_isMCNFGroundState_space_diracDeparture (deltaV : SpaceDepot × SpaceDepot → ℝ) {α : ℝ}
    (slack : Fin 6 → SpaceDepot × SpaceDepot → ℤ)
    (hNonneg : ∀ e ∈ spaceArcs, 0 ≤ deltaV e) (hPos : 0 < deltaV (.lto, .llo))
    (hα : objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α)
    (hGS : IsMCNFGroundState (spaceNetwork deltaV) table1SupplyDemand α diracDepartureFlow
      diracDepartureVehicles slack) : False :=
  not_isMCNFOptimal_diracDeparture deltaV hPos
    (((isMCNFGroundState_iff_isMCNFOptimal (isIntegrallyScaled_spaceNetwork deltaV) hNonneg
      (isMCNFFeasible_improvedDeparture deltaV) hα diracDepartureFlow
      diracDepartureVehicles slack).mp hGS).1)

/-- Under `benchmarkDeltaV` and any penalty multiplier `6122 / 100 < α`,
`(diracDepartureFlow, improvedDepartureVehicles, improvedCapacitySlack)` is a global ground state
of `mcnfHamiltonian` with ground-state energy `6122 / 100` (`61.22` Km/s). -/
theorem isMCNFGroundState_benchmark_improved {α : ℝ} (hα : (6122 / 100 : ℝ) < α) :
    IsMCNFGroundState (spaceNetwork benchmarkDeltaV) table1SupplyDemand α diracDepartureFlow
      improvedDepartureVehicles improvedCapacitySlack ∧
    mcnfHamiltonian (spaceNetwork benchmarkDeltaV) table1SupplyDemand α diracDepartureFlow
      improvedDepartureVehicles improvedCapacitySlack = 6122 / 100 := by
  have hα' : objectiveCost (spaceNetwork benchmarkDeltaV) improvedDepartureVehicles < α := by
    rwa [objectiveCost_benchmark_improved]
  refine ⟨isMCNFGroundState_space_improved benchmarkDeltaV
    (fun _ he ↦ (benchmarkDeltaV_pos he).le) (by norm_num) hα', ?_⟩
  rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α
    (mcnfConstraintPenalty_space_improved_eq_zero benchmarkDeltaV),
    objectiveCost_benchmark_improved]

/-- Explicit binary multi-time-bin (`B = Fin 7`) continuous-simplex Dirac-3 quintic polynomial
encoding and global ground-state optimality of `(diracDepartureFlow, improvedDepartureVehicles,
improvedCapacitySlack)` on `spaceNetwork deltaV`: for any nonnegative `deltaV` satisfying
`deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)` and
`objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α`, there exists a simplex vector
`p` realizing the optimal energy `objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles` on
`scaledSimplex ((MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs × Fin 7) ⊕ Unit) R` and
minimizing `diracQuinticEnergy` over all natural photon-occupation simplex points. -/
theorem exists_scaledSimplex_space_improved_diracQuintic (deltaV : SpaceDepot × SpaceDepot → ℝ)
    {α : ℝ} (hNonneg : ∀ e ∈ spaceArcs, 0 ≤ deltaV e)
    (hTri : deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo))
    (hα : objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles < α) :
    let R : ℝ := ((Fintype.card (MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs) * 7 : ℕ) : ℝ)
    let w : Fin 7 → ℕ := fun b ↦ 2 ^ (b : ℕ)
    let coeffs := mcnfDiracQuintic (spaceNetwork deltaV) table1SupplyDemand α R
      (fun b ↦ (w b : ℝ))
    coeffs.IsFullySymmetric ∧
      ∃ p ∈ scaledSimplex ((MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs × Fin 7) ⊕ Unit) R,
        multiBinDecode (fun b ↦ (w b : ℝ)) (photonDecode p) =
            mcnfEncodeVec (spaceNetwork deltaV) diracDepartureFlow
              improvedDepartureVehicles improvedCapacitySlack ∧
          diracQuinticEnergy coeffs p =
            objectiveCost (spaceNetwork deltaV) improvedDepartureVehicles ∧
          ∀ (n : MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs × Fin 7 → ℕ),
            photonLift R n ∈
                scaledSimplex ((MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs × Fin 7) ⊕ Unit)
                  R →
              diracQuinticEnergy coeffs p ≤ diracQuinticEnergy coeffs (photonLift R n) := by
  dsimp only
  set R : ℝ := ((Fintype.card (MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs) * 7 : ℕ) : ℝ)
  have hcard : 0 < Fintype.card (MCNFVar SpaceDepot PayloadCommodity 6 spaceArcs) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inl (0, ⟨(.earth, .leo), by decide⟩))⟩
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.mul_pos hcard (by decide)
  have hFeas := isMCNFFeasible_improvedDeparture deltaV
  have hFlowB : ∀ k t, ∀ e ∈ spaceArcs, diracDepartureFlow k t e < (2 : ℤ) ^ 7 := by decide
  have hVehB : ∀ t, ∀ e ∈ spaceArcs, improvedDepartureVehicles t e < (2 : ℤ) ^ 7 := by decide
  have hSlackB : ∀ t, ∀ e ∈ spaceArcs, improvedCapacitySlack t e < (2 : ℤ) ^ 7 := by decide
  obtain ⟨p, hp, hdec, _⟩ := exists_scaledSimplex_binary_mcnf_encoding (spaceNetwork deltaV)
    table1SupplyDemand α hR le_rfl diracDepartureFlow improvedDepartureVehicles
    improvedCapacitySlack hFeas.2.2 isNonnegSlack_improvedCapacitySlack hFlowB hVehB hSlackB
  have hGS := isMCNFGroundState_diracQuintic_of_isMCNFOptimal
    (fun b : Fin 7 ↦ 2 ^ (b : ℕ)) (isIntegrallyScaled_spaceNetwork deltaV) hNonneg hFeas hα hR
    (isMCNFOptimal_improvedDeparture deltaV hNonneg hTri) isNonnegSlack_improvedCapacitySlack
    (mcnfConstraintPenalty_space_improved_eq_zero deltaV) hp (by simpa using hdec)
  exact ⟨isFullySymmetric_mcnfDiracQuintic _ _ _ _ _, p, hp, by simpa using hdec, hGS.1, hGS.2⟩


end Papers.arxiv_2501_05046
