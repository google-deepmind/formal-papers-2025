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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Time-Expanded Multi-Commodity Space Logistics Formulation

This module formalizes (under standard Lean axioms) the discrete-time, time-expanded
multi-commodity network flow (MCNF) formulation of space logistics mission planning from
*Quantum-Assisted Space Logistics Mission Planning* by Amiratabak Bahengam, Mohammad-Ali Miri,
R. Joseph Rupert, Wesley Dyk, and Hao Chen (`arXiv:2501.05046v1`).

A space logistics network `LogisticsNetwork N K` over depot type `N` and commodity type `K`
consists of a finite set of directed routes `arcs : Finset (N × N)`, per-vehicle traversal costs
`arcCost : N × N → ℝ`, discrete transit delays `transitTime : N × N → ℕ`, vehicle payload capacity
`vehicleCap : ℝ`, and commodity unit load sizes `loadSize : K → ℝ`. Over a finite horizon `Fin T`,
integer commodity flows `flow : K → Fin T → N × N → ℤ` and integer vehicle deployments
`vehicles : Fin T → N × N → ℤ` satisfy nodal flow conservation with transit delays, per-arc vehicle
capacity bounds, and nonnegativity while minimizing `objectiveCost`.

## Main declarations

- `Papers.arxiv_2501_05046.LogisticsNetwork`, `Papers.arxiv_2501_05046.objectiveCost`,
  `Papers.arxiv_2501_05046.arcCargoLoad`: network carrier, objective, and arc payload.
- `Papers.arxiv_2501_05046.outflowLoad`, `Papers.arxiv_2501_05046.delayedInflowLoad`,
  `Papers.arxiv_2501_05046.sum_filter_add_transitTime_eq`,
  `Papers.arxiv_2501_05046.delayedInflowLoad_eq_zero_of_lt`: nodal outflow and guarded
  transit-delayed inflow.
- `Papers.arxiv_2501_05046.IsFlowConserved`, `Papers.arxiv_2501_05046.IsCapacityFeasible`,
  `Papers.arxiv_2501_05046.IsNonnegSchedule`, `Papers.arxiv_2501_05046.IsMCNFFeasible`,
  `Papers.arxiv_2501_05046.IsMCNFOptimal`: MCNF constraints and optimality.
- `Papers.arxiv_2501_05046.sum_outflowLoad_sub_delayedInflowLoad`,
  `Papers.arxiv_2501_05046.IsMCNFFeasible.sum_supplyDemand_eq_inTransit`,
  `Papers.arxiv_2501_05046.IsMCNFFeasible.sum_supplyDemand_nonneg`,
  `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_of_sum_supplyDemand_neg`,
  `Papers.arxiv_2501_05046.IsMCNFFeasible.flow_eq_zero_of_sum_supplyDemand_eq_zero`:
  global horizon telescoping and boundary in-transit vanishing.
- `Papers.arxiv_2501_05046.minVehicles`,
  `Papers.arxiv_2501_05046.objectiveCost_minVehicles_lt`,
  `Papers.arxiv_2501_05046.not_isMCNFOptimal_of_excess_vehicles`,
  `Papers.arxiv_2501_05046.flow_eq_zero_of_vehicles_eq_zero`,
  `Papers.arxiv_2501_05046.zeroUnscheduledFlow`: ceiling vehicle schedule and post-processing.
- `Papers.arxiv_2501_05046.exists_isMCNFOptimal`,
  `Papers.arxiv_2501_05046.not_exists_isMCNFOptimal_of_arcCost_neg`: optimal-solution existence
  under nonnegative route costs and sharpness for negative route costs.
- `Papers.arxiv_2501_05046.DepotRole`, `Papers.arxiv_2501_05046.roleSign`,
  `Papers.arxiv_2501_05046.unitSupplyDemand`,
  `Papers.arxiv_2501_05046.multiUnitSupplyDemand`: nodal supply/demand rules.
- `Papers.arxiv_2501_05046.shiftVehiclesRight`, `Papers.arxiv_2501_05046.shiftVehiclesLeft`,
  `Papers.arxiv_2501_05046.arrivalInflowLoad`,
  `Papers.arxiv_2501_05046.cumulativeArrivalInventory`: arrival reindexing and inventory.

## Source correspondence

- **Nomenclature (`main.tex`, Section I, lines 36–53)**:
  `LogisticsNetwork` fields `arcs` ($E$), `arcCost` ($c_{ij}$), `transitTime` ($\Delta t_{ij}$),
  `vehicleCap` ($W$), `loadSize` ($L_k$), together with `flow` ($x_{ij}^{k,t}$), `vehicles`
  ($z_{ij}^t$), `d` ($d_{ki}^t$), and `objectiveCost` ($\mathcal{J}$).
- **MCNF equations (`main.tex`, Section III.A, lines 104–131)**:
  Equation (1) (`objectiveCost`), Equation (2) (`outflowLoad`, `delayedInflowLoad`,
  `IsFlowConserved`), Equation (3) (`arcCargoLoad`, `IsCapacityFeasible`), and Equation (4)
  (`IsNonnegSchedule`), combined in `IsMCNFFeasible` and `IsMCNFOptimal`.
- **Supply/demand rules (`main.tex`, lines 132–140 and Table 1)**:
  `DepotRole`, `roleSign`, `unitSupplyDemand`, and `multiUnitSupplyDemand`.
- **Post-processing, excess-vehicle suboptimality, and arrival-indexed inventory tables
  (`quantumresults.tex`, Section IV.B, line 24 and Tables 4–6)**:
  `minVehicles`, `not_isMCNFOptimal_of_excess_vehicles`, `flow_eq_zero_of_vehicles_eq_zero`,
  `zeroUnscheduledFlow`, `shiftVehiclesRight`, `shiftVehiclesLeft`, and
  `cumulativeArrivalInventory`.

## Formalization Notes

- **Arc restriction and initial-step boundary in Equation (2) (`main.tex`, line 122)**:
  Equation (2) writes nodal sums over all $j \in N$ and indexes delayed inflow at
  $t - \Delta t_{ji}$ without stating the boundary convention when $t < \Delta t_{ji}$. Here
  `outflowLoad` sums over $(i, j) \in E$ and `delayedInflowLoad` sums over $(j, i) \in E$ and
  departure indices $s \in \mathrm{Fin}\, T$ satisfying $s + \Delta t_{ji} = t$; steps with
  $t < \Delta t_{ji}$ contribute zero (`delayedInflowLoad_eq_zero_of_lt`), and steps with
  $\Delta t_{ji} \le t$ evaluate to $t - \Delta t_{ji}$ (`sum_filter_add_transitTime_eq`).
- **Unit-role formula versus multi-unit nodal table (`main.tex`, lines 133–140 vs. Table 1)**:
  Lines 133–140 specify $d_{ki}^t \in \{+L_k, -L_k, 0\}$ (`unitSupplyDemand`), whereas Table 1
  assigns integer multiples of $L_k$ (`multiUnitSupplyDemand`), related by
  `unitSupplyDemand_eq_multiUnitSupplyDemand`.
- **Finite-horizon supply-demand balance under positive transit delays (`main.tex`, Equation (2)
  vs. `quantumresults.tex`, Tables 4–6)**: Summing Equation (2) over `Fin T × N` leaves the
  boundary in-transit sum over departures $s$ with $s + \Delta t_{ij} \ge T$
  (`sum_outflowLoad_sub_delayedInflowLoad`). When horizon supply and demand balance to zero and
  $L_k > 0$, all flows with $s + \Delta t_{ij} \ge T$ vanish
  (`IsMCNFFeasible.flow_eq_zero_of_sum_supplyDemand_eq_zero`), explaining the one-step arrival
  reindexing (`shiftVehiclesRight`) in Tables 4–6.
-/

public section

namespace Papers.arxiv_2501_05046

/-! ### 1. Space Logistics Network Carrier -/

/-- Directed space-logistics network over depot type `N` and commodity type `K`, recording the
finite set of directed orbital routes together with per-vehicle route costs, discrete transit
delays, vehicle payload capacity, and per-unit commodity load sizes. -/
@[ext]
structure LogisticsNetwork (N K : Type*) where
  /-- Directed orbital routes `E` connecting depots (`(i, j) ∈ arcs`). -/
  arcs : Finset (N × N)
  /-- Cost `c_{ij}` per vehicle traversing route `(i, j)`. -/
  arcCost : N × N → ℝ
  /-- Time of flight `Δt_{ij}` (in discrete time steps) for traversing route `(i, j)`. -/
  transitTime : N × N → ℕ
  /-- Payload capacity `W` of each vehicle. -/
  vehicleCap : ℝ
  /-- Load size `L_k` per unit flow of commodity `k`. -/
  loadSize : K → ℝ

/-- Empty logistics network with no routes and zero parameters. -/
instance instInhabitedLogisticsNetwork {N K : Type*} :
    Inhabited (LogisticsNetwork N K) :=
  ⟨{ arcs := ∅, arcCost := 0, transitTime := 0, vehicleCap := 0, loadSize := 0 }⟩

/-! ### 2. Objective Function and Cargo Load -/

section Objective

variable {N K : Type*} {T : ℕ}

/-- Total transportation cost over `Fin T`, summing `arcCost e * vehicles t e` across `net.arcs`. -/
@[expose] def objectiveCost (net : LogisticsNetwork N K) (vehicles : Fin T → N × N → ℤ) : ℝ :=
  ∑ t : Fin T, ∑ e ∈ net.arcs, net.arcCost e * (vehicles t e : ℝ)

theorem objectiveCost_def (net : LogisticsNetwork N K) (vehicles : Fin T → N × N → ℤ) :
    objectiveCost net vehicles = ∑ t : Fin T, ∑ e ∈ net.arcs, net.arcCost e * (vehicles t e : ℝ) :=
  rfl

@[simp, grind =] theorem objectiveCost_apply (net : LogisticsNetwork N K)
    (vehicles : Fin T → N × N → ℤ) :
    objectiveCost net vehicles = ∑ t : Fin T, ∑ e ∈ net.arcs, net.arcCost e * (vehicles t e : ℝ) :=
  rfl

/-- `objectiveCost` depends only on vehicle counts along routes in `net.arcs`. -/
theorem objectiveCost_congr (net : LogisticsNetwork N K) {v₁ v₂ : Fin T → N × N → ℤ}
    (h : ∀ (t : Fin T), ∀ e ∈ net.arcs, v₁ t e = v₂ t e) :
    objectiveCost net v₁ = objectiveCost net v₂ := by
  rw [objectiveCost_apply net, objectiveCost_apply net]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e he ↦ by rw [h t e he]

/-- Deploying zero vehicles incurs zero total transportation cost. -/
theorem objectiveCost_zero (net : LogisticsNetwork N K) :
    objectiveCost net (0 : Fin T → N × N → ℤ) = 0 := by
  rw [objectiveCost_apply net]
  simp

/-- `objectiveCost` is additive in the integer vehicle schedule. -/
theorem objectiveCost_add (net : LogisticsNetwork N K) (v₁ v₂ : Fin T → N × N → ℤ) :
    objectiveCost net (v₁ + v₂) = objectiveCost net v₁ + objectiveCost net v₂ := by
  simp only [objectiveCost_apply net, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

/-- `objectiveCost` preserves differences of integer vehicle schedules. -/
theorem objectiveCost_sub (net : LogisticsNetwork N K) (v₁ v₂ : Fin T → N × N → ℤ) :
    objectiveCost net (v₁ - v₂) = objectiveCost net v₁ - objectiveCost net v₂ := by
  simp only [objectiveCost_apply net, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- `objectiveCost` is nonnegative when route costs and vehicle counts are nonnegative on
`net.arcs`. -/
theorem objectiveCost_nonneg (net : LogisticsNetwork N K) (vehicles : Fin T → N × N → ℤ)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hVeh : ∀ (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ vehicles t e) : 0 ≤ objectiveCost net vehicles := by
  rw [objectiveCost_apply net]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun e he ↦
    mul_nonneg (hCost e he) (Int.cast_nonneg (hVeh t e he))

/-- `objectiveCost` is monotone in vehicle counts on `net.arcs` under nonnegative route costs. -/
theorem objectiveCost_mono (net : LogisticsNetwork N K) {v₁ v₂ : Fin T → N × N → ℤ}
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hLe : ∀ (t : Fin T), ∀ e ∈ net.arcs, v₁ t e ≤ v₂ t e) :
    objectiveCost net v₁ ≤ objectiveCost net v₂ := by
  rw [objectiveCost_apply net, objectiveCost_apply net]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hLe t e he)) (hCost e he)

/-- `objectiveCost` increases strictly when `v₁ ≤ v₂` on `net.arcs` with nonnegative route costs
and `v₁ t₀ e₀ < v₂ t₀ e₀` on some positive-cost route `e₀ ∈ net.arcs`. -/
theorem objectiveCost_lt_of_lt (net : LogisticsNetwork N K) {v₁ v₂ : Fin T → N × N → ℤ}
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hLe : ∀ (t : Fin T), ∀ e ∈ net.arcs, v₁ t e ≤ v₂ t e) {t₀ : Fin T} {e₀ : N × N}
    (he₀ : e₀ ∈ net.arcs) (hPos : 0 < net.arcCost e₀) (hLt : v₁ t₀ e₀ < v₂ t₀ e₀) :
    objectiveCost net v₁ < objectiveCost net v₂ :=
  Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hLe t e he)) (hCost e he))
    ⟨t₀, Finset.mem_univ t₀, Finset.sum_lt_sum
      (fun e he ↦ mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hLe t₀ e he)) (hCost e he))
      ⟨e₀, he₀, mul_lt_mul_of_pos_left (Int.cast_lt.mpr hLt) hPos⟩⟩

end Objective

section CargoLoad

variable {N K : Type*} [Fintype K] {T : ℕ}

/-- Total cargo load carried across route `e` at time step `t`. -/
@[expose] def arcCargoLoad (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (t : Fin T) (e : N × N) : ℝ := ∑ k : K, (flow k t e : ℝ) * net.loadSize k

theorem arcCargoLoad_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (t : Fin T)
    (e : N × N) : arcCargoLoad net flow t e = ∑ k : K, (flow k t e : ℝ) * net.loadSize k := rfl

@[simp, grind =] theorem arcCargoLoad_apply (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (t : Fin T) (e : N × N) :
    arcCargoLoad net flow t e = ∑ k : K, (flow k t e : ℝ) * net.loadSize k := rfl

/-- `arcCargoLoad` is nonnegative when commodity load sizes and flows at `(t, e)` are
nonnegative. -/
theorem arcCargoLoad_nonneg (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (t : Fin T)
    (e : N × N) (hLoad : ∀ k : K, 0 ≤ net.loadSize k) (hFlow : ∀ k : K, 0 ≤ flow k t e) :
    0 ≤ arcCargoLoad net flow t e := by
  rw [arcCargoLoad_def net]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Int.cast_nonneg (hFlow k)) (hLoad k)

/-- Under positive commodity load sizes and nonnegative flows at `(t, e)`, `arcCargoLoad` vanishes
if and only if every commodity flow at `(t, e)` vanishes. -/
theorem arcCargoLoad_eq_zero_iff (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (t : Fin T) (e : N × N) (hLoad : ∀ k : K, 0 < net.loadSize k)
    (hFlow : ∀ k : K, 0 ≤ flow k t e) :
    arcCargoLoad net flow t e = 0 ↔ ∀ k : K, flow k t e = 0 := by
  rw [arcCargoLoad_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (Int.cast_nonneg (hFlow k)) (hLoad k).le]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ by simp [h k]⟩
  rcases mul_eq_zero.mp (h k (Finset.mem_univ k)) with hfk | hlk
  · exact Int.cast_eq_zero.mp hfk
  · exact absurd hlk (hLoad k).ne'

end CargoLoad

/-! ### 3. Outflow, Guarded Time-Delayed Inflow, and MCNF Constraints -/

section FlowConservation

variable {N K : Type*} {T : ℕ}

/-- When `t.1 < net.transitTime e`, the delayed-arrival sum along `e` is `0`. -/
theorem sum_filter_add_transitTime_eq_zero_of_lt (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (e : N × N) (h : t.1 < net.transitTime e) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
      (flow k s e : ℝ) * net.loadSize k) = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hmem : s.1 + net.transitTime e = t.1 := (Finset.mem_filter.mp hs).2
  omega

/-- Guarded evaluation of the transit-delayed arrival sum: when `net.transitTime e ≤ t.1`, the
unique `s : Fin T` with `s.1 + net.transitTime e = t.1` is `⟨t.1 - net.transitTime e, _⟩`. -/
theorem sum_filter_add_transitTime_eq (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (e : N × N) (h : net.transitTime e ≤ t.1) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
      (flow k s e : ℝ) * net.loadSize k) =
      (flow k ⟨t.1 - net.transitTime e, by omega⟩ e : ℝ) * net.loadSize k := by
  have hflt : Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1) =
      {⟨t.1 - net.transitTime e, by omega⟩} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hflt, Finset.sum_singleton]

section DecidableDepot

variable [DecidableEq N]

/-- Total load of commodity `k` departing depot `i` along outgoing routes `(i, j) ∈ net.arcs` at
step `t`. -/
@[expose] def outflowLoad (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (k : K)
    (t : Fin T) (i : N) : ℝ :=
  ∑ e ∈ net.arcs.filter (fun e ↦ e.1 = i), (flow k t e : ℝ) * net.loadSize k

theorem outflowLoad_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (k : K)
    (t : Fin T) (i : N) : outflowLoad net flow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.1 = i), (flow k t e : ℝ) * net.loadSize k := rfl

@[simp, grind =] theorem outflowLoad_apply (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) : outflowLoad net flow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.1 = i), (flow k t e : ℝ) * net.loadSize k := rfl

/-- Total load of commodity `k` arriving at depot `i` at step `t` along incoming routes
`(j, i) ∈ net.arcs`, summed over departure steps `s : Fin T` with `s.1 + net.transitTime e = t.1`.
-/
@[expose] def delayedInflowLoad (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (k : K)
    (t : Fin T) (i : N) : ℝ :=
  ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i),
    ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
      (flow k s e : ℝ) * net.loadSize k

theorem delayedInflowLoad_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (k : K)
    (t : Fin T) (i : N) : delayedInflowLoad net flow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i),
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
          (flow k s e : ℝ) * net.loadSize k := rfl

@[simp, grind =] theorem delayedInflowLoad_apply (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) : delayedInflowLoad net flow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i),
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
          (flow k s e : ℝ) * net.loadSize k := rfl

/-- When `t.1` is strictly smaller than the transit time of every route into `i`,
`delayedInflowLoad` vanishes. -/
theorem delayedInflowLoad_eq_zero_of_lt (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (i : N) (h : ∀ e ∈ net.arcs, e.2 = i → t.1 < net.transitTime e) :
    delayedInflowLoad net flow k t i = 0 :=
  Finset.sum_eq_zero fun e he ↦ sum_filter_add_transitTime_eq_zero_of_lt net flow k t e
    (h e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)

/-- Under uniform transit delay `d ≤ t.1` on routes into `i`, `delayedInflowLoad` evaluates to the
incoming sum at departure step `t.1 - d`. -/
theorem delayedInflowLoad_eq_of_transitTime_eq (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) {d : ℕ}
    (hTransit : ∀ e ∈ net.arcs, e.2 = i → net.transitTime e = d) (hd : d ≤ t.1) :
    delayedInflowLoad net flow k t i = ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i),
      (flow k ⟨t.1 - d, by omega⟩ e : ℝ) * net.loadSize k := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hde := hTransit e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  rw [sum_filter_add_transitTime_eq net flow k t e (hde ▸ hd)]; simp [hde]

/-- Nodal flow conservation across all commodities, time steps, and depots. -/
@[expose] def IsFlowConserved (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) : Prop :=
  ∀ (k : K) (t : Fin T) (i : N), outflowLoad net flow k t i - delayedInflowLoad net flow k t i =
    d k t i

theorem isFlowConserved_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) : IsFlowConserved net d flow = ∀ (k : K) (t : Fin T) (i : N),
      outflowLoad net flow k t i - delayedInflowLoad net flow k t i = d k t i := rfl

@[grind =] theorem isFlowConserved_iff (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) : IsFlowConserved net d flow ↔ ∀ (k : K) (t : Fin T) (i : N),
      outflowLoad net flow k t i - delayedInflowLoad net flow k t i = d k t i := Iff.rfl

/-- Flow conservation transfers across flows that coincide on `net.arcs`. -/
theorem IsFlowConserved.congr_arcs {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow₁ flow₂ : K → Fin T → N × N → ℤ} (h₁ : IsFlowConserved net d flow₁)
    (hEq : ∀ (k : K) (t : Fin T), ∀ e ∈ net.arcs, flow₁ k t e = flow₂ k t e) :
    IsFlowConserved net d flow₂ := by
  intro k t i
  have hout : outflowLoad net flow₂ k t i = outflowLoad net flow₁ k t i :=
    Finset.sum_congr rfl fun e he ↦ by rw [hEq k t e (Finset.mem_filter.mp he).1]
  have hin : delayedInflowLoad net flow₂ k t i = delayedInflowLoad net flow₁ k t i :=
    Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [hEq k s e (Finset.mem_filter.mp he).1]
  rw [hout, hin, h₁ k t i]

end DecidableDepot

end FlowConservation

section ConstraintsAndOptimality

variable {N K : Type*} {T : ℕ}

section Capacity

variable [Fintype K]

/-- Per-arc vehicle capacity constraint along `net.arcs`. -/
@[expose] def IsCapacityFeasible (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles : Fin T → N × N → ℤ) : Prop :=
  ∀ (t : Fin T), ∀ e ∈ net.arcs, arcCargoLoad net flow t e ≤ (vehicles t e : ℝ) * net.vehicleCap

theorem isCapacityFeasible_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles : Fin T → N × N → ℤ) : IsCapacityFeasible net flow vehicles = ∀ (t : Fin T),
      ∀ e ∈ net.arcs, arcCargoLoad net flow t e ≤ (vehicles t e : ℝ) * net.vehicleCap := rfl

@[grind =] theorem isCapacityFeasible_iff (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsCapacityFeasible net flow vehicles ↔ ∀ (t : Fin T), ∀ e ∈ net.arcs,
      arcCargoLoad net flow t e ≤ (vehicles t e : ℝ) * net.vehicleCap := Iff.rfl

/-- Increasing vehicle counts on `net.arcs` preserves capacity feasibility when `0 ≤ vehicleCap`. -/
theorem IsCapacityFeasible.mono_vehicles {net : LogisticsNetwork N K} {flow : K → Fin T → N × N → ℤ}
    {v₁ v₂ : Fin T → N × N → ℤ} (hCap : IsCapacityFeasible net flow v₁) (hW : 0 ≤ net.vehicleCap)
    (hLe : ∀ (t : Fin T), ∀ e ∈ net.arcs, v₁ t e ≤ v₂ t e) : IsCapacityFeasible net flow v₂ :=
  fun t e he ↦ (hCap t e he).trans (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hLe t e he)) hW)

end Capacity

/-- Nonnegativity constraint on integer commodity flows and vehicle counts along `net.arcs`. -/
@[expose] def IsNonnegSchedule (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles : Fin T → N × N → ℤ) : Prop :=
  (∀ (k : K) (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ flow k t e) ∧
    (∀ (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ vehicles t e)

theorem isNonnegSchedule_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles : Fin T → N × N → ℤ) : IsNonnegSchedule net flow vehicles =
      ((∀ (k : K) (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ flow k t e) ∧
        (∀ (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ vehicles t e)) := rfl

@[grind =] theorem isNonnegSchedule_iff (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsNonnegSchedule net flow vehicles ↔
      (∀ (k : K) (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ flow k t e) ∧
        (∀ (t : Fin T), ∀ e ∈ net.arcs, 0 ≤ vehicles t e) := Iff.rfl

section FullMCNF

variable [DecidableEq N] [Fintype K]

/-- Full feasibility predicate for the time-expanded MCNF problem. -/
@[expose] def IsMCNFFeasible (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) : Prop :=
  IsFlowConserved net d flow ∧ IsCapacityFeasible net flow vehicles ∧
    IsNonnegSchedule net flow vehicles

theorem isMCNFFeasible_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsMCNFFeasible net d flow vehicles = (IsFlowConserved net d flow ∧
      IsCapacityFeasible net flow vehicles ∧ IsNonnegSchedule net flow vehicles) := rfl

@[grind =] theorem isMCNFFeasible_iff (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsMCNFFeasible net d flow vehicles ↔ IsFlowConserved net d flow ∧
      IsCapacityFeasible net flow vehicles ∧ IsNonnegSchedule net flow vehicles := Iff.rfl

/-- The zero schedule is MCNF-feasible for zero supply/demand. -/
theorem IsMCNFFeasible.zero (net : LogisticsNetwork N K) : IsMCNFFeasible net
    (0 : K → Fin T → N → ℝ) (0 : K → Fin T → N × N → ℤ) (0 : Fin T → N × N → ℤ) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩⟩

/-- Global optimality predicate for the time-expanded MCNF problem. -/
@[expose] def IsMCNFOptimal (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) : Prop :=
  IsMCNFFeasible net d flow vehicles ∧ ∀ flow' vehicles',
    IsMCNFFeasible net d flow' vehicles' → objectiveCost net vehicles ≤ objectiveCost net vehicles'

theorem isMCNFOptimal_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsMCNFOptimal net d flow vehicles = (IsMCNFFeasible net d flow vehicles ∧ ∀ flow' vehicles',
      IsMCNFFeasible net d flow' vehicles' →
        objectiveCost net vehicles ≤ objectiveCost net vehicles') := rfl

@[grind =] theorem isMCNFOptimal_iff (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ) :
    IsMCNFOptimal net d flow vehicles ↔ IsMCNFFeasible net d flow vehicles ∧ ∀ flow' vehicles',
      IsMCNFFeasible net d flow' vehicles' →
        objectiveCost net vehicles ≤ objectiveCost net vehicles' := Iff.rfl

/-- Any two MCNF-optimal schedules achieve equal `objectiveCost`. -/
theorem IsMCNFOptimal.objectiveCost_eq {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {f₁ f₂ : K → Fin T → N × N → ℤ} {v₁ v₂ : Fin T → N × N → ℤ}
    (h₁ : IsMCNFOptimal net d f₁ v₁) (h₂ : IsMCNFOptimal net d f₂ v₂) :
    objectiveCost net v₁ = objectiveCost net v₂ :=
  le_antisymm (h₁.2 f₂ v₂ h₂.1) (h₂.2 f₁ v₁ h₁.1)

end FullMCNF

end ConstraintsAndOptimality

/-! ### 4. Global Horizon Balance, In-Transit Tail Identity, and Final-Step Vanishing -/

section HorizonBalance

variable {N K : Type*} [Fintype N] [DecidableEq N] {T : ℕ}

private lemma sum_depots_outflowLoad (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) :
    ∑ i : N, outflowLoad net flow k t i = ∑ e ∈ net.arcs, (flow k t e : ℝ) * net.loadSize k := by
  simp only [outflowLoad_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun e _ ↦ Finset.mem_univ e.1) _

private lemma sum_depots_delayedInflowLoad (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) :
    ∑ i : N, delayedInflowLoad net flow k t i = ∑ e ∈ net.arcs,
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t.1),
        (flow k s e : ℝ) * net.loadSize k := by
  simp only [delayedInflowLoad_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun e _ ↦ Finset.mem_univ e.2) _

private lemma sum_horizon_arriving_eq_filter_lt (d : ℕ) (g : Fin T → ℝ) :
    (∑ t : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + d = t.1), g s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + d < T), g s := by
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hlt : s.1 + d < T
  · simp only [hlt, ↓reduceIte]
    have huniq : (∑ x : Fin T, if s.1 + d = x.1 then g s else 0) =
        ∑ x ∈ ({⟨s.1 + d, hlt⟩} : Finset (Fin T)), g s := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp [Fin.ext_iff, eq_comm]
    rw [huniq, Finset.sum_singleton]
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : s.1 + d ≠ x.1 := by omega
    simp [hne]

/-- Exact finite-horizon telescoping identity: summing nodal outflow minus transit-delayed inflow
over `Fin T × N` cancels every flow arriving before `T` and leaves the boundary load still in
transit at step `T` (`T ≤ s.1 + net.transitTime e`). -/
theorem sum_outflowLoad_sub_delayedInflowLoad (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (k : K) :
    ∑ t : Fin T, ∑ i : N, (outflowLoad net flow k t i - delayedInflowLoad net flow k t i) =
      ∑ e ∈ net.arcs, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ T ≤ s.1 + net.transitTime e),
        (flow k s e : ℝ) * net.loadSize k := by
  simp_rw [Finset.sum_sub_distrib, sum_depots_outflowLoad, sum_depots_delayedInflowLoad]
  rw [Finset.sum_comm (s := Finset.univ) (t := net.arcs),
    Finset.sum_comm (s := Finset.univ) (t := net.arcs), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum_horizon_arriving_eq_filter_lt (net.transitTime e)]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
    (fun s : Fin T ↦ T ≤ s.1 + net.transitTime e)
    (fun s : Fin T ↦ (flow k s e : ℝ) * net.loadSize k)
  have hnot : Finset.univ.filter (fun s : Fin T ↦ ¬ T ≤ s.1 + net.transitTime e) =
      Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e < T) := by ext s; simp [not_le]
  rw [hnot] at hpart; linarith

/-- Under nodal flow conservation, total supply/demand of commodity `k` across `Fin T × N` equals
the boundary load still in transit at step `T`. -/
theorem IsFlowConserved.sum_supplyDemand_eq_inTransit {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {flow : K → Fin T → N × N → ℤ} (h : IsFlowConserved net d flow)
    (k : K) : ∑ t : Fin T, ∑ i : N, d k t i =
      ∑ e ∈ net.arcs, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ T ≤ s.1 + net.transitTime e),
        (flow k s e : ℝ) * net.loadSize k := by
  simp_rw [← h k _ _]; exact sum_outflowLoad_sub_delayedInflowLoad net flow k

section FeasibleHorizonBalance

variable [Fintype K]

/-- For any MCNF-feasible schedule, the global sum of `d k t i` over `Fin T × N` equals the load
of commodity `k` still in transit at step `T`. -/
theorem IsMCNFFeasible.sum_supplyDemand_eq_inTransit {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) (k : K) : ∑ t : Fin T, ∑ i : N, d k t i =
      ∑ e ∈ net.arcs, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ T ≤ s.1 + net.transitTime e),
        (flow k s e : ℝ) * net.loadSize k :=
  h.1.sum_supplyDemand_eq_inTransit k

/-- For any MCNF-feasible schedule and commodity `k` with `0 ≤ net.loadSize k`, total supply plus
demand summed over `Fin T × N` is nonnegative. -/
theorem IsMCNFFeasible.sum_supplyDemand_nonneg {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) {k : K} (hk : 0 ≤ net.loadSize k) :
    0 ≤ ∑ t : Fin T, ∑ i : N, d k t i := by
  rw [h.sum_supplyDemand_eq_inTransit k]
  exact Finset.sum_nonneg fun e he ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (Int.cast_nonneg (h.2.2.1 k s e he)) hk

/-- No MCNF-feasible schedule exists when a commodity with `0 ≤ net.loadSize k` has strictly
negative total supply-demand sum across `Fin T × N`. -/
theorem not_exists_isMCNFFeasible_of_sum_supplyDemand_neg (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) {k : K} (hk : 0 ≤ net.loadSize k)
    (hd : ∑ t : Fin T, ∑ i : N, d k t i < 0) :
    ¬ ∃ flow vehicles, IsMCNFFeasible net d flow vehicles := by
  rintro ⟨flow, vehicles, hFeas⟩; linarith [hFeas.sum_supplyDemand_nonneg hk]

/-- When total horizon supply and demand balance to `0` and `0 < net.loadSize k`, every
MCNF-feasible schedule has `flow k s e = 0` on all `e ∈ net.arcs` and `s` with
`T ≤ s.1 + net.transitTime e`. -/
theorem IsMCNFFeasible.flow_eq_zero_of_sum_supplyDemand_eq_zero {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) {k : K} (hk : 0 < net.loadSize k)
    (hd : ∑ t : Fin T, ∑ i : N, d k t i = 0) {e : N × N} (he : e ∈ net.arcs) {s : Fin T}
    (hs : T ≤ s.1 + net.transitTime e) : flow k s e = 0 := by
  have hsum := h.sum_supplyDemand_eq_inTransit k; rw [hd] at hsum
  have hOuter := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' ↦ Finset.sum_nonneg fun s' _ ↦
    mul_nonneg (Int.cast_nonneg (h.2.2.1 k s' e' he')) hk.le).mp hsum.symm e he
  have hInner := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
    mul_nonneg (Int.cast_nonneg (h.2.2.1 k s' e he)) hk.le).mp
    hOuter s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  rcases mul_eq_zero.mp hInner with hfk | hlk
  · exact Int.cast_eq_zero.mp hfk
  · exact absurd hlk hk.ne'

/-- On `Fin (T + 1)`, any route `e ∈ net.arcs` with `1 ≤ net.transitTime e` carries zero flow at
`Fin.last T` whenever horizon supply and demand balance and `0 < net.loadSize k`. -/
theorem IsMCNFFeasible.flow_last_eq_zero_of_sum_supplyDemand_eq_zero {T : ℕ}
    {net : LogisticsNetwork N K} {d : K → Fin (T + 1) → N → ℝ}
    {flow : K → Fin (T + 1) → N × N → ℤ} {vehicles : Fin (T + 1) → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) {k : K} (hk : 0 < net.loadSize k)
    (hd : ∑ t : Fin (T + 1), ∑ i : N, d k t i = 0) {e : N × N} (he : e ∈ net.arcs)
    (ht : 1 ≤ net.transitTime e) : flow k (Fin.last T) e = 0 :=
  h.flow_eq_zero_of_sum_supplyDemand_eq_zero hk hd he (by simp; omega)

end FeasibleHorizonBalance

end HorizonBalance

/-! ### 5. Ceiling Vehicle Schedule, Excess-Vehicle Suboptimality, and Post-Processing -/

section MinVehiclesAndPostProcessing

variable {N K : Type*} [Fintype K] {T : ℕ}

/-- Pointwise minimal nonnegative integer vehicle count carrying `arcCargoLoad net flow t e` under
payload capacity `net.vehicleCap`. -/
@[expose] noncomputable def minVehicles (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (t : Fin T) (e : N × N) : ℤ :=
  max 0 ⌈arcCargoLoad net flow t e / net.vehicleCap⌉

theorem minVehicles_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (t : Fin T)
    (e : N × N) : minVehicles net flow t e = max 0 ⌈arcCargoLoad net flow t e / net.vehicleCap⌉ :=
  rfl

@[simp, grind =] theorem minVehicles_apply (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (t : Fin T) (e : N × N) :
    minVehicles net flow t e = max 0 ⌈arcCargoLoad net flow t e / net.vehicleCap⌉ := rfl

/-- `minVehicles` is always nonnegative. -/
theorem minVehicles_nonneg (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ) (t : Fin T)
    (e : N × N) : 0 ≤ minVehicles net flow t e := by
  rw [minVehicles_def net]
  exact le_max_left 0 _

/-- When `0 ≤ arcCargoLoad` and `0 ≤ vehicleCap`, `minVehicles` equals the integer ceiling. -/
theorem minVehicles_eq_ceil_of_nonneg (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (t : Fin T) (e : N × N) (hCargo : 0 ≤ arcCargoLoad net flow t e) (hW : 0 ≤ net.vehicleCap) :
    minVehicles net flow t e = ⌈arcCargoLoad net flow t e / net.vehicleCap⌉ := by
  rw [minVehicles_def net]
  exact max_eq_right (Int.ceil_nonneg (div_nonneg hCargo hW))

/-- For `0 < net.vehicleCap`, `minVehicles net flow` is capacity-feasible for any `flow`. -/
theorem isCapacityFeasible_minVehicles (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (hW : 0 < net.vehicleCap) : IsCapacityFeasible net flow (minVehicles net flow) := by
  intro t e _; rw [minVehicles_def net]
  exact (div_le_iff₀ hW).mp ((Int.le_ceil _).trans (Int.cast_le.mpr (le_max_right 0 _)))

/-- Pointwise minimality of `minVehicles` among capacity-feasible nonnegative schedules when
`0 < net.vehicleCap`. -/
theorem minVehicles_le_of_isCapacityFeasible {net : LogisticsNetwork N K}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (hCap : IsCapacityFeasible net flow vehicles) (hNonneg : IsNonnegSchedule net flow vehicles)
    (hW : 0 < net.vehicleCap) : ∀ (t : Fin T), ∀ e ∈ net.arcs,
      minVehicles net flow t e ≤ vehicles t e := fun t e he ↦
  max_le (hNonneg.2 t e he) (Int.ceil_le.mpr ((div_le_iff₀ hW).mpr (hCap t e he)))

/-- Replacing any capacity-feasible nonnegative schedule by `minVehicles net flow` does not
increase `objectiveCost` when `0 < net.vehicleCap` and route costs are nonnegative. -/
theorem objectiveCost_minVehicles_le {net : LogisticsNetwork N K} {flow : K → Fin T → N × N → ℤ}
    {vehicles : Fin T → N × N → ℤ} (hCap : IsCapacityFeasible net flow vehicles)
    (hNonneg : IsNonnegSchedule net flow vehicles) (hW : 0 < net.vehicleCap)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e) :
    objectiveCost net (minVehicles net flow) ≤ objectiveCost net vehicles :=
  objectiveCost_mono net hCost (minVehicles_le_of_isCapacityFeasible hCap hNonneg hW)

/-- Deploying strictly more vehicles than `minVehicles net flow` on a positive-cost route in
`net.arcs` strictly increases `objectiveCost`. -/
theorem objectiveCost_minVehicles_lt {net : LogisticsNetwork N K} {flow : K → Fin T → N × N → ℤ}
    {vehicles : Fin T → N × N → ℤ} (hCap : IsCapacityFeasible net flow vehicles)
    (hNonneg : IsNonnegSchedule net flow vehicles) (hW : 0 < net.vehicleCap)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e) {t₀ : Fin T} {e₀ : N × N} (he₀ : e₀ ∈ net.arcs)
    (hPos : 0 < net.arcCost e₀) (hExcess : minVehicles net flow t₀ e₀ < vehicles t₀ e₀) :
    objectiveCost net (minVehicles net flow) < objectiveCost net vehicles :=
  objectiveCost_lt_of_lt net hCost (minVehicles_le_of_isCapacityFeasible hCap hNonneg hW)
    he₀ hPos hExcess

section WithDecidableDepot

variable [DecidableEq N]

/-- Replacing `vehicles` by `minVehicles net flow` preserves MCNF feasibility when
`0 < net.vehicleCap`. -/
theorem IsMCNFFeasible.minVehicles {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) (hW : 0 < net.vehicleCap) :
    IsMCNFFeasible net d flow (Papers.arxiv_2501_05046.minVehicles net flow) :=
  ⟨h.1, isCapacityFeasible_minVehicles net flow hW,
    ⟨h.2.2.1, fun t e _ ↦ minVehicles_nonneg net flow t e⟩⟩

/-- Pointwise bound `minVehicles net flow t e ≤ vehicles t e` for MCNF-feasible schedules when
`0 < net.vehicleCap`. -/
theorem IsMCNFFeasible.minVehicles_le {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) (hW : 0 < net.vehicleCap) :
    ∀ (t : Fin T), ∀ e ∈ net.arcs,
      Papers.arxiv_2501_05046.minVehicles net flow t e ≤ vehicles t e :=
  minVehicles_le_of_isCapacityFeasible h.2.1 h.2.2 hW

/-- Strict excess-vehicle suboptimality: under `0 < net.vehicleCap` and nonnegative route costs,
no schedule with `minVehicles net flow t₀ e₀ < vehicles t₀ e₀` on a positive-cost route
`e₀ ∈ net.arcs` can be MCNF-optimal. -/
theorem not_isMCNFOptimal_of_excess_vehicles {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ} (hW : 0 < net.vehicleCap)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e) {t₀ : Fin T} {e₀ : N × N} (he₀ : e₀ ∈ net.arcs)
    (hPos : 0 < net.arcCost e₀) (hExcess : minVehicles net flow t₀ e₀ < vehicles t₀ e₀) :
    ¬ IsMCNFOptimal net d flow vehicles := by
  intro hOpt
  have hLe := hOpt.2 flow (minVehicles net flow) (hOpt.1.minVehicles hW)
  linarith [objectiveCost_minVehicles_lt hOpt.1.2.1 hOpt.1.2.2 hW hCost he₀ hPos hExcess]

end WithDecidableDepot

/-- Zero-vehicle flow vanishing: in any capacity-feasible nonnegative schedule with strictly
positive load sizes, `vehicles t e = 0` on `e ∈ net.arcs` forces `flow k t e = 0` for all `k`. -/
theorem flow_eq_zero_of_vehicles_eq_zero {net : LogisticsNetwork N K}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (hCap : IsCapacityFeasible net flow vehicles) (hNonneg : IsNonnegSchedule net flow vehicles)
    (hLoad : ∀ k : K, 0 < net.loadSize k) {t : Fin T} {e : N × N} (he : e ∈ net.arcs)
    (hZero : vehicles t e = 0) (k : K) : flow k t e = 0 := by
  have hle : arcCargoLoad net flow t e ≤ 0 := by
    have h1 := hCap t e he; rw [hZero, Int.cast_zero, zero_mul] at h1; exact h1
  have hge := arcCargoLoad_nonneg net flow t e (fun k' ↦ (hLoad k').le)
    (fun k' ↦ hNonneg.1 k' t e he)
  exact (arcCargoLoad_eq_zero_iff net flow t e hLoad
    (fun k' ↦ hNonneg.1 k' t e he)).mp (le_antisymm hle hge) k

/-- Post-processing filter setting commodity flows to `0` wherever `vehicles t e = 0`. -/
@[expose] def zeroUnscheduledFlow {N K : Type*} {T : ℕ} (vehicles : Fin T → N × N → ℤ)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (e : N × N) : ℤ :=
  if vehicles t e = 0 then 0 else flow k t e

theorem zeroUnscheduledFlow_def {N K : Type*} {T : ℕ} (vehicles : Fin T → N × N → ℤ)
    (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (e : N × N) :
    zeroUnscheduledFlow vehicles flow k t e = if vehicles t e = 0 then 0 else flow k t e := rfl

@[simp, grind =] theorem zeroUnscheduledFlow_apply {N K : Type*} {T : ℕ}
    (vehicles : Fin T → N × N → ℤ) (flow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T)
    (e : N × N) :
    zeroUnscheduledFlow vehicles flow k t e = if vehicles t e = 0 then 0 else flow k t e := rfl

/-- `zeroUnscheduledFlow` is idempotent for a fixed vehicle schedule. -/
theorem zeroUnscheduledFlow_idem {N K : Type*} {T : ℕ} (vehicles : Fin T → N × N → ℤ)
    (flow : K → Fin T → N × N → ℤ) :
    zeroUnscheduledFlow vehicles (zeroUnscheduledFlow vehicles flow) =
      zeroUnscheduledFlow vehicles flow := by
  ext k t e; by_cases h : vehicles t e = 0 <;> simp [h]

/-- `zeroUnscheduledFlow` repairs capacity violations on unscheduled arcs whenever `flow` satisfies
the capacity bound wherever `vehicles t e ≠ 0`. -/
theorem isCapacityFeasible_zeroUnscheduledFlow (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles : Fin T → N × N → ℤ)
    (hSched : ∀ (t : Fin T), ∀ e ∈ net.arcs, vehicles t e ≠ 0 →
      arcCargoLoad net flow t e ≤ (vehicles t e : ℝ) * net.vehicleCap) :
    IsCapacityFeasible net (zeroUnscheduledFlow vehicles flow) vehicles := by
  intro t e he; by_cases hz : vehicles t e = 0
  · simp [hz]
  · have hcargo : arcCargoLoad net (zeroUnscheduledFlow vehicles flow) t e =
        arcCargoLoad net flow t e := by simp [hz]
    rw [hcargo]; exact hSched t e he hz

/-- On any capacity-feasible nonnegative schedule with positive commodity load sizes,
`zeroUnscheduledFlow vehicles flow` coincides with `flow` on all routes in `net.arcs`. -/
theorem zeroUnscheduledFlow_eq_of_isCapacityFeasible {net : LogisticsNetwork N K}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (hCap : IsCapacityFeasible net flow vehicles) (hNonneg : IsNonnegSchedule net flow vehicles)
    (hLoad : ∀ k : K, 0 < net.loadSize k) (k : K) (t : Fin T) {e : N × N} (he : e ∈ net.arcs) :
    zeroUnscheduledFlow vehicles flow k t e = flow k t e := by
  by_cases hz : vehicles t e = 0
  · simp [hz, flow_eq_zero_of_vehicles_eq_zero hCap hNonneg hLoad he hz k]
  · simp [hz]

/-- Zeroing unscheduled flows preserves `objectiveCost net (minVehicles net ...)` on any
capacity-feasible nonnegative schedule with positive load sizes. -/
theorem objectiveCost_minVehicles_zeroUnscheduledFlow_eq {net : LogisticsNetwork N K}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (hCap : IsCapacityFeasible net flow vehicles) (hNonneg : IsNonnegSchedule net flow vehicles)
    (hLoad : ∀ k : K, 0 < net.loadSize k) :
    objectiveCost net (minVehicles net (zeroUnscheduledFlow vehicles flow)) =
      objectiveCost net (minVehicles net flow) := by
  refine objectiveCost_congr net fun t e he ↦ ?_
  have hcargo : arcCargoLoad net (zeroUnscheduledFlow vehicles flow) t e =
      arcCargoLoad net flow t e := Finset.sum_congr rfl fun k _ ↦ by
    rw [zeroUnscheduledFlow_eq_of_isCapacityFeasible hCap hNonneg hLoad k t he]
  rw [minVehicles_def, minVehicles_def, hcargo]

/-- On a network with positive load sizes, `zeroUnscheduledFlow` preserves MCNF feasibility while
leaving `vehicles` (and `objectiveCost net vehicles`) unchanged. -/
theorem IsMCNFFeasible.zeroUnscheduledFlow [DecidableEq N] {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (h : IsMCNFFeasible net d flow vehicles) (hLoad : ∀ k : K, 0 < net.loadSize k) :
    IsMCNFFeasible net d (Papers.arxiv_2501_05046.zeroUnscheduledFlow vehicles flow) vehicles :=
  ⟨h.1.congr_arcs fun k t _ he ↦
      (zeroUnscheduledFlow_eq_of_isCapacityFeasible h.2.1 h.2.2 hLoad k t he).symm,
    isCapacityFeasible_zeroUnscheduledFlow net flow vehicles fun t e he _ ↦ h.2.1 t e he,
    ⟨fun k t e he ↦ by by_cases hz : vehicles t e = 0 <;> simp [hz, h.2.2.1 k t e he], h.2.2.2⟩⟩

end MinVehiclesAndPostProcessing

/-! ### 6. Unconditional Optimal-Solution Existence and Negative-Cost Sharpness -/

section OptimalExistence

variable {N K : Type*} [DecidableEq N] [Fintype K] {T : ℕ}

/-- Unconditional existence of an MCNF-optimal schedule: for any logistics network with nonnegative
real route costs on `net.arcs` and any supply/demand profile `d` admitting a feasible schedule,
a globally optimal schedule exists. -/
theorem exists_isMCNFOptimal (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas : ∃ flow₀ vehicles₀, IsMCNFFeasible net d flow₀ vehicles₀) :
    ∃ flow vehicles, IsMCNFOptimal net d flow vehicles := by
  classical
  rcases hFeas with ⟨flow₀, vehicles₀, hFeas₀⟩
  set B : ℝ := objectiveCost net vehicles₀
  set posArcs : Finset (N × N) := net.arcs.filter (fun e ↦ 0 < net.arcCost e)
  have hObj_posArcs : ∀ v : Fin T → N × N → ℤ,
      objectiveCost net v = ∑ t : Fin T, ∑ e ∈ posArcs, net.arcCost e * (v t e : ℝ) := by
    intro v; rw [objectiveCost_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpart := Finset.sum_filter_add_sum_filter_not net.arcs
      (fun e ↦ 0 < net.arcCost e) (fun e ↦ net.arcCost e * (v t e : ℝ))
    have hzero : (∑ e ∈ net.arcs.filter (fun e ↦ ¬ 0 < net.arcCost e),
        net.arcCost e * (v t e : ℝ)) = 0 := Finset.sum_eq_zero fun e he ↦ by
      have hc0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp he).2)
        (hCost e (Finset.mem_filter.mp he).1)
      simp [hc0]
    linarith
  set M : ℕ := posArcs.sup (fun e ↦ Int.toNat ⌊B / net.arcCost e⌋)
  have hVeh_bound : ∀ (v : Fin T → N × N → ℤ), (∀ t, ∀ e ∈ net.arcs, 0 ≤ v t e) →
      objectiveCost net v ≤ B → ∀ (t : Fin T) (e : posArcs), (v t e.1).toNat < M + 1 := by
    intro v hvNonneg hvB t e
    have hePos : 0 < net.arcCost e.1 := (Finset.mem_filter.mp e.2).2
    have hTerm_le : net.arcCost e.1 * (v t e.1 : ℝ) ≤ objectiveCost net v := by
      rw [hObj_posArcs v]
      exact (Finset.single_le_sum (fun e' he' ↦ mul_nonneg
        (hCost e' (Finset.mem_filter.mp he').1)
        (Int.cast_nonneg (hvNonneg t e' (Finset.mem_filter.mp he').1))) e.2).trans
        (Finset.single_le_sum (fun t' _ ↦ Finset.sum_nonneg fun e' he' ↦ mul_nonneg
          (hCost e' (Finset.mem_filter.mp he').1)
          (Int.cast_nonneg (hvNonneg t' e' (Finset.mem_filter.mp he').1))) (Finset.mem_univ t))
    have hDiv : (v t e.1 : ℝ) ≤ B / net.arcCost e.1 := by
      rw [le_div_iff₀ hePos, mul_comm]; exact hTerm_le.trans hvB
    have hToNat_le := Int.toNat_le_toNat (Int.le_floor.mpr hDiv)
    have hSup := Finset.le_sup (f := fun x ↦ Int.toNat ⌊B / net.arcCost x⌋) e.2
    omega
  let boxCost : (Fin T → posArcs → Fin (M + 1)) → ℝ :=
    fun g ↦ ∑ t : Fin T, ∑ e : posArcs, net.arcCost e.1 * ((g t e : ℕ) : ℝ)
  have hInImage : ∀ flow vehicles, IsMCNFFeasible net d flow vehicles →
      objectiveCost net vehicles ≤ B → objectiveCost net vehicles ∈
        (Finset.univ : Finset (Fin T → posArcs → Fin (M + 1))).image boxCost := by
    intro flow vehicles hF hLeB
    refine Finset.mem_image.mpr ⟨fun t e ↦ ⟨(vehicles t e.1).toNat,
      hVeh_bound vehicles hF.2.2.2 hLeB t e⟩, Finset.mem_univ _, ?_⟩
    simp only [boxCost]; rw [hObj_posArcs vehicles]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_coe_sort posArcs]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hv0 : 0 ≤ vehicles t e.1 := hF.2.2.2 t e.1 (Finset.mem_filter.mp e.2).1
    have hcast : (((vehicles t e.1).toNat : ℕ) : ℝ) = (vehicles t e.1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hv0
    rw [hcast]
  set candCosts : Finset ℝ :=
    ((Finset.univ : Finset (Fin T → posArcs → Fin (M + 1))).image boxCost).filter
      (fun r ↦ ∃ flow vehicles, IsMCNFFeasible net d flow vehicles ∧
        objectiveCost net vehicles ≤ B ∧ r = objectiveCost net vehicles)
  have hNonempty : candCosts.Nonempty := ⟨B, Finset.mem_filter.mpr
    ⟨hInImage flow₀ vehicles₀ hFeas₀ le_rfl, flow₀, vehicles₀, hFeas₀, le_rfl, rfl⟩⟩
  rcases (Finset.mem_filter.mp (Finset.min'_mem candCosts hNonempty)).2 with
    ⟨flowOpt, vehiclesOpt, hFeasOpt, hLeBOpt, hEqOpt⟩
  refine ⟨flowOpt, vehiclesOpt, hFeasOpt, fun flow' vehicles' hFeas' ↦ ?_⟩
  by_cases hle : objectiveCost net vehicles' ≤ B
  · rw [← hEqOpt]; exact Finset.min'_le candCosts _ (Finset.mem_filter.mpr
      ⟨hInImage flow' vehicles' hFeas' hle, flow', vehicles', hFeas', hle, rfl⟩)
  · linarith

/-- Hypothesis sharpness for `exists_isMCNFOptimal`: if `0 < T`, `0 ≤ net.vehicleCap`, and some
route `e₀ ∈ net.arcs` has `net.arcCost e₀ < 0`, no MCNF-optimal schedule can exist. -/
theorem not_exists_isMCNFOptimal_of_arcCost_neg (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (hT : 0 < T) (hW : 0 ≤ net.vehicleCap) {e₀ : N × N}
    (he₀ : e₀ ∈ net.arcs) (hNeg : net.arcCost e₀ < 0) :
    ¬ ∃ flow vehicles, IsMCNFOptimal net d flow vehicles := by
  classical
  rintro ⟨flow, vehicles, hOpt⟩
  let t₀ : Fin T := ⟨0, hT⟩
  let delta : Fin T → N × N → ℤ := fun t e ↦ if t = t₀ ∧ e = e₀ then 1 else 0
  have hLe : ∀ (t : Fin T), ∀ e ∈ net.arcs, vehicles t e ≤ (vehicles + delta) t e := by
    intro t e _; simp only [Pi.add_apply, delta]; split_ifs <;> omega
  have hFeas' : IsMCNFFeasible net d flow (vehicles + delta) :=
    ⟨hOpt.1.1, hOpt.1.2.1.mono_vehicles hW hLe,
      ⟨hOpt.1.2.2.1, fun t e he ↦ (hOpt.1.2.2.2 t e he).trans (hLe t e he)⟩⟩
  have hObjDelta : objectiveCost net delta = net.arcCost e₀ := by
    rw [objectiveCost_def,
      Finset.sum_eq_single t₀ (fun t _ hne ↦ Finset.sum_eq_zero fun e _ ↦ by simp [delta, hne])
        (fun h ↦ absurd (Finset.mem_univ t₀) h),
      Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [delta, hne]) (fun h ↦ absurd he₀ h)]
    simp [delta]
  have hOptLe := hOpt.2 flow (vehicles + delta) hFeas'
  rw [objectiveCost_add, hObjDelta] at hOptLe; linarith

end OptimalExistence

/-! ### 7. Nodal Supply/Demand Rules (`DepotRole`, `unitSupplyDemand`, `multiUnitSupplyDemand`) -/

/-- Functional role assigned to a depot for a commodity at a time step. -/
inductive DepotRole where
  /-- Origin depot supplying commodity load into the network. -/
  | origin
  /-- Intermediate relay depot with zero net external supply or demand. -/
  | intermediate
  /-- Destination depot demanding commodity delivery from the network. -/
  | destination
  deriving DecidableEq, Repr

/-- Default `DepotRole` is `.intermediate`. -/
instance instInhabitedDepotRole : Inhabited DepotRole := ⟨.intermediate⟩

/-- Finite enumeration of `DepotRole`. -/
instance instFintypeDepotRole : Fintype DepotRole where
  elems := {.origin, .intermediate, .destination}
  complete r := by cases r <;> simp

/-- Signed unit multiplier `+1`, `0`, `-1` attached to a `DepotRole`. -/
@[expose] def roleSign : DepotRole → ℤ
  | .origin => 1
  | .intermediate => 0
  | .destination => -1

@[simp, grind =] theorem roleSign_origin : roleSign .origin = 1 := rfl
@[simp, grind =] theorem roleSign_intermediate : roleSign .intermediate = 0 := rfl
@[simp, grind =] theorem roleSign_destination : roleSign .destination = -1 := rfl

/-- `|roleSign r| ≤ 1` for every `DepotRole`. -/
theorem abs_roleSign_le_one (r : DepotRole) : |roleSign r| ≤ 1 := by cases r <;> decide

section SupplyDemandRules

variable {N K : Type*} {T : ℕ}

/-- Unit nodal supply/demand profile taking values `+loadSize k`, `0`, or `-loadSize k`. -/
@[expose] def unitSupplyDemand (role : K → Fin T → N → DepotRole) (loadSize : K → ℝ) (k : K)
    (t : Fin T) (i : N) : ℝ := (roleSign (role k t i) : ℝ) * loadSize k

theorem unitSupplyDemand_def (role : K → Fin T → N → DepotRole) (loadSize : K → ℝ) (k : K)
    (t : Fin T) (i : N) :
    unitSupplyDemand role loadSize k t i = (roleSign (role k t i) : ℝ) * loadSize k := rfl

@[simp, grind =] theorem unitSupplyDemand_apply (role : K → Fin T → N → DepotRole)
    (loadSize : K → ℝ) (k : K) (t : Fin T) (i : N) :
    unitSupplyDemand role loadSize k t i = (roleSign (role k t i) : ℝ) * loadSize k := rfl

theorem unitSupplyDemand_of_origin {role : K → Fin T → N → DepotRole} (loadSize : K → ℝ) {k : K}
    {t : Fin T} {i : N} (h : role k t i = .origin) :
    unitSupplyDemand role loadSize k t i = loadSize k := by simp [h]

theorem unitSupplyDemand_of_intermediate {role : K → Fin T → N → DepotRole} (loadSize : K → ℝ)
    {k : K} {t : Fin T} {i : N} (h : role k t i = .intermediate) :
    unitSupplyDemand role loadSize k t i = 0 := by simp [h]

theorem unitSupplyDemand_of_destination {role : K → Fin T → N → DepotRole} (loadSize : K → ℝ)
    {k : K} {t : Fin T} {i : N} (h : role k t i = .destination) :
    unitSupplyDemand role loadSize k t i = -loadSize k := by simp [h]

/-- Multi-unit nodal supply/demand profile `(units k t i) * loadSize k`. -/
@[expose] def multiUnitSupplyDemand (units : K → Fin T → N → ℤ) (loadSize : K → ℝ) (k : K)
    (t : Fin T) (i : N) : ℝ := (units k t i : ℝ) * loadSize k

theorem multiUnitSupplyDemand_def (units : K → Fin T → N → ℤ) (loadSize : K → ℝ) (k : K)
    (t : Fin T) (i : N) :
    multiUnitSupplyDemand units loadSize k t i = (units k t i : ℝ) * loadSize k := rfl

@[simp, grind =] theorem multiUnitSupplyDemand_apply (units : K → Fin T → N → ℤ) (loadSize : K → ℝ)
    (k : K) (t : Fin T) (i : N) :
    multiUnitSupplyDemand units loadSize k t i = (units k t i : ℝ) * loadSize k := rfl

/-- Summing `multiUnitSupplyDemand` over `Fin T × N` factors out `loadSize k`. -/
theorem sum_multiUnitSupplyDemand [Fintype N] (units : K → Fin T → N → ℤ) (loadSize : K → ℝ)
    (k : K) : ∑ t : Fin T, ∑ i : N, multiUnitSupplyDemand units loadSize k t i =
      ((∑ t : Fin T, ∑ i : N, units k t i : ℤ) : ℝ) * loadSize k := by
  simp only [multiUnitSupplyDemand_apply, Int.cast_sum, Finset.sum_mul]

/-- `unitSupplyDemand` is the specialization of `multiUnitSupplyDemand` to `roleSign ∘ role`. -/
theorem unitSupplyDemand_eq_multiUnitSupplyDemand (role : K → Fin T → N → DepotRole)
    (loadSize : K → ℝ) : unitSupplyDemand role loadSize =
      multiUnitSupplyDemand (fun k t i ↦ roleSign (role k t i)) loadSize := rfl

/-- Every nodal value of `unitSupplyDemand` satisfies `|unitSupplyDemand role L k t i| ≤ |L k|`. -/
theorem abs_unitSupplyDemand_le (role : K → Fin T → N → DepotRole) (loadSize : K → ℝ) (k : K)
    (t : Fin T) (i : N) : |unitSupplyDemand role loadSize k t i| ≤ |loadSize k| := by
  rw [unitSupplyDemand_def]; cases role k t i <;> simp

end SupplyDemandRules

/-! ### 8. Unit-Delay Arrival Reindexing and Cumulative Depot Inventory -/

section ArrivalShiftAndInventory

variable {N K : Type*} {T : ℕ}

/-- Forward unit-delay shift on `Fin (T + 1)`, setting step `0` to `0` and step `s + 1` to step
`s`. -/
@[expose] def shiftVehiclesRight (vehicles : Fin (T + 1) → N × N → ℤ) (t : Fin (T + 1))
    (e : N × N) : ℤ :=
  if h : t.1 = 0 then 0 else vehicles ⟨t.1 - 1, by omega⟩ e

theorem shiftVehiclesRight_def (vehicles : Fin (T + 1) → N × N → ℤ) (t : Fin (T + 1)) (e : N × N) :
    shiftVehiclesRight vehicles t e = if h : t.1 = 0 then 0 else vehicles ⟨t.1 - 1, by omega⟩ e :=
  rfl

@[simp, grind =] theorem shiftVehiclesRight_apply (vehicles : Fin (T + 1) → N × N → ℤ)
    (t : Fin (T + 1)) (e : N × N) :
    shiftVehiclesRight vehicles t e = if h : t.1 = 0 then 0 else vehicles ⟨t.1 - 1, by omega⟩ e :=
  rfl

theorem shiftVehiclesRight_zero (vehicles : Fin (T + 1) → N × N → ℤ) (e : N × N) :
    shiftVehiclesRight vehicles 0 e = 0 := by simp

theorem shiftVehiclesRight_succ (vehicles : Fin (T + 1) → N × N → ℤ) (s : Fin T) (e : N × N) :
    shiftVehiclesRight vehicles s.succ e = vehicles s.castSucc e := by
  simp only [shiftVehiclesRight_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte, Nat.add_sub_cancel]; congr 1

/-- Backward unit-delay shift on `Fin (T + 1)`, mapping step `s + 1` to step `s` with `0` at
`Fin.last T`. -/
@[expose] def shiftVehiclesLeft (vehicles : Fin (T + 1) → N × N → ℤ) (t : Fin (T + 1))
    (e : N × N) : ℤ :=
  if h : t.1 < T then vehicles ⟨t.1 + 1, by omega⟩ e else 0

theorem shiftVehiclesLeft_def (vehicles : Fin (T + 1) → N × N → ℤ) (t : Fin (T + 1)) (e : N × N) :
    shiftVehiclesLeft vehicles t e = if h : t.1 < T then vehicles ⟨t.1 + 1, by omega⟩ e else 0 :=
  rfl

@[simp, grind =] theorem shiftVehiclesLeft_apply (vehicles : Fin (T + 1) → N × N → ℤ)
    (t : Fin (T + 1)) (e : N × N) :
    shiftVehiclesLeft vehicles t e = if h : t.1 < T then vehicles ⟨t.1 + 1, by omega⟩ e else 0 :=
  rfl

theorem shiftVehiclesLeft_castSucc (vehicles : Fin (T + 1) → N × N → ℤ) (s : Fin T) (e : N × N) :
    shiftVehiclesLeft vehicles s.castSucc e = vehicles s.succ e := by
  simp only [shiftVehiclesLeft_apply, Fin.val_castSucc, s.isLt, ↓reduceDIte]; congr 1

theorem shiftVehiclesLeft_last (vehicles : Fin (T + 1) → N × N → ℤ) (e : N × N) :
    shiftVehiclesLeft vehicles (Fin.last T) e = 0 := by simp

/-- Shifting right and then left recovers any schedule vanishing at `Fin.last T` on route `e`. -/
theorem shiftVehiclesLeft_shiftVehiclesRight_of_last_eq_zero (vehicles : Fin (T + 1) → N × N → ℤ)
    {e : N × N} (hLast : vehicles (Fin.last T) e = 0) (t : Fin (T + 1)) :
    shiftVehiclesLeft (shiftVehiclesRight vehicles) t e = vehicles t e :=
  Fin.lastCases (by rw [shiftVehiclesLeft_last, hLast])
    (fun s ↦ by rw [shiftVehiclesLeft_castSucc, shiftVehiclesRight_succ]) t

/-- Shifting left and then right recovers any schedule vanishing at step `0` on route `e`. -/
theorem shiftVehiclesRight_shiftVehiclesLeft_of_zero_eq_zero (vehicles : Fin (T + 1) → N × N → ℤ)
    {e : N × N} (hZero : vehicles 0 e = 0) (t : Fin (T + 1)) :
    shiftVehiclesRight (shiftVehiclesLeft vehicles) t e = vehicles t e :=
  Fin.cases (by rw [shiftVehiclesRight_zero, hZero])
    (fun s ↦ by rw [shiftVehiclesRight_succ, shiftVehiclesLeft_castSucc]) t

/-- `shiftVehiclesRight` preserves `objectiveCost` when `vehicles (Fin.last T) e = 0` on
`net.arcs`. -/
theorem objectiveCost_shiftVehiclesRight_eq (net : LogisticsNetwork N K)
    (vehicles : Fin (T + 1) → N × N → ℤ) (hLast : ∀ e ∈ net.arcs, vehicles (Fin.last T) e = 0) :
    objectiveCost net (shiftVehiclesRight vehicles) = objectiveCost net vehicles := by
  rw [objectiveCost_def, objectiveCost_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (∑ e ∈ net.arcs, net.arcCost e * (shiftVehiclesRight vehicles 0 e : ℝ)) = 0 := by simp
  have hL : (∑ e ∈ net.arcs, net.arcCost e * (vehicles (Fin.last T) e : ℝ)) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [hLast e he]
  have hMid : (∑ s : Fin T, ∑ e ∈ net.arcs,
        net.arcCost e * (shiftVehiclesRight vehicles s.succ e : ℝ)) =
      ∑ s : Fin T, ∑ e ∈ net.arcs, net.arcCost e * (vehicles s.castSucc e : ℝ) :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun e _ ↦ by rw [shiftVehiclesRight_succ]
  linarith

/-- `shiftVehiclesLeft` preserves `objectiveCost` when `vehicles 0 e = 0` on `net.arcs`. -/
theorem objectiveCost_shiftVehiclesLeft_eq (net : LogisticsNetwork N K)
    (vehicles : Fin (T + 1) → N × N → ℤ) (hZero : ∀ e ∈ net.arcs, vehicles 0 e = 0) :
    objectiveCost net (shiftVehiclesLeft vehicles) = objectiveCost net vehicles := by
  have hRight := objectiveCost_shiftVehiclesRight_eq net (shiftVehiclesLeft vehicles)
    (fun e _ ↦ shiftVehiclesLeft_last vehicles e)
  have hCongr := objectiveCost_congr net fun t e he ↦
    shiftVehiclesRight_shiftVehiclesLeft_of_zero_eq_zero vehicles (hZero e he) t
  linarith

/-- Shifting flows and vehicles forward by one step preserves `IsCapacityFeasible`. -/
theorem IsCapacityFeasible.shiftVehiclesRight [Fintype K] {net : LogisticsNetwork N K}
    {flow : K → Fin (T + 1) → N × N → ℤ} {vehicles : Fin (T + 1) → N × N → ℤ}
    (hCap : IsCapacityFeasible net flow vehicles) : IsCapacityFeasible net
      (fun k ↦ Papers.arxiv_2501_05046.shiftVehiclesRight (flow k))
      (Papers.arxiv_2501_05046.shiftVehiclesRight vehicles) :=
  fun t e he ↦ Fin.cases (by simp) (fun s ↦ by
    simp only [arcCargoLoad_apply, shiftVehiclesRight_succ]; exact hCap s.castSucc e he) t

/-- Shifting flows and vehicles forward by one step preserves `IsNonnegSchedule`. -/
theorem IsNonnegSchedule.shiftVehiclesRight {net : LogisticsNetwork N K}
    {flow : K → Fin (T + 1) → N × N → ℤ} {vehicles : Fin (T + 1) → N × N → ℤ}
    (hNonneg : IsNonnegSchedule net flow vehicles) : IsNonnegSchedule net
      (fun k ↦ Papers.arxiv_2501_05046.shiftVehiclesRight (flow k))
      (Papers.arxiv_2501_05046.shiftVehiclesRight vehicles) :=
  ⟨fun k t e he ↦ Fin.cases (by simp) (fun s ↦ by
      dsimp only; rw [shiftVehiclesRight_succ]; exact hNonneg.1 k s.castSucc e he) t,
    fun t e he ↦ Fin.cases (by simp) (fun s ↦ by
      rw [shiftVehiclesRight_succ]; exact hNonneg.2 s.castSucc e he) t⟩

section CumulativeInventory

variable [DecidableEq N]

/-- Instantaneous arrival load of commodity `k` at depot `i` at step `t` under an arrival-indexed
flow schedule `arrFlow`. -/
@[expose] def arrivalInflowLoad {T : ℕ} (net : LogisticsNetwork N K)
    (arrFlow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) : ℝ :=
  ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i), (arrFlow k t e : ℝ) * net.loadSize k

theorem arrivalInflowLoad_def {T : ℕ} (net : LogisticsNetwork N K)
    (arrFlow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) :
    arrivalInflowLoad net arrFlow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i), (arrFlow k t e : ℝ) * net.loadSize k := rfl

@[simp, grind =] theorem arrivalInflowLoad_apply {T : ℕ} (net : LogisticsNetwork N K)
    (arrFlow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) :
    arrivalInflowLoad net arrFlow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i), (arrFlow k t e : ℝ) * net.loadSize k := rfl

/-- Under unit transit delay on routes into `i`, `arrivalInflowLoad` of `shiftVehiclesRight`
equals `delayedInflowLoad` at every step `t : Fin (T + 1)`. -/
theorem arrivalInflowLoad_shiftVehiclesRight_eq_delayedInflowLoad (net : LogisticsNetwork N K)
    (flow : K → Fin (T + 1) → N × N → ℤ) (k : K) (t : Fin (T + 1)) (i : N)
    (hTransit : ∀ e ∈ net.arcs, e.2 = i → net.transitTime e = 1) :
    arrivalInflowLoad net (fun k' ↦ shiftVehiclesRight (flow k')) k t i =
      delayedInflowLoad net flow k t i := by
  refine Fin.cases ?_ (fun s ↦ ?_) t
  · rw [delayedInflowLoad_eq_zero_of_lt net flow k 0 i fun e he h2 ↦ by
      rw [hTransit e he h2]; exact Nat.zero_lt_one]; simp
  · rw [delayedInflowLoad_eq_of_transitTime_eq net flow k s.succ i hTransit (by simp),
      arrivalInflowLoad_def]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [shiftVehiclesRight_succ]; rfl

/-- Cumulative depot inventory of commodity `k` at depot `i` through step `t` under an
arrival-indexed flow `arrFlow`, retaining destination demand in inventory when `retainDemand i` is
`true`. -/
@[expose] def cumulativeArrivalInventory {T : ℕ} (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (retainDemand : N → Bool) (arrFlow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (i : N) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t),
    ((if retainDemand i then max 0 (d k τ i) else d k τ i) +
      arrivalInflowLoad net arrFlow k τ i - outflowLoad net arrFlow k τ i)

theorem cumulativeArrivalInventory_def {T : ℕ} (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (retainDemand : N → Bool) (arrFlow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (i : N) : cumulativeArrivalInventory net d retainDemand arrFlow k t i =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t),
        ((if retainDemand i then max 0 (d k τ i) else d k τ i) +
          arrivalInflowLoad net arrFlow k τ i - outflowLoad net arrFlow k τ i) := rfl

@[simp, grind =] theorem cumulativeArrivalInventory_apply {T : ℕ} (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (retainDemand : N → Bool) (arrFlow : K → Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (i : N) : cumulativeArrivalInventory net d retainDemand arrFlow k t i =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ ≤ t),
        ((if retainDemand i then max 0 (d k τ i) else d k τ i) +
          arrivalInflowLoad net arrFlow k τ i - outflowLoad net arrFlow k τ i) := rfl

/-- At a destination depot `i` with `retainDemand i = true`, `d k τ i ≤ 0`, and no outgoing routes,
`cumulativeArrivalInventory` under `shiftVehiclesRight` on a unit-delay conserved flow equals
`∑ τ ≤ t, (-d k τ i)`. -/
theorem cumulativeArrivalInventory_shiftVehiclesRight_destination {net : LogisticsNetwork N K}
    {d : K → Fin (T + 1) → N → ℝ} {retainDemand : N → Bool} {flow : K → Fin (T + 1) → N × N → ℤ}
    (hCons : IsFlowConserved net d flow) (k : K) (t : Fin (T + 1)) (i : N)
    (hRetain : retainDemand i = true) (hDem : ∀ τ : Fin (T + 1), d k τ i ≤ 0)
    (hNoOut : ∀ e ∈ net.arcs, e.1 ≠ i)
    (hTransit : ∀ e ∈ net.arcs, e.2 = i → net.transitTime e = 1) :
    cumulativeArrivalInventory net d retainDemand
        (fun k' ↦ shiftVehiclesRight (flow k')) k t i =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ τ ≤ t), (-d k τ i) := by
  rw [cumulativeArrivalInventory_def]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hout_arr : outflowLoad net (fun k' ↦ shiftVehiclesRight (flow k')) k τ i = 0 :=
    Finset.sum_eq_zero fun e he ↦ absurd (Finset.mem_filter.mp he).2
      (hNoOut e (Finset.mem_filter.mp he).1)
  have hout_flow : outflowLoad net flow k τ i = 0 :=
    Finset.sum_eq_zero fun e he ↦ absurd (Finset.mem_filter.mp he).2
      (hNoOut e (Finset.mem_filter.mp he).1)
  have harr := arrivalInflowLoad_shiftVehiclesRight_eq_delayedInflowLoad net flow k τ i hTransit
  have hfc := hCons k τ i; rw [hout_flow] at hfc
  simp only [hRetain, ↓reduceIte, max_eq_left (hDem τ), harr, hout_arr]; linarith

/-- At a depot `i` with `retainDemand i = false` and unit transit delay on incoming routes,
`cumulativeArrivalInventory` under `shiftVehiclesRight` on a conserved flow telescopes to
`outflowLoad net flow k t i`. -/
theorem cumulativeArrivalInventory_shiftVehiclesRight_of_retainDemand_false
    {net : LogisticsNetwork N K} {d : K → Fin (T + 1) → N → ℝ} {retainDemand : N → Bool}
    {flow : K → Fin (T + 1) → N × N → ℤ} (hCons : IsFlowConserved net d flow) (k : K)
    (t : Fin (T + 1)) (i : N) (hRetain : retainDemand i = false)
    (hTransit : ∀ e ∈ net.arcs, e.2 = i → net.transitTime e = 1) :
    cumulativeArrivalInventory net d retainDemand
      (fun k' ↦ shiftVehiclesRight (flow k')) k t i = outflowLoad net flow k t i := by
  induction t using Fin.induction with
  | zero =>
    have hflt : Finset.univ.filter (fun τ : Fin (T + 1) ↦ τ ≤ 0) = {0} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, ← Fin.val_fin_le, Fin.val_zero]; omega
    rw [cumulativeArrivalInventory_def, hflt, Finset.sum_singleton, hRetain]
    have harr := arrivalInflowLoad_shiftVehiclesRight_eq_delayedInflowLoad net flow k 0 i hTransit
    have hout0 : outflowLoad net (fun k' ↦ shiftVehiclesRight (flow k')) k 0 i = 0 := by simp
    have hfc := hCons k 0 i; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  | succ s ih =>
    have hsplit : Finset.univ.filter (fun τ : Fin (T + 1) ↦ τ ≤ s.succ) =
        insert s.succ (Finset.univ.filter (fun τ : Fin (T + 1) ↦ τ ≤ s.castSucc)) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ← Fin.val_fin_le, Fin.val_succ, Fin.val_castSucc]; omega
    have hnotmem : s.succ ∉ Finset.univ.filter (fun τ : Fin (T + 1) ↦ τ ≤ s.castSucc) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le, Fin.val_succ,
        Fin.val_castSucc]; omega
    rw [cumulativeArrivalInventory_def, hsplit, Finset.sum_insert hnotmem,
      ← cumulativeArrivalInventory_def, ih, hRetain]
    have harr := arrivalInflowLoad_shiftVehiclesRight_eq_delayedInflowLoad
      net flow k s.succ i hTransit
    have hout_succ : outflowLoad net (fun k' ↦ shiftVehiclesRight (flow k')) k s.succ i =
        outflowLoad net flow k s.castSucc i :=
      Finset.sum_congr rfl fun e _ ↦ by dsimp only; rw [shiftVehiclesRight_succ]
    have hfc := hCons k s.succ i; simp only [Bool.false_eq_true, ↓reduceIte]; linarith

end CumulativeInventory

end ArrivalShiftAndInventory

/-! ### 9. Non-Vacuity Witness on a Multi-Depot, Multi-Commodity Delayed Network -/

section BenchmarkWitness

/-- Three-depot (`0 → 1 → 2`), two-commodity network with unit transit delays, capacity `30`,
positive route costs `4` and `2`, and load sizes `10` and `20`. -/
@[expose] def twoHopNetwork : LogisticsNetwork (Fin 3) (Fin 2) where
  arcs := {(0, 1), (1, 2)}
  arcCost e := if e = (0, 1) then 4 else if e = (1, 2) then 2 else 0
  transitTime _ := 1
  vehicleCap := 30
  loadSize k := if k = 0 then 10 else 20

/-- Three-step nodal supply/demand profile transporting one unit each of commodities `0` and `1`
(combined load `30`) from depot `0` at step `0` via relay `1` at step `1` to `2` at step `2`. -/
@[expose] def twoHopDemand (k : Fin 2) (t : Fin 3) (i : Fin 3) : ℝ :=
  unitSupplyDemand (fun _ s j ↦ if s = 0 ∧ j = 0 then .origin
    else if s = 2 ∧ j = 2 then .destination else .intermediate) twoHopNetwork.loadSize k t i

/-- Flow schedule routing one unit of each commodity on `(0, 1)` at step `0` and on `(1, 2)` at
step `1`. -/
@[expose] def twoHopFlow (_ : Fin 2) (t : Fin 3) (e : Fin 3 × Fin 3) : ℤ :=
  if (t = 0 ∧ e = (0, 1)) ∨ (t = 1 ∧ e = (1, 2)) then 1 else 0

/-- Tight single-vehicle schedule deploying `1` vehicle on `(0, 1)` at step `0` and `1` vehicle on
`(1, 2)` at step `1` (total cost `6`). -/
@[expose] def twoHopVehicles (t : Fin 3) (e : Fin 3 × Fin 3) : ℤ :=
  if (t = 0 ∧ e = (0, 1)) ∨ (t = 1 ∧ e = (1, 2)) then 1 else 0

/-- Concrete intended-domain sanity check: `(twoHopFlow, twoHopVehicles)` is MCNF-optimal on the
multi-depot, multi-commodity delayed network `twoHopNetwork`, with positive optimal cost `6`. -/
theorem isMCNFOptimal_twoHop :
    IsMCNFOptimal twoHopNetwork twoHopDemand twoHopFlow twoHopVehicles ∧
      objectiveCost twoHopNetwork twoHopVehicles = 6 := by
  have hTransit : ∀ i : Fin 3, ∀ e ∈ twoHopNetwork.arcs,
      e.2 = i → twoHopNetwork.transitTime e = 1 := fun _ _ _ _ ↦ rfl
  have hFeas : IsMCNFFeasible twoHopNetwork twoHopDemand twoHopFlow twoHopVehicles := by
    refine ⟨fun k t i ↦ ?_, fun t e he ↦ ?_, ⟨fun _ _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩⟩
    · fin_cases t <;> dsimp only
      · rw [delayedInflowLoad_eq_zero_of_lt twoHopNetwork twoHopFlow k _ i
          (fun e _ _ ↦ by simp [twoHopNetwork])]
        fin_cases k <;> fin_cases i <;> simp [twoHopNetwork, twoHopDemand, twoHopFlow,
          Finset.filter_insert, Finset.filter_singleton]
      · rw [delayedInflowLoad_eq_of_transitTime_eq twoHopNetwork twoHopFlow k _ i
          (hTransit i) (by decide)]
        fin_cases k <;> fin_cases i <;> simp [twoHopNetwork, twoHopDemand, twoHopFlow,
          Finset.filter_insert, Finset.filter_singleton]
      · rw [delayedInflowLoad_eq_of_transitTime_eq twoHopNetwork twoHopFlow k _ i
          (hTransit i) (by decide)]
        fin_cases k <;> fin_cases i <;> simp [twoHopNetwork, twoHopDemand, twoHopFlow,
          Finset.filter_insert, Finset.filter_singleton]
    · rcases Finset.mem_insert.mp he with rfl | he'
      · fin_cases t <;> simp [twoHopNetwork, twoHopFlow, twoHopVehicles, Fin.sum_univ_two]
        norm_num
      · rcases Finset.mem_singleton.mp he' with rfl
        fin_cases t <;> simp [twoHopNetwork, twoHopFlow, twoHopVehicles, Fin.sum_univ_two]
        norm_num
    · simp only [twoHopFlow]; split_ifs <;> omega
    · simp only [twoHopVehicles]; split_ifs <;> omega
  have hObj : objectiveCost twoHopNetwork twoHopVehicles = 6 := by
    simp [twoHopNetwork, twoHopVehicles, Fin.sum_univ_three]; norm_num
  refine ⟨⟨hFeas, fun flow' vehicles' hFeas' ↦ ?_⟩, hObj⟩
  have hfc00 : flow' 0 0 (0, 1) = 1 := by
    have h := hFeas'.1 0 0 0
    rw [delayedInflowLoad_eq_zero_of_lt twoHopNetwork flow' 0 0 0
      (fun e _ _ ↦ by simp [twoHopNetwork])] at h
    simpa [twoHopNetwork, twoHopDemand, Finset.filter_insert, Finset.filter_singleton] using h
  have hfc10 : flow' 1 0 (0, 1) = 1 := by
    have h := hFeas'.1 1 0 0
    rw [delayedInflowLoad_eq_zero_of_lt twoHopNetwork flow' 1 0 0
      (fun e _ _ ↦ by simp [twoHopNetwork])] at h
    simpa [twoHopNetwork, twoHopDemand, Finset.filter_insert, Finset.filter_singleton] using h
  have hfc02 : flow' 0 1 (1, 2) = 1 := by
    have h := hFeas'.1 0 2 2
    rw [delayedInflowLoad_eq_of_transitTime_eq twoHopNetwork flow' 0 2 2
      (hTransit 2) (by decide)] at h
    simpa [twoHopNetwork, twoHopDemand, Finset.filter_insert, Finset.filter_singleton] using h
  have hfc12 : flow' 1 1 (1, 2) = 1 := by
    have h := hFeas'.1 1 2 2
    rw [delayedInflowLoad_eq_of_transitTime_eq twoHopNetwork flow' 1 2 2
      (hTransit 2) (by decide)] at h
    simpa [twoHopNetwork, twoHopDemand, Finset.filter_insert, Finset.filter_singleton] using h
  have hv0 : 1 ≤ vehicles' 0 (0, 1) := by
    have hcap0 : (flow' 0 0 (0, 1) : ℝ) * 10 + (flow' 1 0 (0, 1) : ℝ) * 20 ≤
        (vehicles' 0 (0, 1) : ℝ) * 30 := by
      simpa [twoHopNetwork, Fin.sum_univ_two] using
        hFeas'.2.1 0 (0, 1) (by simp [twoHopNetwork])
    rw [hfc00, hfc10] at hcap0; norm_num at hcap0; exact_mod_cast hcap0
  have hv1 : 1 ≤ vehicles' 1 (1, 2) := by
    have hcap1 : (flow' 0 1 (1, 2) : ℝ) * 10 + (flow' 1 1 (1, 2) : ℝ) * 20 ≤
        (vehicles' 1 (1, 2) : ℝ) * 30 := by
      simpa [twoHopNetwork, Fin.sum_univ_two] using
        hFeas'.2.1 1 (1, 2) (by simp [twoHopNetwork])
    rw [hfc02, hfc12] at hcap1; norm_num at hcap1; exact_mod_cast hcap1
  have hLe : ∀ (t : Fin 3), ∀ e ∈ twoHopNetwork.arcs, twoHopVehicles t e ≤ vehicles' t e := by
    intro t e he; rcases Finset.mem_insert.mp he with rfl | he'
    · fin_cases t
      · simpa [twoHopVehicles] using hv0
      · simpa [twoHopVehicles] using hFeas'.2.2.2 1 (0, 1) he
      · simpa [twoHopVehicles] using hFeas'.2.2.2 2 (0, 1) he
    · rcases Finset.mem_singleton.mp he' with rfl; fin_cases t
      · simpa [twoHopVehicles] using hFeas'.2.2.2 0 (1, 2) he
      · simpa [twoHopVehicles] using hv1
      · simpa [twoHopVehicles] using hFeas'.2.2.2 2 (1, 2) he
  refine objectiveCost_mono twoHopNetwork (fun e he ↦ ?_) hLe
  rcases Finset.mem_insert.mp he with rfl | he'
  · simp [twoHopNetwork]
  · rcases Finset.mem_singleton.mp he' with rfl; simp [twoHopNetwork]

end BenchmarkWitness

end Papers.arxiv_2501_05046
