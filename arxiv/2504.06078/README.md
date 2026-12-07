# Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses (`arXiv:2504.06078v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the mathematical models, optimization reductions,
multi-objective equivalences, bipartite depot bus-to-line matching, evaluation metric bounds, and
shared-grid baseload flexibility properties in:

> Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink,
> *Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses*,
> `arXiv:2504.06078v1` (submitted 2025-04-08).

## Source & Attribution

- **Title**: *Carbon, Cost and Capacity: Multi-objective Charging of Electric Buses*
- **Authors**: Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards, and Johann Hurink
  (Department of Electrical Engineering, Mathematics and Computer Science, University of Twente)
- **Copyright**: Copyright © 2025 Leoni Winschermann, Leander C. van der Bijl, Marco E. T. Gerards,
  and Johann Hurink (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2504.06078 (`arXiv:2504.06078v1`, submitted 2025-04-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of
  any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of
  the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2504_06078.lean` and
  `Papers/arxiv_2504_06078/*.lean`) and companion documentation (`README.md`)
  constitute an AI-generated Lean 4 mathematical formalization adapted from the preprint
  `arXiv:2504.06078v1`. No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.

## Scope & Overview

All mathematical models, structural reductions, optimality characterizations, and analytical
trade-off/flexibility results in Sections 2 and 3 of `arXiv:2504.06078v1` are formalized in
`namespace Papers.arxiv_2504_06078` using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no custom axioms:

1. **Deterministic Bus Charging Problem (Section 2.A, Equations (1a)–(1c))**:
   - Continuous-time arrival/departure jobs (`ChargingJob`), discretized intervals
     (`IntervalWindow`, `unitWindow`), and general charging instances (`ChargingInstance`,
     `ChargingInstance.ofWindows`).
   - Feasibility (`IsFeasible`), exact demand satisfaction (`IsTightSchedule`), optional per-interval
     grid capacity constraints (`IsCapFeasible`), and aggregated power profiles (`aggLoad`).
   - Proportional demand-tightening (`tightenSchedule`) showing that any feasible schedule can be
     tightened to an exact-demand schedule without increasing $\mathrm{CO}_2$ emissions, flatness,
     shifted flatness, weighted objectives, or peak power, together with closedness and compactness
     of the tight schedule polytopes (`isCompact_tightSet`, `isCompact_tightCapSet`) and attainment
     of optimal schedules.
   - Uncontrolled earliest-arrival charging (`greedySchedule`) and a constructive necessary and
     sufficient feasibility criterion (`tightSet_nonempty_iff_energyReq_le`,
     `feasibleSet_nonempty_iff_energyReq_le`).

2. **Minimum-Cost Flow Equivalence for $\mathrm{CO}_2$ Minimization (Section 2.A.1, Equation (2), Figure 1)**:
   - Four-layer directed flow network (`FlowVertex`, `FlowHom`, `flowCap`, `flowCost`) built on
     `TauCeti.Flow` and `PaperLib.Combinatorics.Network.MinCostFlow`, with both finite per-interval
     sink capacities $g_i$ and the uncapacitated bound `uncapSinkBound`.
   - Exact bijections (`tightCapScheduleEquivFlow`, `tightScheduleEquivFlow`) between tight
     schedules and source-saturating $v_0$–$v_t$ flows of value $\sum_j e_j$, preserving total cost
     (`assignmentCost_flowToSchedule`).
   - Equivalence between $\mathrm{CO}_2$-optimal schedules over `feasibleSet` / `tightSet` and
     minimum-cost flows (`isMinOn_co2Cost_feasibleSet_iff_tightSet`,
     `isMinOn_co2Cost_tightSet_iff_isMinCost`), plus `List.TFAE` characterizations via Klein's
     residual-cycle condition and node-potential complementary slackness
     (`isMinCost_scheduleToFlow_tfae`, `klein_isMinCost_scheduleToFlow_tfae`).

3. **Profile Flattening, Completing the Square, and Multi-Objective Trade-offs (Sections 2.A.2–2.A.3, Equations (3)–(5), Figure 3)**:
   - Exact completing-the-square identity (`weightedObj_eq_shiftedFlatnessObj`) rewriting
     $W(s, w_c, w_f) = w_c C(s) + w_f F(s)$ as $w_f \sum_i (s(i) + \frac{w_c}{2 w_f}\mathrm{CO}_2(i))^2 - \frac{w_c^2}{4 w_f}\sum_i \mathrm{CO}_2(i)^2$
     and proving equivalence of minimizers (`isMinOn_weightedObj_iff_shiftedFlatnessObj`).
   - Auxiliary baseload-jobs reduction (`ChargingInstance.withBaseloadJobs`, `feasibleBaseloadEquiv`,
     `tightBaseloadEquiv`, `isMinOn_weightedObj_feasibleSet_iff_withBaseloadJobs`) proving that
     adding single-interval auxiliary jobs of demand and rate $\frac{w_c}{2 w_f}\mathrm{CO}_2(i)$
     reduces weighted optimization on `inst` to pure sum-of-squares minimization.
   - Strict convexity of `flatnessObj` in the aggregated load (`aggLoad_eq_of_isMinOn_weightedObj`),
     Pareto efficiency of positive-weight and pure-flatness minimizers
     (`isEfficient_of_isMinOn_weightedObj_pos`, `isEfficient_of_isMinOn_flatnessObj`,
     `isWeaklyEfficient_of_isMinOn_co2Cost`), and trade-off monotonicity in $w_f / w_c$
     (`tradeoff_mono_of_isMinOn_weightedObj`, `co2Cost_le_and_flatnessObj_le_of_endpoints`).

4. **Bipartite Depot Bus-to-Line Matching (Section 2.B.1, Table I)**:
   - Bipartite compatibility graph (`depotCompatGraph`), matching assignment (`matchedLine`,
     `matchedBuses`), Hall deficiency upper bound (`card_matchedBuses_le_card_sub_hallDeficiency`),
     existence of a maximum matching attaining `|B| - hallDeficiency` (`exists_max_depotMatching`),
     and induced day-ahead charging instances (`inducedJob`, `inducedChargingInstance`) assigning
     next-day line start times to matched buses and spare end-of-next-day deadlines to unmatched
     buses.

5. **Evaluation Metrics, Valley-Filling Optimality, and Baseload Flexibility (Sections 2.B.2 and 3.B)**:
   - Cauchy–Schwarz and peak-power inequalities (`sq_sum_le_card_mul_flatnessObj`,
     `flatnessObj_eq_sq_sum_div_iff_const`, `flatnessObj_le_card_mul_unitPeakPower_sq`,
     `sum_le_sum_len_mul_peakPower`, `flatnessObj_le_sum_sq_len_mul_peakPower_sq`).
   - First-order variational and pairwise valley-filling optimality characterizations
     (`isMinOn_shiftedFlatnessObj_convex_iff`, `valley_filling_of_isMinOn_shiftedFlatnessObj`,
     `valley_filling_of_isMinOn_weightedObj`) explaining why weighted-optimal schedules horizontally
     mirror the emission curve.
   - Worst-case vs. coordinated combined peak-power bounds (`worstCaseCombinedPeak_ge_actual`,
     `shiftedFlatnessObj_coord_le_uncoord`, `isMinOn_of_aggLoad_add_baseload_const`).

Empirical simulation datasets and external figure/CSV files referenced in Section 3 (the bus line
schedule from a charging site in the Netherlands, June 2023 office-building grid-load series,
external NED.nl emission CSV tables, and pre-rendered `.pdf` plots not included in the TeX archive)
are outside formal scope.
Four concrete worked examples (`flowWitness_isMinCost_and_strict`,
`tradeoffWitness_strict_conflict_and_compromise`, `sundayDepotWitness`, and
`baseloadFlexibilityWitness`) instantiate the main theorems on small finite charging instances.

## Formalization Notes

- **Finite sink capacity bound (`uncapSinkBound`)**: In Section 2.A.1, the uncapacitated
  minimum-cost flow network sets interval-to-sink capacities to $g_i = \infty$. In `Defs.lean` and
  `FlowReduction.lean`, this is modeled by the explicit finite bound
  `uncapSinkBound inst i = ∑ j ∈ inst.availableJobs i, inst.maxRate j`, which every feasible
  schedule automatically satisfies (`aggLoad_le_uncapSinkBound`) without altering the feasible flow
  set or optimal cost.
- **Inequality feasibility vs. exact demand satisfaction**: Problem (1a)–(1c) states the energy
  demand constraint as an inequality $\sum_{i \in J^{-1}(j)} e_{i,j} \ge e_j$ (`IsFeasible`),
  whereas the flow reduction and objective characterizations operate on exact-demand schedules
  (`IsTightSchedule`). Under `0 ≤ energyReq`, `tightenSchedule` maps any feasible schedule to a
  tight schedule without increasing `co2Cost`, `flatnessObj`, `shiftedFlatnessObj`, `weightedObj`,
  or `peakPower`.
- **Explicit nonnegativity hypotheses**: Constructive feasibility (`greedySchedule_isTightSchedule`,
  `tightSet_nonempty_iff_energyReq_le`, `feasibleSet_nonempty_iff_energyReq_le`) and compact
  attainment (`exists_isMinOn_co2Cost_feasibleSet`, `exists_isMinOn_weightedObj_feasibleSet`,
  `exists_isMinOn_flatnessObj_feasibleSet`) explicitly assume `0 ≤ energyReq`, `0 ≤ maxRate`, and
  `0 ≤ co2` where required.
- **Maximum-cardinality depot matching**: Section 2.B.1 refers to a "maximal matching" on the
  bipartite bus-to-line compatibility graph while minimizing the number of spare buses in Table I
  and Section 4. `DepotMatching.lean` formalizes this as maximum-cardinality matching
  (`exists_max_depotMatching`), attaining `|B| - hallDeficiency`.

## Module Mapping

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2504_06078.Defs` | §2.A, §2.B.1, §2.B.2 | Core charging instances, feasibility/tightness sets, objectives, peak power, flow network carrier, and bipartite depot graph |
| `Papers.arxiv_2504_06078.FlowReduction` | §2.A.1 (Fig. 1) | Schedule–flow bijections, cost identity, minimum-cost flow TFAE, demand tightening, compactness, and carbon-steering witness |
| `Papers.arxiv_2504_06078.MultiObjective` | §2.A.2, §2.A.3, §3.A | Completing-the-square reduction, auxiliary baseload jobs equivalence, Pareto efficiency, trade-off monotonicity, and trade-off witness |
| `Papers.arxiv_2504_06078.DepotMatching` | §2.A, §2.B.1, §3.A (Table I) | Greedy uncontrolled charging, constructive feasibility criterion, bipartite depot matching via Hall deficiency, and Sunday spare-bus witness |
| `Papers.arxiv_2504_06078.Flexibility` | §2.B.2, §3.A, §3.B | Evaluation metric inequalities, variational and valley-filling optimality characterizations, and shared-grid baseload flexibility witness |
| `Papers.arxiv_2504_06078` | All | Top-level umbrella re-exporting all modules |
