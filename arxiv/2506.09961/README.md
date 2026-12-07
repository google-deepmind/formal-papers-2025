# Optimal Design of Parking Lots with One-Way and Two-Way Lanes (`arXiv:2506.09961v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Authors**: Helen Thomas and Tarun Rambha
- **Title**: *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
- **Journal / Identifier**: *Transportation Research Part B: Methodological*, Volume 214, 2026 (`DOI: 10.1016/j.trb.2026.103587`, `arXiv:2506.09961v3`, https://arxiv.org/abs/2506.09961)
- **Source Files**: `main_v3.tex` and `notation.tex` (CC BY 4.0)

## Source & Attribution

- **Title**: *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
- **Author(s)**: Helen Thomas, Tarun Rambha
- **Copyright**: Copyright © 2026 Helen Thomas, Tarun Rambha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09961 (`arXiv:2506.09961v3`); DOI: https://doi.org/10.1016/j.trb.2026.103587 (*Transportation Research Part B: Methodological*, Volume 214, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: Sections 1–4 (including Remark 2 on joint terminal optimization and Propositions 1–4), Appendix A (*Equivalence of formulations*, Theorem 1 and the sharp repaired Theorem 2), and Appendix B (*Practical considerations*, covering turn restrictions, multi-terminal reductions, and obstacle/canopy placement) of `arXiv:2506.09961v3`. This covers all MIP and branch-and-cut formulations `(1)–(45)`, total unimodularity and Hoffman–Kruskal integrality theorems, Menger and Hoffman flow-cut connectivity equivalences, valid inequalities, separation subroutines, Benders subproblems and dual cones, non-vacuity and separation witnesses, formal disproofs of the literal unrelaxed Theorem 2 equivalence in `V3OneWayWitnesses.lean`, and verified counterexamples plus sharp repairs for statement discrepancies in the compiled LaTeX source (see `## Formalization Notes`).
- **Refuted claim**: The literal equivalence asserted by the second theorem of Appendix A (`main_v3.tex:1460–1462`, denoted Theorem 2 below) between the original one-way flow-MIP projection $\mathcal{F}^{\textsc{flow}}_{\textsc{1W}}$ (which retains `(22)–(23)` lower bounds $z \le f, g$) and $\mathcal{F}^{\textsc{CCC}}_{\textsc{1W}}$ is false under all standing hypotheses and is formally refuted (see `## Formalization Notes`). Its sharp upper-bound-only counterpart $\mathcal{F}^{\textsc{flow, ub}}_{\textsc{1W}} \leftrightarrow \mathcal{F}^{\textsc{CCC}}_{\textsc{1W}}$ is proved in `BendersOneWayEquiv.lean`.
- **Outside formalization scope**: Section 5 (*Experiments*) and Appendix C (*Additional results*), which report empirical Python 3.10 / CPLEX 22.1.1 / NetworkX computational benchmarks across 325 parking lots from New York City (NYC) Open Data.

## Summary of Formalized Results

### 1. Grid Geometry, Single-Purpose, Accessibility, and Terminal Optimization (Sections 2.1–2.5 & Remark 2)

- `Papers.arxiv_2506_09961.GridLot` and `Papers.arxiv_2506_09961.LayoutAssignment` (`LotGeometry.lean`) model an arbitrary $\mu \times \nu$ rasterized parking lot with stall width $\omega$, stall length $\ell$, driving-field width $\delta$, blocked cells $B$, existing driveways $Q$, entrance $(p, q)$, and exit $(r, s)$, together with admissibility predicates `Papers.arxiv_2506_09961.GridLot.TwoWayAdmissible` and `Papers.arxiv_2506_09961.GridLot.OneWayAdmissible`.
- Rectangular cell footprints (`Papers.arxiv_2506_09961.GridLot.park0Cells`, `Papers.arxiv_2506_09961.GridLot.park90Cells`, `Papers.arxiv_2506_09961.GridLot.driveCells`), valid anchor sets (`Papers.arxiv_2506_09961.GridLot.validPark0`, `Papers.arxiv_2506_09961.GridLot.validPark90`, `Papers.arxiv_2506_09961.GridLot.validDrive`), inverse covering sets (`Papers.arxiv_2506_09961.GridLot.invPark0`, `Papers.arxiv_2506_09961.GridLot.invPark90`, `Papers.arxiv_2506_09961.GridLot.invDrive`), shorter-edge access neighborhoods (`Papers.arxiv_2506_09961.GridLot.park0Neighbors`, `Papers.arxiv_2506_09961.GridLot.park90Neighbors`), and the induced driving grid graph $G = (D, A)$ (`Papers.arxiv_2506_09961.GridLot.driveSimpleGraph`, `Papers.arxiv_2506_09961.GridLot.driveDigraph`, `Papers.arxiv_2506_09961.GridLot.driveAdjSet`, `Papers.arxiv_2506_09961.GridLot.gridArcs`) are constructed canonically on `Combinatorics.Grid.rectGridGraph`.
- In `LotConstraints.lean`, `Papers.arxiv_2506_09961.GridLot.singlePurposeNonzero_of_disagg` proves `(3) → (2)` on arbitrary real assignments, `Papers.arxiv_2506_09961.GridLot.singlePurposeDisagg_iff_of_binary` proves `(1) ∧ (3) ↔ (1) ∧ (2)` on binary assignments `(12)–(14)` (`Papers.arxiv_2506_09961.GridLot.BinaryLayout`), `Papers.arxiv_2506_09961.GridLot.disjoint_active_cells_of_singlePurpose` derives mutual geometric cell disjointness of active stalls and driving fields, `Papers.arxiv_2506_09961.sec23Lot_park0Neighbors_six_six` and `Papers.arxiv_2506_09961.sec23Lot_park90Neighbors_six_six` verify the Section 2.3 `(6, 6)` neighbor example on `Papers.arxiv_2506_09961.sec23Lot`, and `Papers.arxiv_2506_09961.exists_unitBox_singlePurposeNonzero_not_disagg` exhibits strict LP tightening of `(3)` over `(2)` on fractional `[0, 1]` relaxations (`Papers.arxiv_2506_09961.GridLot.UnitBoxLayout`).
- In `TerminalOptimization.lean`, Remark 2 (`main_v3.tex:620–645`) is formalized for joint terminal placement: `Papers.arxiv_2506_09961.GridLot.withEntrance`, `Papers.arxiv_2506_09961.GridLot.withEntranceExit`, `Papers.arxiv_2506_09961.GridLot.OptimizedEntranceTwoWay` (`Papers.arxiv_2506_09961.GridLot.exists_optimizedEntranceTwoWay_iff`), and `Papers.arxiv_2506_09961.GridLot.OptimizedEntranceExitOneWay` (`Papers.arxiv_2506_09961.GridLot.optimizedEntranceExitOneWay_exists_disjoint_terminals`, `Papers.arxiv_2506_09961.GridLot.optimizedEntranceExitOneWay_of_oneWayMIPFeasible`).

### 2. Two-Way Flow, TU Integrality, Branch-and-Cut, and Appendix A Theorem 1 (Sections 2.4, 4.1 & Appendix A)

- In `TwoWayFlow.lean`, `Papers.arxiv_2506_09961.GridLot.outflow_entrance_eq_zero` proves the Section 2.4 conservation identity that all arc flows emerging from the entrance vanish, while `Papers.arxiv_2506_09961.GridLot.twoWayConnectivity_exists_iff_entranceConnected` and `Papers.arxiv_2506_09961.GridLot.twoWayConnectivity_exists_iff_exists_integral` prove that feasible real (and equivalently integral) flows `(6)–(9), (15)` exist if and only if every active driving anchor connects to `(p, q)` inside active driveways (`Papers.arxiv_2506_09961.GridLot.EntranceConnected`).
- In `TwoWayIntegrality.lean`, `Papers.arxiv_2506_09961.GridLot.twoWayFlowMatrix_isTotallyUnimodular`, `Papers.arxiv_2506_09961.GridLot.extremePoints_twoWayFlowPolyhedron_subset_intPoints`, `Papers.arxiv_2506_09961.GridLot.integerHull_twoWayFlowPolyhedron_eq`, `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_twoWayMIP`, and `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_twoWayMIPLit` establish total unimodularity (via `PaperLib.Optimization.IntegerProgramming.TotalUnimodularity`), Hoffman–Kruskal extreme-point and integer-hull exactness for `Papers.arxiv_2506_09961.GridLot.twoWayFlowPolyhedron`, and integral-flow attainment at every optimal continuous-flow two-way MIP solution.
- In `TwoWayBranchCut.lean`, `Papers.arxiv_2506_09961.GridLot.twoWayVertexCut_iff_entranceConnected` and `Papers.arxiv_2506_09961.GridLot.twoWayBranchCutFeasible_iff_exists_flow` establish exact equivalence between the two-way flow MIP `(1), (3)–(9), (11)–(15)` (`Papers.arxiv_2506_09961.GridLot.TwoWayMIPFeasible`) and the flow-free vertex-cut formulation `(1), (3)–(5), (11)–(14), (29)` (`Papers.arxiv_2506_09961.GridLot.TwoWayBranchCutFeasible`). `strongVertexCut_valid`, `forwardHop_valid`, `reverseHop_valid`, `essentialTwoWaySep`, `exists_minSeparator_separationCut`, and `exists_essentialMinSeparator_separationCut` formalize strengthened cuts `(31)`, bidirectional hops `(32)`, and Menger-based contraction cut separation `(33)`.
- In `BendersTwoWay.lean` and `BendersTwoWayEquiv.lean`, Propositions 1–3 (`proposition1_twoWayAggregateCut`, `proposition2_twoWayVertexCut_of_flow`, `proposition3_twoWayStrongVertexCut_of_flow`), formulation $\mathcal{F}^{\textsc{CCC}}_{\textsc{2W}}$ (`Papers.arxiv_2506_09961.GridLot.TwoWayCCCFeasible`), the Appendix A two-way Benders subproblem (`TwoWayBendersSubproblem`), the corrected dual cone (`TwoWayDualCone`), weak duality (`twoWayBenders_weakDuality`), dual rays `E₁–E₄` (`twoWayDualRayE1`..`twoWayDualRayE4`), extreme-ray proof `twoWayDualRayE3_isExtreme`, and Theorem 1 (`Papers.arxiv_2506_09961.GridLot.theorem1_twoWayFlow_iff_twoWayCCC`) are formalized.

### 3. One-Way Flow, TU Integrality, Branch-and-Cut, and Appendix A Theorem 2 (Sections 3, 4.2 & Appendix A)

- In `OneWayFlow.lean`, `Papers.arxiv_2506_09961.GridLot.inflow_outflow_oneway` proves `(21)`; `oneWayConnectivity_implies_flowTailHead` proves big-`M` arc-bound redundancy `(8)–(9)` and `(18)–(19)` under `(22)–(25)`; and `dir_eq_one_iff_flows_pos`, `outflow_entrance_dir_eq_zero`, `inflow_exit_dir_eq_zero`, `two_le_active_neighbors_of_active`, and `oneWayConnectivity_implies_directedConnected` formalize synchronized positive flows, vanishing terminal boundary arcs, interior dead-end exclusion, and directed connectivity (`OneWayDirectedConnected`).
- In `OneWayIntegrality.lean`, `oneWayExitMatrix_isTotallyUnimodular`, `integerHull_oneWayFlowDirPolyhedron_eq`, `integerHull_oneWayExitDirPolyhedron_eq`, `oneWayConnectivity_exists_iff_forall_cut`, `oneWayConnectivity_exists_iff_exists_integral`, `exists_integral_optimal_oneWayMIP`, and `exists_integral_optimal_oneWayMIPLit` establish total unimodularity for both commodities, integer-hull exactness, exact Hoffman cut equivalence, and integral-flow attainment.
- In `OneWayBranchCut.lean`, `oneWayEdgeCuts_iff_directedConnected`, `oneWayEdgeCuts_iff_unrestricted`, `oneWayBranchCut_implies_twoWayVertexCut`, `oneWayMIPFeasible_implies_branchCutFeasible`, `z_exit_entrance_eq_zero_of_three_le_card`, `oneWay_validInequalities_of_directed`, `strongOneWayEntranceEdgeCut_valid`, `strongOneWayExitEdgeCut_valid`, `exists_minWeightedEdgeCut_entrance`, and `exists_minWeightedEdgeCut_exit` formalize `(34)–(35)`, `(38)–(45)`, and weighted edge-cut separation.
- In `BendersOneWay.lean`, `BendersOneWayDual.lean`, and `BendersOneWayEquiv.lean`, Proposition 4 (`proposition4_oneWayEdgeCuts_of_flow`, `(36)–(37)`), formulation $\mathcal{F}^{\textsc{CCC}}_{\textsc{1W}}$ (`OneWayCCCFeasible`, `oneWayCCCFeasible_iff_branchCutFeasible`), entrance–exit symmetry (`reverseLot_oneWayMIPFeasible_iff`, `reverseLot_stallCount`), the upper-bound-only flow formulation $\mathcal{F}^{\textsc{flow, ub}}_{\textsc{1W}}$ (`OneWayMIPUBFeasible`), Appendix A entrance/exit Benders subproblems (`OneWayEntranceBendersSubproblem`, `OneWayExitBendersSubproblem`), the corrected exit dual cone (`OneWayExitDualCone`), weak duality, dual rays `F₁–F₄` (`oneWayExitDualRayF1`..`oneWayExitDualRayF4`), extreme-ray proof `oneWayExitDualRayF3_isExtreme`, and sharp repaired Theorem 2 (`Papers.arxiv_2506_09961.GridLot.theorem2_oneWayFlowUB_iff_oneWayCCC`) are formalized.

### 4. Practical Extensions and Witnesses (Appendix B & Witnesses)

- `TurnRestrictions.lean` formalizes Appendix B (`sec:practical_considerations`) turn restrictions: non-overlapping `δ`-hop digraph (`twoWayDeltaHopDigraph`, `disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph`), $(\delta - 1) \times (\delta - 1)$ corner blocks (`TwoWayTurnCornerBlock`), two-way diagonal/sharp turn restrictions (`TwoWayTurnDiagonal`, `TwoWayTurnSharp`), and one-way opposite-overlap and sharp-turn exclusions (`OneWayOppositeOverlap`, `OneWaySharpTurn`).
- `MultiTerminal.lean` formalizes Appendix B connected and potentially disconnected multi-terminal formulations (`MultiConnectedTwoWay`, `MultiConnectedOneWay`, `MultiDisconnectedTwoWayVertexCut`, `MultiDisconnectedOneWayCut`) and cut-to-path equivalences (`multiTwoWayDummyVertexCut_iff_exists_terminal_path`, `multiOneWayDummy_connected_iff_exists_original`, `multiOneWayDummyCuts_iff_exists_original`).
- `ObstaclePlacement.lean` formalizes Appendix B obstacle and vegetated canopy placement (`main_v3.tex:1664–1737`), including fixed corral stalls (`FixedCorralStalls`, `netStallCount`), canopy coupling (`CanopyAssignment`, `CanopyLowerBound`, `CanopyUpperBound`, `eq:canopy1`–`eq:canopy2`), regulatory minimum coverage (`CanopyRegulatory`, `eq:regulatory`), island disjointness (`disjoint_plantIslands_of_singlePurposeObstacle`), and continuous-to-binary canopy rounding (`exists_binary_canopy_of_continuous`).
- `WitnessHelpers.lean`, `Witnesses.lean`, `AppendixAWitnesses.lean`, `ErrataWitnesses.lean`, `V3TwoWayWitnesses.lean`, and `V3OneWayWitnesses.lean` provide non-vacuity witnesses, qualitative separations, formal disproofs of literal Theorem 2, and counterexamples to the remaining source statement discrepancies documented below.

## Module Mapping

| Source section | Lean file (module) | Summary |
| :--- | :--- | :--- |
| Root export | `Papers/arxiv_2506_09961.lean` (`Papers.arxiv_2506_09961`) | Public entry module re-exporting all 23 submodules |
| Sec. 1–2.3, Table 1 | `Papers/arxiv_2506_09961/LotGeometry.lean` (`Papers.arxiv_2506_09961.LotGeometry`) | `GridLot`, `LayoutAssignment`, neighbor sets `N⁰`/`N⁹⁰`, grid digraph `G = (D, A)` |
| Sec. 2.2–2.5, `(1)`–`(5)`, `(10)`–`(14)` | `Papers/arxiv_2506_09961/LotConstraints.lean` (`Papers.arxiv_2506_09961.LotConstraints`) | Objective, variable domains, single-purpose, accessibility, `(6, 6)` benchmark |
| Sec. 2.4, `(6)`–`(15)` | `Papers/arxiv_2506_09961/TwoWayFlow.lean` (`Papers.arxiv_2506_09961.TwoWayFlow`) | Two-way flow MIP, zero entrance outflow, connectivity equivalence |
| Sec. 2.4 prose | `Papers/arxiv_2506_09961/TwoWayIntegrality.lean` (`Papers.arxiv_2506_09961.TwoWayIntegrality`) | Two-way incidence TU, integer-hull exactness, and optimal integral flows |
| Sec. 4.1, `(29)`–`(33)` | `Papers/arxiv_2506_09961/TwoWayBranchCut.lean` (`Papers.arxiv_2506_09961.TwoWayBranchCut`) | Two-way B&C, shrunk essential separators, strong/hop cuts, Menger separation |
| Sec. 4.1, App. A (Thm. 1) | `Papers/arxiv_2506_09961/BendersTwoWay.lean` (`Papers.arxiv_2506_09961.BendersTwoWay`) | Propositions 1–3 (`(30)`–`(31)`), `F^{CCC}_{2W}`, two-way Benders dual cone and rays `E₁–E₄` |
| App. A (Thm. 1) | `Papers/arxiv_2506_09961/BendersTwoWayEquiv.lean` (`Papers.arxiv_2506_09961.BendersTwoWayEquiv`) | `E₃` extremality, layer-cake cut characterization, Theorem 1 equivalence |
| Sec. 3, `(16)`–`(28)` | `Papers/arxiv_2506_09961/OneWayFlow.lean` (`Papers.arxiv_2506_09961.OneWayFlow`) | One-way flow MIP, dead-end exclusion, directed connectivity |
| Sec. 3.2 prose | `Papers/arxiv_2506_09961/OneWayIntegrality.lean` (`Papers.arxiv_2506_09961.OneWayIntegrality`) | Exit-flow incidence TU, integer-hull exactness, optimal integral flows, Hoffman cut equivalence |
| Sec. 4.2, `(34)`–`(35)`, `(40)`–`(45)` | `Papers/arxiv_2506_09961/OneWayBranchCut.lean` (`Papers.arxiv_2506_09961.OneWayBranchCut`) | One-way B&C, valid inequalities, weighted edge-cut separation |
| Sec. 4.2, App. A (Prop. 4) | `Papers/arxiv_2506_09961/BendersOneWay.lean` (`Papers.arxiv_2506_09961.BendersOneWay`) | Proposition 4 (`(36)`–`(37)`), `F^{CCC}_{1W}` (`(38)`–`(39)`), upper-bound relaxation `F^{flow, ub}_{1W}` |
| Sec. 3.1, App. A (dual) | `Papers/arxiv_2506_09961/BendersOneWayDual.lean` (`Papers.arxiv_2506_09961.BendersOneWayDual`) | Entrance–exit `reverseLot` symmetry, one-way Benders subproblems, dual cone, rays `F₁–F₄` |
| App. A (Thm. 2 repaired) | `Papers/arxiv_2506_09961/BendersOneWayEquiv.lean` (`Papers.arxiv_2506_09961.BendersOneWayEquiv`) | `F₃` extremality and sharp repaired Theorem 2 equivalence (`OneWayMIPUBFeasible ↔ OneWayCCCFeasible`) |
| Sec. 3.2, Remark 2 | `Papers/arxiv_2506_09961/TerminalOptimization.lean` (`Papers.arxiv_2506_09961.TerminalOptimization`) | Joint entrance and entrance–exit location optimization extensions |
| Appendix B (turns) | `Papers/arxiv_2506_09961/TurnRestrictions.lean` (`Papers.arxiv_2506_09961.TurnRestrictions`) | Two-way corner/diagonal/sharp turns and one-way overlap/sharp turns |
| Appendix B (terminals) | `Papers/arxiv_2506_09961/MultiTerminal.lean` (`Papers.arxiv_2506_09961.MultiTerminal`) | Connected and dummy-arc disconnected multi-terminal formulations |
| Appendix B (obstacles) | `Papers/arxiv_2506_09961/ObstaclePlacement.lean` (`Papers.arxiv_2506_09961.ObstaclePlacement`) | Corral obstacle models and vegetated tree-canopy placement formulation |
| Shared witnesses | `Papers/arxiv_2506_09961/WitnessHelpers.lean` (`Papers.arxiv_2506_09961.WitnessHelpers`) | Shared grid-layout, accessibility, and directed-chain witness combinators |
| Sec. 2–4 witnesses | `Papers/arxiv_2506_09961/Witnesses.lean` (`Papers.arxiv_2506_09961.Witnesses`) | Non-vacuity and qualitative separation witnesses for Sections 2–4 |
| Appendix B witnesses | `Papers/arxiv_2506_09961/AppendixAWitnesses.lean` (`Papers.arxiv_2506_09961.AppendixAWitnesses`) | Non-vacuity witnesses for Appendix B turn restrictions and multi-terminal extensions |
| Sec. 2.2, 4.2, 4.2.1, 4.2.2 | `Papers/arxiv_2506_09961/ErrataWitnesses.lean` (`Papers.arxiv_2506_09961.ErrataWitnesses`) | Verified counterexamples for compiled-source statement discrepancies |
| App. A/B & Rem. 2 witnesses | `Papers/arxiv_2506_09961/V3TwoWayWitnesses.lean` (`Papers.arxiv_2506_09961.V3TwoWayWitnesses`) | Two-way Benders dual counterexamples and non-vacuity for `BendersTwoWay`, Remark 2, and canopy |
| App. A/B one-way witnesses | `Papers/arxiv_2506_09961/V3OneWayWitnesses.lean` (`Papers.arxiv_2506_09961.V3OneWayWitnesses`) | Disproofs of literal Theorem 2, one-way Benders non-vacuity, dual and obstacle counterexamples |

## Formalization Notes

Nine statement discrepancies were identified across the compiled LaTeX source (`main_v3.tex`, `arXiv:2506.09961v3`), including the counterexamples to literal Appendix A Theorem 2 below. Each item records the exact compiled source location, supplies a verified counterexample on an admissible `Papers.arxiv_2506_09961.GridLot`, and identifies the corresponding sharp repaired declaration.

Note on equation numbering: `main_v3.tex` contains **45** numbered equations across Sections 2–4 (`(1)`–`(45)`), followed by labelled equations in Appendix A and Appendix B. Specifically, in `main_v3.tex`: `(29)` is `eq:cutconstraints` (line 703), `(30)` is `eq:aggregate_two_way` (line 712), `(31)` is `eq:strongcutconstraints` (line 753; the `F^{CCC}_{2W}` objective/sub-references at lines 751–752 are unnumbered), `(32)` is `eq:hop1` (line 825), `(33)` is `eq:strongcutconstraints_feasibility` (line 891), `(34)–(35)` are `eq:cutconstraint_entrance`–`exit` (lines 996–997), `(36)–(37)` are `eq:aggregate_vi_1w_a`–`b` (lines 1011, 1019), `(38)–(39)` are `eq:cutconstraint_entrance_strengthened`–`exit_strengthened` (lines 1030–1031; `F^{CCC}_{1W}` at lines 1026–1029 is unnumbered), `(40)–(43)` are the dead-end inequalities (`eq:one_neigbhor`–`eq:inflow_count_singlelane`, lines 1045–1054), and `(44)–(45)` are the strengthened weighted edge cuts (`eq:strongedgecutconstraints1`–`2`, lines 1090, 1095).

### 1. Section 2.2 (lines 418–420): Disaggregate constraint `(3)` does not capture `(1)` when $|\mathcal{D}_{ij}| = 0$

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Section 2.2, lines 418–420 (equation `(3)`), and the formulation cross-references in `(10)–(15)` (line 489), `(27)–(28)` (line 593), `F^{CCC}_{2W}` (line 752), and `F^{CCC}_{1W}` (line 1027).
- **Statement discrepancy**: Following `(3)`, line 418 states that `(3)` *"also captures `(1)` since the first term on the left-hand side does not contain the $y$ variable if $|\mathcal{D}_{ij}| = 0$,"* and subsequent formulations omit `(1)`. Because `(3)` quantifies universally over $(m, n) \in \mathcal{D}_{ij}$, when $(i, j) \in L \setminus B$ satisfies $\mathcal{D}_{ij} = \emptyset$, `(3)` holds vacuously and fails to exclude overlapping parking stalls.
- **Lean counterexample (`ErrataWitnesses.lean`)**: `Papers.arxiv_2506_09961.section22_disagg_fails_singlePurposeZero` exhibits an obstructed $4 \times 4$ admissible lot satisfying all four literal predicates (`TwoWayMIPFeasibleLit`, `TwoWayBranchCutFeasibleLit`, `OneWayMIPFeasibleLit`, `OneWayBranchCutFeasibleLit`) while violating `SinglePurposeZero` (`(1)`).
- **Sharp repair (`LotConstraints.lean`)**: Retain `(1)` alongside `(3)` via `Papers.arxiv_2506_09961.GridLot.SinglePurpose` (`SinglePurposeZero ∧ SinglePurposeDisagg`), yielding `(1) ∧ (3) ↔ (1) ∧ (2)` (`singlePurposeDisagg_iff_of_binary`) and cell-disjointness (`disjoint_active_cells_of_singlePurpose`).

### 2. Section 4.2 (line 928): Direct entrance–exit arcs cannot always be removed when $|D^{\mathrm{act}}| = 2$

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Section 4.2 (`sec:one-way-branch-and-cut`), line 928.
- **Statement discrepancy**: Line 928 claims direct arcs between entrance and exit can always be removed from $G$. When $|D^{\mathrm{act}}| = 2$ (no interior driving cell), removing `(exit, entrance)` forces an extra active driving cell and strictly lowers the maximum stall count.
- **Lean counterexamples (`ErrataWitnesses.lean`)**: `Papers.arxiv_2506_09961.section42_directExitEntranceArc_needed` and `Papers.arxiv_2506_09961.section42_arcRemoval_forces_zeroStalls` on a $2 \times 3$ one-way admissible lot (`stallCount = 2` with `z.dir (L.exit, L.entrance) = 1`, vs. `stallCount = 0` when forbidden).
- **Sharp repair (`OneWayBranchCut.lean`)**: `Papers.arxiv_2506_09961.GridLot.z_exit_entrance_eq_zero_of_three_le_card` proves `z_{(p,q),(r,s)} = 0` unconditionally under `OneWayConnectivity` (with `L.entrance ≠ L.exit`), and proves `z_{(r,s),(p,q)} = 0` whenever `3 ≤ |D^{act}|`.

### 3. Section 4.2.1 (lines 1044–1045, `(40)`): Dead-end constraint `(40)` omits terminals from the exclusion set

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Section 4.2.1 (`sec:vis_one_way`), lines 1044–1045 (`eq:one_neigbhor`, `(40)`), compared with `(41)` (`eq:at_least_two_neigbhors`, lines 1046–1047) and `(27)` (`eq:entrance_exit_driveways`, line 596).
- **Statement discrepancy**: `(40)` applies $y_{ij} = 0$ over all $(i, j) \in D$ with $|D_{ij}| = 1$, contradicting `(27)` ($y_{pq} = y_{rs} = 1$) whenever a terminal has grid degree `1`.
- **Lean counterexample (`ErrataWitnesses.lean`)**: `Papers.arxiv_2506_09961.section421_oneWayDeadEndZeroLit_false` constructs a feasible $3 \times 4$ lot (`stallCount = 2`) where `FixedOneWayDrive` and literal `OneWayDeadEndZeroLit` are contradictory.
- **Sharp repair (`OneWayBranchCut.lean`)**: Restrict `(40)` to `D \ {L.entrance, L.exit}` (`Papers.arxiv_2506_09961.GridLot.OneWayDeadEndZero`), verified valid in `oneWay_validInequalities_of_directed` and `oneWay_validInequalities_of_branchCut`.

### 4. Section 4.2.2 (lines 1088, 1093, `(44)–(45)`): Reversed auxiliary terminal orientations in strengthened edge-cut separation

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Section 4.2.2 (`sec:disc_infeasible_one_way`), lines 1088 and 1093 (`eq:strongedgecutconstraints1`, `eq:strongedgecutconstraints2`, `(44)–(45)`).
- **Statement discrepancy**: Line 1088 links the super-source to $D^{\mathrm{int}}_{pq}$ and $D^{\mathrm{int}} \setminus D^{\mathrm{int}}_{pq}$ to the super-sink, whereas `(44)` sums arcs from $W'_{pq}$ into $W_{pq}$. Symmetrically, line 1093 links the super-source to $D^{\mathrm{int}} \setminus D^{\mathrm{int}}_{rs}$ and $D^{\mathrm{int}}_{rs}$ to the super-sink, whereas `(45)` sums arcs from $W_{rs}$ into $W'_{rs}$. Under those reversed prose orientations, a single forward bridge forces every cut weight $\ge M$.
- **Lean counterexample (`ErrataWitnesses.lean`)**: `Papers.arxiv_2506_09961.section422_reversedCutOrientation_fails` on a $4 \times 4$ one-way admissible lot with two directed 4-cycles joined by a forward bridge.
- **Sharp repair (`OneWayBranchCut.lean`)**: `exists_minWeightedEdgeCut_entrance` and `exists_minWeightedEdgeCut_exit` orient the two auxiliary cut problems correctly and guarantee cut weight strictly below $M$.

### 5. Appendix A (`eq:sp_dual_3`, `main_v3.tex:1360`): Two-way Benders dual constraint omits `+ α_{ij}`

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Appendix A (`sec:equivalence`), line 1360 (`eq:sp_dual_3`).
- **Statement discrepancy**: For arcs $((i, j), (p, q)) \in A$, `eq:sp_dual_3` states $\alpha_{pq} + \beta_{ij,pq} \ge 0$, omitting $+\alpha_{ij}$ (`eq:sp_dual_1` with the `(p, q)` sign flip). Because $\alpha_{ij} \le 0$ (`eq:sp_dual_4`), dropping $+\alpha_{ij}$ strictly relaxes the dual constraint and breaks weak duality for primal feasible flows entering `(p, q)`.
- **Lean counterexample (`V3TwoWayWitnesses.lean`)**: `Papers.arxiv_2506_09961.appendixA_literalDual_weakDuality_fails` exhibits a primal feasible flow with negative dual objective under `Papers.arxiv_2506_09961.GridLot.TwoWayDualConeLit`.
- **Sharp repair (`BendersTwoWay.lean`)**: `Papers.arxiv_2506_09961.GridLot.TwoWayDualCone` restores `0 ≤ d.alpha e.1 + d.alpha L.entrance + d.beta e` and recovers `twoWayBenders_weakDuality`.

### 6. Appendix A (`main_v3.tex:1371–1381`): Two-way dual extreme-ray list `E₁ ∪ E₂ ∪ E₃` omits `E₄`

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Appendix A (`sec:equivalence`), lines 1371–1381.
- **Statement discrepancy**: The proof of Theorem 1 states that the extreme directions of the dual cone are $E_1 \cup E_2 \cup E_3$. However, elements of $E_4$ (taking $\alpha_{pq} = 1$, $\alpha_u = -1$ on $S \subseteq D \setminus \{(p, q)\}$, and $\beta_{uv} = 1$ on arcs from $S$ into $(D \setminus S) \setminus \{(p, q)\}$) belong to the corrected cone `TwoWayDualCone` (`0 ≤ -1 + 1 + 0` on incoming arcs to `(p, q)`) and lie outside the conic hull of $E_1 \cup E_2 \cup E_3$ (satisfying `E₃(S) + E₁ = E₄(S) + ∑ E₂` while `E₄(S)` itself directly defines a valid cut `0 ≤ twoWayDualObj vars M (twoWayDualRayE4 S)` whenever `y_{pq} = 1` and `y ≥ 0`, proved in `twoWayDualObj_twoWayDualRayE4_nonneg`, so Theorem 1 itself holds).
- **Lean counterexample (`V3TwoWayWitnesses.lean`)**: `Papers.arxiv_2506_09961.appendixA_correctedDual_not_in_cone_E1E2E3`.
- **Sharp repair (`BendersTwoWay.lean`, `BendersTwoWayEquiv.lean`)**: Define `twoWayDualRayE4` (`twoWayDualRayE4_mem_cone`) and prove `theorem1_twoWayFlow_iff_twoWayCCC` directly via `twoWayDualObj_nonneg_iff_simplifiedCut` without assuming $E = E_1 \cup E_2 \cup E_3$.

### 7. Appendix A Theorem 2 (`main_v3.tex:1460–1462`): Literal one-way equivalence `F^{flow}_{1W} ↔ F^{CCC}_{1W}` fails

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Appendix A (`sec:equivalence`), lines 1460–1462.
- **Statement discrepancy**: The unlabelled second theorem in `sec:equivalence` claims that the integer `(x, y, z)`-feasible regions of $\mathcal{F}^{\textsc{flow}}_{\textsc{1W}}$ (`Papers.arxiv_2506_09961.GridLot.OneWayMIPFeasible`) and $\mathcal{F}^{\textsc{CCC}}_{\textsc{1W}}$ (`Papers.arxiv_2506_09961.GridLot.OneWayCCCFeasible`) coincide. However, `(22)–(23)` (`OneWayFlowDirectionBounds` and `OneWayExitDirectionBounds`) enforce $z_{ij,kl} \le f_{ij,kl}$ and $z_{ij,kl} \le g_{ij,kl}$, whereas the Appendix A Benders subproblems (`main_v3.tex:1467–1470, 1488–1491`) drop those lower bounds. Under `OneWayCCCFeasible`, activating an arc leaving the entrance ($z_{(p,q),v} = 1$) or two arcs leaving the exit ($\mathrm{outdeg}_z(r, s) \ge 2$) remains cut-feasible while violating $f_{(p,q),v} = 0$ or the unit exit out-degree bound in `OneWayMIPFeasible`.
- **Lean disproofs & standing-hypothesis non-vacuity (`V3OneWayWitnesses.lean`)**: Negated by `Papers.arxiv_2506_09961.theorem2_literalOneWayEquiv_false` and `Papers.arxiv_2506_09961.theorem2_literalOneWayEquiv_branchingExit_false`, with standing-hypothesis non-vacuity `Papers.arxiv_2506_09961.bendersOneWay_nonvacuous`.
- **Sharp repair (`BendersOneWayEquiv.lean`)**: `Papers.arxiv_2506_09961.GridLot.theorem2_oneWayFlowUB_iff_oneWayCCC` (and `theorem2_oneWayFlowUBLit_iff_oneWayCCCLit`) establish the exact equivalence for the upper-bound-only relaxation $\mathcal{F}^{\textsc{flow, ub}}_{\textsc{1W}}$ (`Papers.arxiv_2506_09961.GridLot.OneWayMIPUBFeasible`).
- **Downstream results not formalized**: The literal equivalence claiming every `(vars, z)` in `OneWayCCCFeasible` extends to `(f, g)` in `OneWayMIPFeasible` with `(22)–(23)` retained verbatim (depends on the Appendix A `sec:equivalence` claim at `main_v3.tex:1460–1462`). Every other claim in Sections 1–4 and Appendices A–B is sound and formalized.

### 8. Appendix A (`eq:sp_dual_1w_8`, `main_v3.tex:1501, 1506–1516`): One-way exit dual constraint omits `+ π_{kl}` and `F₁ ∪ F₂ ∪ F₃` omits `F₄`

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Appendix A (`sec:equivalence`), lines 1501 (`eq:sp_dual_1w_8`) and 1506–1516.
- **Statement discrepancies**: Symmetrically to items 5 and 6, `eq:sp_dual_1w_8` writes $\pi_{rs} + \xi_{rs,kl} \ge 0$ instead of $\pi_{rs} + \pi_{kl} + \xi_{rs,kl} \ge 0$ (since $-\pi_{kl} \ge 0$ for $(k, l) \ne (r, s)$), breaking weak duality; and the corrected cone `OneWayExitDualCone` admits the exit-lifted rays `oneWayExitDualRayF4` (`F₄`) outside the conic hull of `F₁ ∪ F₂ ∪ F₃`.
- **Lean counterexamples (`V3OneWayWitnesses.lean`)**: `Papers.arxiv_2506_09961.appendixA_oneWayLiteralDual_weakDuality_fails` and `Papers.arxiv_2506_09961.appendixA_oneWayCorrectedDual_not_in_cone_F1F2F3`.
- **Sharp repair (`BendersOneWayDual.lean`)**: `Papers.arxiv_2506_09961.GridLot.OneWayExitDualCone`, `oneWayExitBenders_weakDuality`, and `oneWayExitDualRayF4_mem_cone`.

### 9. Appendix B (`eq:singlepurpose_zero_disaggregate_obstacle`, `main_v3.tex:1712`): Disaggregate obstacle constraint omits `SinglePurposeObstacleZero` when $|\mathcal{D}_{ij}| = 0$

- **Compiled source location (`arXiv:2506.09961v3`)**: `main_v3.tex`, Appendix B (`sec:practical_considerations`), line 1712 (`eq:singlepurpose_zero_disaggregate_obstacle`).
- **Statement discrepancy**: Exactly as in `(3)`, `eq:singlepurpose_zero_disaggregate_obstacle` quantifies universally over $(m, n) \in \mathcal{D}_{ij}$ and therefore places no restriction on $b_{ij} + \sum x^0 + \sum x^{90}$ when $\mathcal{D}_{ij} = \emptyset$, allowing an obstacle/tree island ($b_{ij} = 1$) to overlap a parking stall.
- **Lean counterexample (`V3OneWayWitnesses.lean`)**: `Papers.arxiv_2506_09961.appendixB_obstacleDisagg_fails_singlePurposeZero`.
- **Sharp repair (`ObstaclePlacement.lean`)**: `Papers.arxiv_2506_09961.GridLot.SinglePurposeObstacle` conjoins `SinglePurposeObstacleZero` (`∀ (i, j) ∈ L \ B, |D_{ij}| = 0 → b_{ij} + ∑ x^0 + ∑ x^{90} ≤ 1`) with `SinglePurposeObstacleDisagg`, yielding `disjoint_plantIslands_of_singlePurposeObstacle`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_09961
```
