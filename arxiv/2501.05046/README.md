# Formalization of `arXiv:2501.05046v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Quantum-Assisted Space Logistics Mission Planning** by Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, and Hao Chen.

## Formalization Notes

The notes below record four statement, table-alignment, penalty-threshold, and arithmetic discrepancies identified in the
compiled source `main.tex` and
`quantumresults.tex` (`arXiv:2501.05046v1`), together with their
formal counterexamples on the paper's multicommodity network-flow and Hamiltonian carriers and the
amended formulations proved in `Papers/arxiv_2501_05046/`.

---

### 1. Single-Unit Piecewise Supply/Demand Formula vs. Multi-Unit Nodal Supply/Demand in Table 1

- **Source location**: `main.tex` (`arXiv:2501.05046v1`),
  Section III.A, unnumbered piecewise display on lines 132–140 versus Equation (2) on line 122,
  Section IV.A Table 1 (lines 183–200), and Table 2 (line 217).
- **Note**:
  Section III.A (lines 133–140) defines the nodal supply/demand parameter by
  $$d_{ki}^t = \begin{cases} L_k, & \text{if } i \text{ is the origin depot for commodity } k \text{ at time } t, \\ -L_k, & \text{if } i \text{ is the destination depot for commodity } k \text{ at time } t, \\ 0, & \text{otherwise (intermediate depots)}. \end{cases}$$
  Restricting $d_{ki}^t$ to $\{+L_k, -L_k, 0\}$ models at most a single unit of commodity $k$ per
  origin or destination slot. In Section IV.A, however, with load sizes $L_1 = 10$ and $L_2 = 20$
  (Table 2, line 217), Table 1 (lines 191–197)
  specifies multi-unit supplies $(+40, +80) = (+4 L_1, +4 L_2)$ at $t = 1$ and
  $(+60, +120) = (+6 L_1, +6 L_2)$ at $t = 2$ at Earth ($N_1$), balanced by multi-unit demands
  $(-20, -40) = (-2 L_1, -2 L_2)$ at $t = 5$ and $(-30, -60) = (-3 L_1, -3 L_2)$ at $t = 6$ at both
  the Lunar Surface ($N_5$) and Mars ($N_7$). Evaluating the literal single-unit formula
  $d_{ki}^t \in \{+L_k, -L_k, 0\}$ on the active origin/destination slots of Table 1 (one origin
  active at $t = 1, 2$ and two destinations active at $t = 5, 6$, or statically across all six steps)
  gives total horizon balance $2 L_k - 4 L_k = -2 L_k < 0$ (or $6 L_k - 12 L_k = -6 L_k < 0$), for
  which no nonnegative flow can satisfy Equation (2).
- **Formal counterexamples**:
  - `Papers.arxiv_2501_05046.unitSupplyDemand_ne_table1SupplyDemand`,
    `Papers.arxiv_2501_05046.sum_space_unitSupplyDemand_neg`,
    `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_space_unitSupplyDemand`, and
    `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_static_unitSupplyDemand`
    (`Papers/arxiv_2501_05046/SpaceNetworkData.lean` and `Papers/arxiv_2501_05046/SpaceCaseStudy.lean`), proved universally for every route-cost
    assignment `deltaV : SpaceDepot × SpaceDepot → ℝ` via
    `Papers.arxiv_2501_05046.not_exists_isMCNFFeasible_of_sum_supplyDemand_neg`
    (`Papers/arxiv_2501_05046/Formulation.lean`).
- **Formalized statement**:
  - `Papers.arxiv_2501_05046.multiUnitSupplyDemand` (`Papers/arxiv_2501_05046/Formulation.lean`)
    and `Papers.arxiv_2501_05046.table1SupplyDemand`
    (`Papers/arxiv_2501_05046/SpaceNetworkData.lean` and `Papers/arxiv_2501_05046/SpaceCaseStudy.lean`) express $d_{ki}^t = u_{ki}^t \cdot L_k$ for
    integer unit multiplicities $u_{ki}^t \in \mathbb{Z}$ (recovering `unitSupplyDemand` when
    $u_{ki}^t \in \{+1, 0, -1\}$ via `unitSupplyDemand_eq_multiUnitSupplyDemand`), matching all 84
    entries of Table 1 with balanced horizon sum `sum_table1SupplyDemand` and admitting feasible and
    optimal schedules (`isMCNFFeasible_diracDeparture`, `isMCNFOptimal_improvedDeparture`).

---

### 2. Table 5 Column Shift on `(N_3, N_6)` and `(N_3, N_4)` and Arrival-vs.-Departure Time Indexing

- **Source location**: `quantumresults.tex`
  (`arXiv:2501.05046v1`), Section IV.B prose on line 24, Table 4 (lines 93–109),
  Table 5 (lines 114–131), and Table 6 (lines 137–159), relative to Equations (2)–(3) in `main.tex` (lines
  121–127).
- **Note**:
  1. **One-step column shift on `(N_3, N_6)` and `(N_3, N_4)` in Table 5**: In Table 4
     (lines 102–103), routes `(N_3, N_6)` and `(N_3, N_4)` have vehicle
     counts `0, 0, 0, 1, 1, 0` and `0, 0, 0, 2, 1, 0` across `t = 1..6` (so zero vehicles at
     `t = 6`), and Table 6 (lines 146, 148, 153, 155) records `20` units
     of $L_1$ and `40` units of $L_2$ (`60` cargo units) arriving at both $N_4$ and $N_6$ at
     `t = 4`. In printed Table 5 (lines 125–126), however, rows
     `(N_3, N_6)` and `(N_3, N_4)` are shifted right by one column to `0, 0, 0, 0, 60, 90`, placing
     `90` units of cargo at `t = 6` where $z_{ij}^6 \cdot W = 0 \cdot 100 = 0$, incompatible with
     the vehicle capacity inequality Equation (3) and the zero-vehicle post-processing rule on line
     24.
  2. **Arrival-step vs. departure-step indexing across Tables 4–6**: In Equation (2) (`main.tex`
     line 122) with uniform transit delay $\Delta t_{ij} = 1$, flow $x_{ij}^{k, t}$ is indexed by
     departure step $t \in \{1,\dots,5\}$: at $t = 1$, $d_{1, N_1}^1 = 40$ and $d_{2, N_1}^1 = 80$
     require cargo $120 \le 100 \cdot z_{N_1, N_2}^1$, so $z_{N_1, N_2}^1 \ge 2$, whereas Table 4
     lists $0$ at $t = 1$ and records each traversal at its arrival step $t_{\mathrm{arr}} =
     t_{\mathrm{dep}} + 1 \in \{2,\dots,6\}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2501_05046.table5PrintedCargo_violates_table4_capacity` and
    `Papers.arxiv_2501_05046.not_exists_flow_table5PrintedCargo_capacityFeasible`
    (`Papers/arxiv_2501_05046/SpaceNetworkData.lean` and `Papers/arxiv_2501_05046/SpaceCaseStudy.lean`) prove that no commodity flow realizing
    `table5PrintedCargo` can satisfy `IsCapacityFeasible` against `table4Vehicles`.
  - `Papers.arxiv_2501_05046.two_le_vehicles_zero_earth_leo` and
    `Papers.arxiv_2501_05046.not_isMCNFFeasible_unshifted_table4Vehicles`
    (`Papers/arxiv_2501_05046/SpaceNetworkData.lean` and `Papers/arxiv_2501_05046/SpaceCaseStudy.lean`) prove that every departure-indexed feasible
    schedule requires at least `2` vehicles on `(N_1, N_2)` at step `0` (`t = 1`), so unshifted
    `table4Vehicles` is not directly feasible under departure-indexed Equation (2).
- **Amended statements**:
  - Unshifting `(N_3, N_6)` and `(N_3, N_4)` by one step (`table5RestoredCargo`: `0, 0, 0, 60, 90, 0`)
    matches `diracArrivalFlow` (`arcCargoLoad_diracArrivalFlow_eq_table5Restored`), satisfies
    capacity Equation (3) at every route and step against `table4Vehicles`
    (`isCapacityFeasible_diracArrivalFlow_table4`), and reproduces all 84 nodal inventory entries of
    Table 6 (`cumulativeArrivalInventory_diracArrival_eq_table6`).
  - Shifting `table4Vehicles` back by one step (`diracDepartureVehicles = shiftVehiclesLeft
    table4Vehicles`, `shiftVehiclesRight_diracDepartureVehicles`) yields an MCNF-feasible schedule
    (`isMCNFFeasible_diracDeparture`) with identical transportation cost
    (`objectiveCost_diracDeparture_eq_table4`).

---

### 3. Decibel Dynamic-Range Factor of `10` and Variable-Partition Count in Section IV.B

- **Source location**: `quantumresults.tex`
  (`arXiv:2501.05046v1`), Section IV.B, lines 5 and 24.
- **Note**:
  1. Line 5 writes: *"This means that if the ratio is 200, then the dynamic range is
     $\log_{10} 200 \approx 23\text{dB}$."* Without the decibel factor of `10`,
     $\log_{10} 200 = 2 + \log_{10} 2 \approx 2.301 < 7/3$, whereas the decibel formula used for the
     reported values (`23` dB, `30.78` dB, and `25.9` dB on lines 5 and 24) is
     $10 \log_{10}(\max |c| / \min |c|)$ ($10 \log_{10} 200 \approx 23.01$ dB).
  2. Line 5 writes: *"In total, $H(x,z)$ has 116 variables, 89 of which are decision variables and
     29 are slack variables."* Since $89 + 29 = 118 \neq 116$, a `116`-variable set cannot be
     partitioned into disjoint subsets of sizes `89` and `29`.
- **Formal counterexamples**:
  - `Papers.arxiv_2501_05046.bare_log10_200_ne_db` and
    `Papers.arxiv_2501_05046.bare_log10_200_ne_dynamicRangeDb`
    (`Papers/arxiv_2501_05046/HamiltonianEncoding.lean`).
  - `Papers.arxiv_2501_05046.reported_decision_plus_slack_ne_116` and
    `Papers.arxiv_2501_05046.not_exists_disjoint_partition_89_29_of_card_116`
    (`Papers/arxiv_2501_05046/HamiltonianEncoding.lean`).
- **Amended statements**:
  - `Optimization.SimplexPolynomial.dynamicRangeDb` and
    `Optimization.SimplexPolynomial.dynamicRangeDb_pair_one_twoHundred`
    (`PaperLib/Optimization/SimplexPolynomial/Basic.lean`) formalize the guarded decibel dynamic
    range $10 \log_{10}(\max_{x \in S \setminus \{0\}} |x| / \min_{x \in S \setminus \{0\}} |x|)$,
    establishing $23 < \mathrm{dynamicRangeDb}(\{1, 200\}) < 70/3$, scale invariance, and strict
    monotonicity when small nonzero route costs ($\le 0.86$) are adjoined both in the route-cost
    spectrum (`Papers.arxiv_2501_05046.dynamicRangeDb_benchmark_strict_increase`) and across the
    full penalty Hamiltonian coefficient set `mcnfHamiltonianCoeffSet`
    (`Papers.arxiv_2501_05046.dynamicRangeDb_mcnfHamiltonian_strict_increase`,
    `Papers.arxiv_2501_05046.dynamicRangeDb_mcnfHamiltonian_benchmark_strict_increase`).
  - `Papers.arxiv_2501_05046.reported_decision_plus_slack_eq` records the exact sum
    $89 + 29 = 118$ alongside standard disjoint-union cardinality additivity on finite variable
    sets.

---

### 4. Informal Penalty-Multiplier Rule in Equation (7)

- **Source location**: `quantumresults.tex` (`arXiv:2501.05046v1`), Section IV.B, lines 3–5.
- **Note**:
  Line 5 states that $\alpha$ in $H(x,z) = P_1(x,z) + \alpha P_2(x,z)$ is chosen *"to elevate the
  penalties enough to make positive penalties greater than the objective function coefficients."*
  Even under integral scaling (`IsIntegrallyScaled`) where every nonzero penalty satisfies
  `1 ≤ mcnfConstraintPenalty`, choosing $\alpha$ strictly larger than every arc objective coefficient
  (`∀ e ∈ net.arcs, net.arcCost e < α`, hence `net.arcCost e < α * mcnfConstraintPenalty`) does not
  guarantee ground-state equivalence: on a 3-hop unit network with arc cost `2` (total optimal cost
  `6`) and $\alpha = 5/2$, the infeasible zero schedule achieves energy `5 < 6`. Exact ground-state
  equivalence holds when $\alpha > \mathcal{J}(z_0) / \delta$ for any positive constraint-violation
  gap $\delta > 0$.
- **Formal counterexample**:
  - `Papers.arxiv_2501_05046.exists_not_isMCNFGroundState_of_arcCost_lt_alpha`
    (`Papers/arxiv_2501_05046/HamiltonianEncoding.lean`).
- **Amended statements**:
  - `Papers.arxiv_2501_05046.isMCNFGroundState_iff_isMCNFOptimal_of_gap` and
    `Papers.arxiv_2501_05046.exists_isMCNFGroundState_of_gap` formalize the sharp general gap
    threshold $\mathcal{J}(z_0) / \delta < \alpha$, specializing at $\delta = 1$ under
    `IsIntegrallyScaled` (`isMCNFGroundState_iff_isMCNFOptimal`, `exists_isMCNFGroundState`).

## Source & Attribution

- **Title**: Quantum-Assisted Space Logistics Mission Planning
- **Authors**: Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen
- **Source**: [arXiv:2501.05046v1](https://arxiv.org/abs/2501.05046) (`arXiv:2501.05046v1`, DOI: `10.2514/6.2025-1107`, `main.tex` and `quantumresults.tex`, as recorded in `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2025 Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2501_05046/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers the time-expanded multicommodity network flow (MCNF) integer linear formulation, Entropy Quantum Computing (EQC) five-body simplex polynomial objectives, explicit MCNF linear-equality matrix and QUBO expansion, multi-time-bin discrete variable continuous-simplex encodings, quadratic equality-and-slack penalty Hamiltonians, exact ground-state equivalence, decibel coefficient dynamic range, and the seven-depot Earth–Moon–Mars interplanetary logistics case study and result tables in `arXiv:2501.05046v1`. Two scope details of the compiled source are reflected upfront:

1. **Empirical Dirac-3 hardware benchmarks**: Cloud API sample runtime distributions (`2.44`–`2.61` s per sample across 40 samples, averaging `2.53` s with `~1.5` s device time and `~1` s post-processing time) and raw device sample-energy histograms (`-1989.2251`, Figures `histogram_7.3.png` and `times-7.3-withpostprocessing.png`) in Section IV.B are empirical hardware measurements rather than formal mathematical theorems and lie outside formal proof scope.
2. **Graphical route velocity-change parameters**: Route costs $c_{ij} \sim \Delta V_{ij}$ in Section IV.A (Equation (6)) are referenced graphically via `space.drawio.png` (which is not bundled in the source archive) without a separate printed arcs table in `main.tex`. All nodal flow-balance, vehicle-capacity, cumulative-inventory, excess-vehicle suboptimality, global MCNF optimality, full-Hamiltonian dynamic-range inflation, and penalty-Hamiltonian / continuous-simplex Dirac-3 ground-state theorems in `SpaceCaseStudy.lean` are therefore proved universally over route-cost assignments `deltaV : SpaceDepot × SpaceDepot → ℝ` (under explicit nonnegativity and transfer-shortcut triangle inequality `deltaV (.leo, .lto) + deltaV (.lto, .llo) ≤ deltaV (.leo, .llo)` for global optimality; with `improvedDeparture_objectiveCost_bounds_of_table4_eq` and `dynamicRangeDb_mcnfHamiltonian_strict_increase` relying solely on printed `quantumresults.tex` line 24 parameters), and instantiated at the explicit positive rational realizability witness `benchmarkDeltaV` matching the reported `62.08` Km/s schedule cost and the two small route costs $\le 0.86$ Km/s on `(N_3, N_4)` and `(N_6, N_7)`.

Every declaration in `Papers.arxiv_2501_05046` and its supporting simplex polynomial optimization infrastructure in `PaperLib.Optimization.SimplexPolynomial` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. Statement, table, penalty-threshold, and arithmetic discrepancies identified in `arXiv:2501.05046v1` are documented with formal counterexamples and amended formulations in `## Formalization Notes`.

## Module and Source Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section I (Nomenclature) & Section III.A (Methodology, Equations (1)–(4), nodal supply/demand rules) | `Papers/arxiv_2501_05046/Formulation.lean` | `LogisticsNetwork`, `objectiveCost`, `arcCargoLoad`, `outflowLoad`, `delayedInflowLoad`, `IsFlowConserved`, `IsCapacityFeasible`, `IsNonnegSchedule`, `IsMCNFFeasible`, `IsMCNFOptimal`, `sum_outflowLoad_sub_delayedInflowLoad`, `not_exists_isMCNFFeasible_of_sum_supplyDemand_neg`, `minVehicles`, `not_isMCNFOptimal_of_excess_vehicles`, `zeroUnscheduledFlow`, `exists_isMCNFOptimal`, `DepotRole`, `unitSupplyDemand`, `multiUnitSupplyDemand`, `shiftVehiclesRight`, `shiftVehiclesLeft`, `cumulativeArrivalInventory` |
| Section III.B (EQC & Dirac-3 five-body polynomial objective, Equation (5), simplex constraint $\sum_i x_i = R$, discrete variable encoding) | `PaperLib/Optimization/SimplexPolynomial/Basic.lean`, `Papers/arxiv_2501_05046/HamiltonianEncoding.lean` | `scaledSimplex`, `convex_scaledSimplex`, `isCompact_scaledSimplex`, `IsSymmTensor`, `evalTensorForm`, `symmetrizeTensor`, `evalTensorForm_symmetrizeTensor`, `evalPolyUpTo`, `homogenizePolyUpTo`, `photonLift`, `photonDecode`, `DiracQuinticCoeffs`, `diracQuinticEnergy`, `diracQuinticEnergy_eq_evalPolyUpTo`, `symmetrizeDiracQuintic`, `exists_diracQuintic_groundState`, `multiBinDecode`, `quboToDiracQuintic` |
| Section IV.B Part 1 (`quantumresults.tex`, Equation (7), quadratic penalty Hamiltonian $H = P_1 + \alpha P_2$, Table 3, dynamic range & variable counts) | `PaperLib/Optimization/SimplexPolynomial/Basic.lean`, `Papers/arxiv_2501_05046/HamiltonianEncoding.lean` | `linEqPenalty`, `penalizedHamiltonian`, `penalizedHamiltonian_eq_quboObj`, `isMinOn_int_penalizedHamiltonian_iff`, `coeffDynamicRatio`, `dynamicRangeDb`, `dynamicRangeDb_mono`, `dynamicRangeDb_lt_of_abs_lt_min`, `mcnfConstraintPenalty`, `mcnfHamiltonian`, `isMCNFFeasible_iff_exists_slack`, `one_le_mcnfConstraintPenalty_of_ne_zero`, `IsMCNFGroundState`, `isMCNFGroundState_iff_isMCNFOptimal_of_gap`, `isMCNFGroundState_iff_isMCNFOptimal`, `exists_isMCNFGroundState`, `exists_not_isMCNFGroundState_of_arcCost_lt_alpha`, `diracQuantumFluctuationCoeff`, `diracRelaxationSchedule`, `bare_log10_200_ne_db`, `not_exists_disjoint_partition_89_29_of_card_116` |
| Section III.B & Section IV.B (Equation (5) & Equation (7): explicit MCNF matrix/QUBO expansion, coefficient spectrum, and multi-time-bin continuous-simplex Dirac-3 encoding) | `Papers/arxiv_2501_05046/SimplexEncoding.lean` | `MCNFArc`, `MCNFVar`, `MCNFConstraint`, `mcnfEncodeVec`, `mcnfCostVec`, `mcnfMatrix`, `mcnfRhs`, `penalizedHamiltonian_mcnfMatrix`, `mcnfQuboMatrix`, `mcnfQuboLinear`, `mcnfQuboConst`, `mcnfHamiltonian_eq_quboObj`, `mcnfQuboLinear_vehicle`, `mcnfHamiltonianCoeffSet`, `decodedQuboMatrix`, `decodedQuboLinear`, `multiBinQuboToDiracQuintic`, `mcnfDiracQuintic`, `diracQuinticEnergy_mcnfDiracQuintic_eq`, `exists_scaledSimplex_mcnf_encoding`, `exists_scaledSimplex_binary_mcnf_encoding`, `isMCNFGroundState_diracQuintic_of_isMCNFOptimal` |
| Section IV.A (Table 1, Table 2) & Section IV.B (Tables 4–6 data & arrival/departure schedule definitions) | `Papers/arxiv_2501_05046/SpaceNetworkData.lean` | `SpaceDepot`, `PayloadCommodity`, `spaceArcs`, `spaceNetwork`, `table1SupplyDemand`, `not_exists_isMCNFFeasible_space_unitSupplyDemand`, `table4Vehicles`, `table5PrintedCargo`, `table5RestoredCargo`, `table6Inventory`, `diracDepartureFlow`, `diracDepartureVehicles`, `diracArrivalFlow`, `shiftVehiclesRight_diracDepartureVehicles` |
| Section IV.A (Equation (6)) & Section IV.B Part 2 (post-processing, excess-vehicle suboptimality, global optimality, full-Hamiltonian dynamic range, continuous-simplex ground state) | `Papers/arxiv_2501_05046/SpaceCaseStudy.lean` | `zeroUnscheduledFlow_diracRawArrivalFlow`, `not_exists_flow_table5PrintedCargo_capacityFeasible`, `cumulativeArrivalInventory_diracArrival_eq_table6`, `improvedDepartureVehicles`, `not_isMCNFOptimal_diracDeparture`, `isMCNFOptimal_improvedDeparture`, `improvedDeparture_objectiveCost_bounds_of_table4_eq`, `benchmarkDeltaV`, `objectiveCost_benchmark_table4`, `objectiveCost_benchmark_improved`, `dynamicRangeDb_benchmark_strict_increase`, `withoutSmallSpaceCosts`, `dynamicRangeDb_mcnfHamiltonian_strict_increase`, `dynamicRangeDb_mcnfHamiltonian_benchmark_strict_increase`, `isMCNFGroundState_space_improved`, `not_isMCNFGroundState_space_diracDeparture`, `isMCNFGroundState_benchmark_improved`, `exists_scaledSimplex_space_improved_diracQuintic` |

## Verification

- Build: `lake build --no-ansi -q Papers.arxiv_2501_05046.Formulation Papers.arxiv_2501_05046.HamiltonianEncoding Papers.arxiv_2501_05046.SimplexEncoding Papers.arxiv_2501_05046.SpaceNetworkData Papers.arxiv_2501_05046.SpaceCaseStudy`
- Lint: `lake exe runLinter --no-build Papers.arxiv_2501_05046.Formulation Papers.arxiv_2501_05046.HamiltonianEncoding Papers.arxiv_2501_05046.SimplexEncoding Papers.arxiv_2501_05046.SpaceNetworkData Papers.arxiv_2501_05046.SpaceCaseStudy`
- Module system: `lake exe module-system Papers.arxiv_2501_05046.Formulation Papers.arxiv_2501_05046.HamiltonianEncoding Papers.arxiv_2501_05046.SimplexEncoding Papers.arxiv_2501_05046.SpaceNetworkData Papers.arxiv_2501_05046.SpaceCaseStudy`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2501_05046.SpaceCaseStudy`
