# BESS Participation Planning for Provision of Grid Services in Energy and Regulation Markets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the stochastic mixed-integer linear programming (MILP) formulation for battery energy storage system (BESS) participation across Nordic energy (day-ahead spot) and frequency-regulation (FCR-N, FCR-D) markets.

## Source & Attribution

- **Title**: *BESS Participation Planning for Provision of Grid Services in Energy and Regulation Markets*
- **Author(s)**: Zeenat Hameed, Chresten Træholt
- **Copyright**: Copyright © 2025 Zeenat Hameed, Chresten Træholt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08472 (`arXiv:2506.08472v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Module Mapping

| Paper Section (`arXiv:2506.08472v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II (Nordic Market Mechanisms) & Section IV (Single/Stacked Services) | [`Papers/arxiv_2506_08472/Defs.lean`](Papers/arxiv_2506_08472/Defs.lean) | `BessMarket`, `freqMarkets`, `spotMarkets`, `singleFcrN`, `singleFcrD`, `singleSpot`, `stackedND`, `stackedNDS` |
| Section III.A (Droop Control, Eqs. (1)–(4)) | [`Papers/arxiv_2506_08472/Defs.lean`](Papers/arxiv_2506_08472/Defs.lean), [`Papers/arxiv_2506_08472/DroopControl.lean`](Papers/arxiv_2506_08472/DroopControl.lean) | `DroopCurve`, `fcrNDroop`, `fcrDDroop`, `DroopCurve.dchEnergy`, `DroopCurve.chEnergy`, `spotEnergy`, `fcrNDroop_symm`, `fcrDDroop_dchEnergy_eq_zero_of_gt_normal`, `paper_droop_benchmark_values` |
| Section III.B (Binary Decisions) & Section III.F (Bidding/Acceptance Constraints) | [`Papers/arxiv_2506_08472/Defs.lean`](Papers/arxiv_2506_08472/Defs.lean), [`Papers/arxiv_2506_08472/PaymentsAndBidding.lean`](Papers/arxiv_2506_08472/PaymentsAndBidding.lean) | `BessParams`, `BessVars`, `IsCoreCommonFeasible.xBid_eq_zero_of_ne`, `IsCoreCommonFeasible.xBidAcc_eq_one_of_xPrice_lt`, `IsCoreCommonFeasible.xBidAcc_eq_zero_of_priceMax_lt` |
| Section III.C–III.E (Regulation, Spot & Penalty Linearizations, Eqs. (5)–(19)) | [`PaperLib/Optimization/BigM/BilinearProduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/BigM/BilinearProduct.lean), [`Papers/arxiv_2506_08472/PaymentsAndBidding.lean`](Papers/arxiv_2506_08472/PaymentsAndBidding.lean) | `Optimization.IsGloverBigM`, `Optimization.IsComplGloverBigM`, `IsCoreCommonFeasible.wAvail_eq`, `IsCoreCommonFeasible.wSpotDch_eq`, `IsFeasible.wPaidSpotCh_eq`, `IsFeasible.wLostSpotDch_eq`, `IsFeasible.wLostSpotCh_eq` |
| Section III.E–III.F (Objective Eq. (20), Dispatch, SOC Evolution & Fulfillment) | [`Papers/arxiv_2506_08472/PaymentsAndBidding.lean`](Papers/arxiv_2506_08472/PaymentsAndBidding.lean), [`Papers/arxiv_2506_08472/DispatchAndSoc.lean`](Papers/arxiv_2506_08472/DispatchAndSoc.lean) | `IsFeasible.hourlyNetRevenue_eq_ite`, `IsFeasible.repairedObjective_eq_exact`, `IsPhysicalScheduleFeasible.isFeasible_withCanonicalPayments`, `IsCoreCommonFeasible.zSoc_eq_sub_sum`, `IsCoreCommonFeasible.zSoc_mem_Icc`, `repairedObjective_le_noDc`, `optimalExpectedProfit_single_le_stacked` |
| Section III.E–III.F (Multi-Step Schedules & Printed vs. Repaired Counterexamples) | [`Papers/arxiv_2506_08472/Counterexamples.lean`](Papers/arxiv_2506_08472/Counterexamples.lean) | `benchmarkParams`, `isFeasible_withCanonicalPayments_activeFcrNSchedule`, `isFeasible_withCanonicalPayments_activeStackedSchedule`, `counterexample1_literal_forbids_fcrN_overfreq_fulfillment`, `counterexample2_literal_omits_spotCh_purchase_cost`, `counterexample3_literal_charges_spot_penalty_without_spot_bid`, `counterexample4_literal_objective_unbounded_above` |
| Umbrella Export | [`Papers/arxiv_2506_08472.lean`](Papers/arxiv_2506_08472/) | Re-exports all five paper modules |

## Formalization Notes

### Analytical Model vs. Empirical Dataset Discussion

Sections II–III of `arXiv:2506.08472v1` formulate the stochastic MILP for BESS bidding, dispatch, SOC dynamics, and market settlements. Section IV reports numerical simulation percentages on a historical 2024 Nordic market dataset ($W_{\mathrm{rep}}^{2024}$) rather than additional numbered theorems; this formalization proves the analytical structure of the MILP, including participation-share conservation (`bidSubmissionShare_add_idleHourShare`, `sum_marketBidShare`), degradation-cost profit dominance (`repairedObjective_le_noDc`, `optimalExpectedProfit_le_noDc`), and the single-to-stacked market profit hierarchy (`optimalExpectedProfit_single_le_stacked`).

Both the literal printed formulation (`BessParams.IsLiteralFeasible`, `BessParams.literalObjective`) and the physically repaired formulation (`BessParams.IsFeasible`, `BessParams.repairedObjective`) are formalized in [`Papers/arxiv_2506_08472/Defs.lean`](Papers/arxiv_2506_08472/Defs.lean), and four statement discrepancies in the printed MILP equations of Section III.E–III.F are verified by compiling counterexamples on the non-degenerate Nordic BESS benchmark instance `benchmarkParams` (`P_max = 0.9` MW, `E_spot = 0.4` MWh, standard FCR-N and FCR-D droop curves, `E_min = 0.2` MWh, `M_0 = 1.0` MWh, `E_max = 1.8` MWh) in [`Papers/arxiv_2506_08472/Counterexamples.lean`](Papers/arxiv_2506_08472/Counterexamples.lean).

### 1. Over-Frequency Zero-Dispatch Guard Blocking Downward FCR-N Charging

- **Source location**: `IEEE-conference-template-062824.tex` (`arXiv:2506.08472v1`), Section III.F, lines 301–309:
  $$z_{stm}^{\mathrm{dch}} = 0, \quad z_{stm}^{\mathrm{ch}} = 0, \quad z_{stm}^{\pm} = 0 \qquad \forall s \in S,\, t \in T,\, m \in M : P_{m2} < f_{st}^m.$$
- **Discrepancy**: For FCR-N ($m = N$), the droop breakpoints are $P_{N1} = 49.9\text{ Hz}$, $P_{N2} = P_{N3} = 50.0\text{ Hz}$, and $P_{N4} = 50.1\text{ Hz}$ (Section III.A, line 82). Whenever $f_{st}^N > 50.0\text{ Hz}$, upward discharge vanishes ($E_{stm}^{\mathrm{dch}} = 0$), whereas downward charge requirement $E_{stm}^{\mathrm{ch}} > 0$ is active on $(50.0, 50.1]\text{ Hz}$ (Eq. (2)). Imposing $z_{stm}^{\mathrm{ch}} = 0$ for $P_{m2} < f_{st}^m$ forces $s_{stm}^{\mathrm{ch}} = E_{stm}^{\mathrm{ch}} x_{shm}^{\mathrm{bid,acc}} > 0$ whenever an FCR-N bid is accepted during any over-frequency minute, making hourly fulfillment ($w_{sh}^{\mathrm{ok}} = 1$) infeasible regardless of available battery capacity.
- **Counterexample & Repair**:
  - Counterexample: [`counterexample1_literal_forbids_fcrN_overfreq_fulfillment`](Papers/arxiv_2506_08472/Counterexamples.lean) proves that on `benchmarkParams` (where $f_{0,0}^N = 50.05\text{ Hz}$), every `IsLiteralFeasible` solution with $x_{0,0,N}^{\mathrm{bid,acc}} = 1$ is forced to have $z_{0,0,N}^{\mathrm{ch}} = 0$, $s_{0,0,N}^{\mathrm{ch}} = 3/400\text{ MWh}$, and $w_{0,0}^{\mathrm{ok}} = 0$.
  - Repair: `BessParams.IsFeasible` separates the upper discharge cutoff ($P_{m2} < f_{st}^m \implies z_{stm}^{\mathrm{dch}} = 0$) from the lower charge cutoff ($f_{st}^m < P_{m3} \implies z_{stm}^{\mathrm{ch}} = 0$), under which [`isFeasible_withCanonicalPayments_activeFcrNSchedule`](Papers/arxiv_2506_08472/Counterexamples.lean) achieves $z_{0,0,N}^{\mathrm{ch}} = 3/400\text{ MWh}$ and $w_{0,0}^{\mathrm{ok}} = 1$.

### 2. Omission of Spot Charging Purchase Cost When $w_{sh}^{\mathrm{ok}} = 1$

- **Source location**: `IEEE-conference-template-062824.tex` (`arXiv:2506.08472v1`), Section III.E (lines 171–174, 190) and Section III.F, Eq. (20) (lines 261–273).
- **Discrepancy**: Section III.E states that when $w_{sh}^{\mathrm{ok}} = 1$, net revenue is $w_{sh}^{\mathrm{avail}} + w_{sh}^{\mathrm{spot,dch}} - w_{sh}^{\mathrm{spot,ch}}$ (line 190), where $w_{sh}^{\mathrm{spot,ch}} = E_{\mathrm{spot}} P_{shm}^{\max} x_{sh,\mathrm{S\text{-}CH}}^{\mathrm{bid,acc}}$ is the spot charging purchase cost (Eq. (13)). However, no Glover linearization of $w_{sh}^{\mathrm{spot,ch}} w_{sh}^{\mathrm{ok}}$ is introduced in Section III.E, and Eq. (20) omits $- w_{sh}^{\mathrm{spot,ch}} w_{sh}^{\mathrm{ok}}$, allowing the BESS to purchase energy in S-CH when $w_{sh}^{\mathrm{ok}} = 1$ at zero clearing cost.
- **Counterexample & Repair**:
  - Counterexample: [`counterexample2_literal_omits_spotCh_purchase_cost`](Papers/arxiv_2506_08472/Counterexamples.lean) constructs an accepted, fulfilled S-CH schedule on `benchmarkParams.noDc` (with $P_{s,0,\mathrm{S\text{-}CH}}^{\max} = 40\text{ EUR/MWh}$ and $E_{\mathrm{spot}} = 0.4\text{ MWh}$) that is feasible under both `IsLiteralFeasible` and `IsFeasible`, where `literalObjective` evaluates to $0$ whereas `repairedObjective` evaluates to $-16 < 0$ (deducting the $0.4 \times 40 = 16\text{ EUR}$ purchase cost in each scenario).
  - Repair: `BessParams.IsFeasible` introduces $w_{sh}^{\mathrm{paid,spot,ch}}$ linearizing $w_{sh}^{\mathrm{spot,ch}} w_{sh}^{\mathrm{ok}}$ and deducts it in `BessVars.hourlyNetRevenue` and `BessParams.repairedObjective`; [`repairedObjective_eq_literalObjective_of_isLiteralFeasible`](Papers/arxiv_2506_08472/PaymentsAndBidding.lean) proves both objectives agree whenever spot charging is inactive and $w_{sh}^{\mathrm{ok}} = 1$.

### 3. Unguarded Spot Imbalance Penalties Without Bid Acceptance

- **Source location**: `IEEE-conference-template-062824.tex` (`arXiv:2506.08472v1`), Section III.E (lines 234–253).
- **Discrepancy**: The spot imbalance penalties for $w_{sh}^{\mathrm{ok}} = 0$ are linearized as $w_{sh}^{\mathrm{lost,spot,dch}} = C_{sh}^{\mathrm{up}} E_{\mathrm{spot}} (1 - w_{sh}^{\mathrm{ok}})$ and $w_{sh}^{\mathrm{lost,spot,ch}} = C_{sh}^{\mathrm{down}} E_{\mathrm{spot}} (1 - w_{sh}^{\mathrm{ok}})$ without multiplying by the acceptance indicators $x_{sh,\mathrm{S\text{-}DCH}}^{\mathrm{bid,acc}}$ and $x_{sh,\mathrm{S\text{-}CH}}^{\mathrm{bid,acc}}$. Whenever $w_{sh}^{\mathrm{ok}} = 0$ (even in single-market regulation operation with no spot bids), both spot penalties are charged in full.
- **Counterexample & Repair**:
  - Counterexample: [`counterexample3_literal_charges_spot_penalty_without_spot_bid`](Papers/arxiv_2506_08472/Counterexamples.lean) exhibits a schedule on `benchmarkParams` with zero bids submitted or accepted in all markets and $w_{0,0}^{\mathrm{ok}} = 0$, where `IsLiteralFeasible` forces $w_{0,0}^{\mathrm{lost,spot,dch}} = 24 > 0$ and $w_{0,0}^{\mathrm{lost,spot,ch}} = 22 > 0$, while `IsFeasible` gives $0$ for both.
  - Repair: `BessParams.IsFeasible` gates the spot penalties by $x_{sh,\mathrm{S\text{-}DCH}}^{\mathrm{bid,acc}}$ and $x_{sh,\mathrm{S\text{-}CH}}^{\mathrm{bid,acc}}$ (`IsFeasible.wLostSpotDch_eq`, `IsFeasible.wLostSpotCh_eq`).

### 4. Unconstrained Auxiliary Variable $w_{sh}^{\mathrm{energy}} \ge 0$ in Eq. (20)

- **Source location**: `IEEE-conference-template-062824.tex` (`arXiv:2506.08472v1`), Section III.F, Eq. (20) (line 268) and variable bounds (lines 365–367).
- **Discrepancy**: Eq. (20) adds $+\sum_{h \in H} w_{sh}^{\mathrm{energy}}$ to the maximization objective, and line 366 specifies $w_{sh}^{\mathrm{energy}} \ge 0$, without any upper-bounding constraint linking $w_{sh}^{\mathrm{energy}}$ to dispatch or market variables. Consequently, for any scenario with $p_s > 0$, `literalObjective` is unbounded above.
- **Counterexample & Repair**:
  - Counterexample: [`counterexample4_literal_objective_unbounded_above`](Papers/arxiv_2506_08472/Counterexamples.lean) proves that on `benchmarkParams`, for every real bound $B$, there exists an `IsLiteralFeasible` assignment with `literalObjective` strictly exceeding $B$, whereas every `IsFeasible` solution satisfies $w_{sh}^{\mathrm{energy}} = 0$ and `repairedObjective` $\le 212$.
  - Repair: `BessParams.IsFeasible` enforces $w_{sh}^{\mathrm{energy}} = 0$ (and `BessParams.repairedObjective` omits the unconstrained term).
