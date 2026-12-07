# Vintage-Based Formulations in Multi-Year Investment Modelling for Energy Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ni Wang** and **Germán Morales-España**, *"Vintage-Based Formulations in Multi-Year Investment Modelling for Energy Systems"*, `arXiv:2505.00379v1` (2025).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Vintage-Based Formulations in Multi-Year Investment Modelling for Energy Systems*
- **Author(s)**: Ni Wang, Germán Morales-España
- **Copyright**: Copyright © 2025 Ni Wang, Germán Morales-España (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00379 (`arXiv:2505.00379v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, linear programming formulations, dimensionality scaling formulas, wind-power and electrolyzer benchmarks, polyhedral convexity properties, aggregation/disaggregation equivalences, and conversion efficiency comparisons from `arXiv:2505.00379v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external megatheorems, or unproven conjecture hypotheses are used. All paper-specific declarations reside inside `namespace Papers.arxiv_2505_00379`.

Planning years and commissioning vintages are indexed over `ℤ` so that rolling technical-lifetime window bounds (`y - L + 1 ≤ i ∧ i ≤ y`) use exact integer arithmetic. Decision plans for each formulation carry `AddCommGroup` and `Module ℝ` instances together with componentwise non-negativity cones and bundled `ℝ`-linear objective functionals.

## Section-to-Module Mapping

| Source section (`arXiv:2505.00379v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2.1, Eqs. (1)–(3) | `Papers/arxiv_2505_00379/Defs.lean` | `SimpleProgram`, `SimplePlan`, linear objective (`invObjective`, `fixedObjective`, `varObjective`, `objective`, `objectiveLinearMap`), rolling-lifetime unit balance (`invLifetimeWindow`, `decomLifetimeWindow`, `IsAvailUnitsBalanced`), producer capacity constraints (`IsCapacityFeasible`), LP feasibility, and optimality. |
| Section 2.2 | `Papers/arxiv_2505_00379/Defs.lean`, `Papers/arxiv_2505_00379/Dimensionality.lean` | `VintageProgram`, `VintagePlan`, vintage-disaggregated capacity and unit-balance constraints (`decomWindow`, `strictDecomWindow`, `IsInactiveFlowZero`), triangular `(y, v)` horizon pair sets (`horizonActivePairs` of size `n(n+1)/2` and `horizonStrictPairs` of size `n(n-1)/2`), general variable/constraint count formulas, and the three-decade `{2030, 2040, 2050}` wind-power benchmark (`(3, 3, 3, 3)` vs `(3, 6, 6, 6)` vs `(3, 6, 3, 3, 3)`) with non-degenerate LP-feasible plans. |
| Section 2.3, Eqs. (4)–(6) | `Papers/arxiv_2505_00379/Defs.lean`, `Papers/arxiv_2505_00379/Dimensionality.lean`, `Papers/arxiv_2505_00379/Formulations.lean` | `CompactProgram`, `CompactPlan`, vintage-free flow capacity aggregation (`compactCapRHS`, `compactCapRHS_eq_mul_sum`), operational dimensionality match with `SimpleProgram`, exact variable/constraint savings over `VintageProgram`, polyhedral `ℝ`-convexity of feasible and optimal sets, exact LP equivalence with year-homogeneous `VintageProgram` via `toVintageProgram`, `aggregateVintagePlan`, and `disaggregateCompactPlan`, commissioning-year decommissioning absorption (`absorbSameYearDecom`), rolling-window reductions to `SimpleProgram`, and early-decommissioning separation. |
| Section 2.3.1 | `Papers/arxiv_2505_00379/Defs.lean`, `Papers/arxiv_2505_00379/Efficiency.lean` | `VintageConversionSpec`, `CompactProgram.conversionSpecAt`, producer thermal efficiency via fuel-adjusted variable costs (`fuelAdjustedVarCost`, `vintageFuelExpenditure_eq_compactVarObjective`), exact conversion dispatch equivalence under constant efficiency, conservative output underestimation, demand shortfall, and optimal-cost inflation under lower-bound (early-year) efficiencies, merit-order partial-load dispatch optimality (`singleVintageDispatch`), strict sub-optimality of `capWeightedEff` and `arithMeanEff` approximations, and the `{2030, 2040}` electrolyzer cost hierarchy (`3750 < 30000 / 7 < 5000`). |
| Umbrella export | `Papers/arxiv_2505_00379.lean` | Public re-export of `Defs`, `Dimensionality`, `Efficiency`, and `Formulations`. |
