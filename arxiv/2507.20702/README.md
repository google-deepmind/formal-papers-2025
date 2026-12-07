# Formalization of `arXiv:2507.20702`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical observations identified while formalizing the compiled LaTeX source of Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald, *"Electrolyzers Bidding in Electricity Markets under Green Hydrogen Regulations and Uncertainty"* (`arXiv:2507.20702`, the source archive). Each mathematical discrepancy below is backed by a compiling formal counterexample in [MarketPropertiesAndCaseStudy.lean](Papers/arxiv_2507_20702/MarketPropertiesAndCaseStudy.lean) on intended-domain carriers satisfying all standing paper assumptions (`Electrolyzer.IsPositive` and `GreenScenarios.IsOrderedDist`).

### 1. Auxiliary variable nonnegativity in KKT primal feasibility (`02_Methodology.tex`, line 322)

- **Source text (`02_Methodology.tex`, eq. (16j), line 322)**: The KKT feasibility block lists $\boldsymbol{p^{\rm DA}}, \boldsymbol{\gamma_{s\in \mathcal{S}}}, \mu^{(\cdot)} \geq 0$ together with the linear program `\eqref{opt_problem}` (`02_Methodology.tex`, eqs. (14a)–(14e), lines 195–201).
- **Note**: Linear program `\eqref{opt_problem}` constrains $0 \le p^{\rm DA} \le P^{\rm h}$ and $\gamma_s \le \min(g_s(p^{\rm DA}), f_s(p^{\rm DA}))$, with no lower-bound constraint $\gamma_s \ge 0$. Consequently, feasible points $(p^{\rm DA}, \gamma)$ of `\eqref{opt_problem}` can have $\gamma_s < 0$, so $\gamma_s \ge 0$ is a consequence of optimality rather than a primal feasibility condition.
- **Resolution and formal counterexample**:
  - Theorem `gamma_nonneg_of_isLPOptimal` ([LinearProgramKKT.lean](Papers/arxiv_2507_20702/LinearProgramKKT.lean)) proves that $0 \le \gamma_s$ holds automatically at every LP optimum (indeed, at every KKT point when $0 \le P_s^{\rm RES}$), because stationarity forces $\gamma_s = \gamma_s(p^{\rm DA}) \ge 0$.
  - Theorem `erratum_lp_feasible_neg_gamma` ([MarketPropertiesAndCaseStudy.lean](Papers/arxiv_2507_20702/MarketPropertiesAndCaseStudy.lean)) verifies that on the admissible Figure 4(ii) instance `(fig4Electrolyzer, fig4Scenarios)` (`fig4Electrolyzer.IsPositive` and `fig4Scenarios.IsOrderedDist fig4Electrolyzer.capacity`), the pair `(0, fun _ ↦ -1)` is feasible for `electrolyzerLP fig4Electrolyzer fig4Scenarios 20` while `(fun _ ↦ -1) 0 < 0`.

### 2. Endpoint inclusion in $\mathcal{Q}(\lambda^{\rm DA})$ at step prices (`02_Methodology.tex`, lines 461–465, 549–553)

- **Source text (`02_Methodology.tex`, lines 461–465 and 549–553)**: The explicit formulas for $\mathcal{Q}(\lambda^{\rm DA})$ at each horizontal step price write strictly open intervals $\,]0, P_1^{\rm RES}[\,$, $\,]P_{s-1}^{\rm RES}, P_s^{\rm RES}[\,$, and $\,]P_S^{\rm RES}, P^{\rm h}[\,$.
- **Note**: On `02_Methodology.tex` line 381, $\mathcal{Q}(\lambda^{\rm DA})$ is defined as the full set of optimal day-ahead purchase quantities $P^{\rm DA}$ solving `\eqref{opt_problem}` under $\lambda^{\rm DA}$. Because objective value and KKT feasibility are closed/continuous in $p^{\rm DA}$, both interval endpoints also achieve the maximum expected profit at each step price. Thus the full set $\mathcal{Q}(\lambda^{\rm DA})$ at a step price is the closed interval $[0, P_1^{\rm RES}]$, $[P_{s-1}^{\rm RES}, P_s^{\rm RES}]$, or $[P_S^{\rm RES}, P^{\rm h}]$; the open intervals correspond to the non-breakpoint partial-capacity restriction $\mathcal{Q}(\lambda^{\rm DA}) \cap (\,]0, P^{\rm h}[\, \setminus \{P_s^{\rm RES}\}_{s \in \mathcal{S}})$.
- **Resolution and formal counterexample**:
  - Theorems `optimalQuantities_stepPrice_eq` and `optimalQuantities_grayValue_eq` ([BidCurveDerivation.lean](Papers/arxiv_2507_20702/BidCurveDerivation.lean)) establish the exact closed-interval equalities (`Set.Icc`), while `optimalQuantities_interior_eq_Ioo` recovers the paper's open-interval formulas (`Set.Ioo`) upon restricting to $(0, P^{\rm h}) \setminus \mathrm{range}(P^{\rm RES})$.
  - Theorem `erratum_stepPrice_endpoints_optimal` ([MarketPropertiesAndCaseStudy.lean](Papers/arxiv_2507_20702/MarketPropertiesAndCaseStudy.lean)) demonstrates on `(fig4Electrolyzer, fig4Scenarios)` ($P^{\rm RES}_1 = 25$, $\lambda^{\rm green} = 60$) that both `0` and `25` belong to `optimalQuantities fig4Electrolyzer fig4Scenarios fig4Electrolyzer.greenValue` and that this set is `[0, 25] ≠ Set.Ioo 0 25`.

### 3. Horizontal step count when $P_1^{\rm RES} = 0$ (`03_Results.tex`, line 74)

- **Source text (`03_Results.tex`, line 74)**: States that the scenario forecast bid curve can have two or more steps, *"with the number of steps always equal to $S+1$, where $S$ is the number of scenarios included with a forecast lower than the electrolyzer capacity."*
- **Note**: Standing assumptions in `02_Methodology.tex` line 6 allow $P_1^{\rm RES} = 0$, and `02_Methodology.tex` line 453 notes explicitly that there are *(up-to)* $S+1$ ranges and that $\,]0, P_1^{\rm RES}[\,$ is empty when $P_1^{\rm RES} = 0$ (likewise `03_Results.tex` line 72 notes the single-step degeneration at zero output). Thus, when $P_1^{\rm RES} = 0$, $S$ scenarios lie strictly below $P^{\rm h}$ yet only $S$ positive-length horizontal steps appear on $(0, P^{\rm h})$.
- **Resolution and formal counterexample**:
  - Theorem `horizontalStepCount_eq` ([BidCurveDerivation.lean](Papers/arxiv_2507_20702/BidCurveDerivation.lean)) proves the exact formula `S + 1 - (if P_1 = 0 then 1 else 0) - (if P_S = P^h then 1 else 0)`.
  - Theorem `erratum_zero_first_scenario_stepCount` ([MarketPropertiesAndCaseStudy.lean](Papers/arxiv_2507_20702/MarketPropertiesAndCaseStudy.lean)) exhibits `G0 := ⟨![0, 50], ![1/2, 1/2]⟩` with `fig4Electrolyzer` ($P^{\rm h} = 100$), proving `G0.IsOrderedDist 100`, that all `2` scenarios satisfy $P_s^{\rm RES} < 100$, and that `horizontalStepCount fig4Electrolyzer G0 = 2`.

### Minor Typographical Notes in the Compiled TeX

- `02_Methodology.tex` line 328 writes "$\mu_s^{\mathrm{green}}$, $\mu_s^{\mathrm{green}}$" where "$\mu_s^{\mathrm{green}}$, $\mu_s^{\mathrm{gray}}$" is meant.
- `02_Methodology.tex` line 371 writes "$\mu_s^{\rm gray} \ge 0$ and $\mu_s^{\rm gray} \ge 0$, and $\mu_s^{\rm gray} + \mu_s^{\rm gray} = \rho_s$" where "$\mu_s^{\rm green}$" and "$\mu_s^{\rm gray}$" are meant (formalized correctly in `kkt_multiplier_partition`, [LinearProgramKKT.lean](Papers/arxiv_2507_20702/LinearProgramKKT.lean)).
- `02_Methodology.tex` line 467 prints `$P^{\rm 0}$` instead of `$P^{\rm h}$`, and line 498 prints a doubled minus sign `- - \eta \pi^{\rm gray}`.

## Source & Attribution

- **Title**: *Electrolyzers Bidding in Electricity Markets under Green Hydrogen Regulations and Uncertainty*
- **Author(s)**: Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, Line Roald
- **Copyright**: Copyright © 2025 Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, Line Roald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20702 (`arXiv:2507.20702v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical model, derivations, and analytical claims of `arXiv:2507.20702` in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized mathematical content**:
  - Piecewise-linear hydrogen value function $\gamma_s(x)$, concave-hull identity $\gamma_s(x) = \min(g_s(x), f_s(x))$, concavity, strict monotonicity, expected value $\mathbb{E}[\gamma(x)]$, and capacity saturation (`02_Methodology.tex`, Appendix B.1, `\eqref{h_value_min}`, eqs. (7)–(13)).
  - Scenario-based linear program `\eqref{opt_problem}` (`02_Methodology.tex`, Appendix B.2, eqs. (14a)–(14e)) formulated on `Optimization.NonlinearProgram`, exact Lagrangian (eq. (15)) and KKT equivalence (eqs. (16a)–(16j)), LP duality (`H = 0`) via `Optimization.IsQPPrimalOpt`/`IsQPKKT`, equivalence with expected profit maximization over `[0, P^h]`, automatic optimality nonnegativity `γ_s ≥ 0`, and complementary-slackness partition `S^green ⊔ S^RES ⊔ S^gray` (`02_Methodology.tex`, Appendix B.2–B.3).
  - Exact characterization of optimal day-ahead price sets `P(p)` and quantity sets `Q(λ^DA)` across no-bid (`p = 0`), partial-capacity (`0 < p < P^h`), and maximum-capacity (`p = P^h`) cases, including the full closed intervals at step prices and interior non-breakpoint open intervals (`02_Methodology.tex`, Appendix B.4–B.5).
  - Discrete scenario probability measure `scenarioMeasure`, `ProbabilityTheory.cdf` and `ProbabilityTheory.empiricalCdfOfFintype` bridge, stepwise bid price (`03_Results.tex`, eq. (5)), antitonicity, KKT membership, and exact horizontal step count (`03_Results.tex`, Section 2.2, line 74).
  - Continuous-distribution bid curve (`03_Results.tex`, eq. (4)), layer-cake integral identity `𝔼[γ(P^w, x)] = ∫_{(0, x]} price(q) dq` (`MeasureTheory.Integrable.integral_eq_integral_Ioc_meas_le`), crossing-quantity profit optimality, `S = 1` specialization, perfect-information profit nonnegativity and dominance, negative-profit counterexample under forecast overestimation, and green/gray decomposition `P^green + P^gray = q` (`03_Results.tex`, Section 2.4, eq. (6)) with uncertainty-driven gray consumption distortion.
  - Price interest-range invariance outside `[λ^gray, λ^green]` (`03_Results.tex`, Section 2.1, line 14), comparative statics wrt gray hydrogen price `π^gray` (monotone upward shift of optimal quantities via increasing differences, invariant spread `η π^green`, diminishing subsidy share) and `O(η π^green P^h)` regret bound (`03_Results.tex`, Section 2.5.2), raw wind forecast error `forecastError` (`03_Results.tex`, eq. (3)) and per-unit error `perUnitError`, KNN error-sampling scenario construction (`N = 1` equivalence to point forecast, `Appendix A`), merit-order clearing-price monotonicity (`Section 2.5.3`), DK1/Figure 4 (`fig:illustration_bid_curves`) intended-domain witnesses, and formal counterexamples for the discrepancies documented in `## Formalization Notes`.
- **Out of formal scope**: Empirical numerical evaluation on historical 2024 DK1 Energi Data Service wind/price time series and Nord Pool anonymized aggregate supply/demand curves (reported in `03_Results.tex` Table `\ref{tab:hydrogen_production}` and the empirical plots `fig:price_duration`, `fig:wind_distribution`, `fig:Profit_total`, `fig:Profit_duration`, `fig:profits_comparison`, `fig:wind_deficit`, `fig:profits_sampling_var`, `fig:profit_sensitivity`, `fig:green_sensitivity`, and `fig:price_impact`) depends on external datasets and is not reproduced numerically, though the analytical propositions motivating each sensitivity and market-impact experiment are formalized.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2507_20702`, using canonical upstream types from `Mathlib` and `PaperLib`:

| Module | Role |
|:--- |:--- |
| [Papers/arxiv_2507_20702.lean](Papers/arxiv_2507_20702/) | Root export module for the paper formalization |
| [HydrogenValue.lean](Papers/arxiv_2507_20702/HydrogenValue.lean) | `Electrolyzer`, `GreenScenarios`, piecewise hydrogen value, concavity, min-hull & saturation |
| [LinearProgramKKT.lean](Papers/arxiv_2507_20702/LinearProgramKKT.lean) | `NonlinearProgram` LP model, `IsQPKKT` (`H = 0`) duality bridge, LP/profit equivalence, scenario partition |
| [OptimalPricesAndQuantities.lean](Papers/arxiv_2507_20702/OptimalPricesAndQuantities.lean) | `Q(λ^DA)`, `P(p)`, Weierstrass existence, and full KKT characterization across bid regimes |
| [BidCurveDerivation.lean](Papers/arxiv_2507_20702/BidCurveDerivation.lean) | Open vs. closed `Q(λ^DA)` intervals, discrete `cdf`/`empiricalCdfOfFintype` bridge, eq. (5) & step count |
| [ContinuousCDFAndProperties.lean](Papers/arxiv_2507_20702/ContinuousCDFAndProperties.lean) | Continuous eq. (4) layer-cake integral, crossing optimality, `S = 1` dominance, green/gray eq. (6) |
| [MarketPropertiesAndCaseStudy.lean](Papers/arxiv_2507_20702/MarketPropertiesAndCaseStudy.lean) | Interest-range invariance, comparative statics, eq. (3) & KNN scenarios, merit-order impact, DK1/Figure 4 witnesses & formalization notes |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_20702'
lake exe axioms --module 'Papers.arxiv_2507_20702'
```
