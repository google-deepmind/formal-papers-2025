# Risk Measures for DC Pension Plan Decumulation (`arXiv:2502.16364v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, risk-reward formulations, Pareto frontier equivalences, subgame time-(in)consistency theorems, and calibrated analytical witnesses from Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan Decumulation*.

All theorems in `Papers/arxiv_2502_16364/` and the supporting `PaperLib/Probability/Distributions/KouDoubleExponential` distribution module are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The notes below record a discrepancy in the source preprint (`arXiv:2502.16364v1`, Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan Decumulation*) together with its verified repair and concrete counterexample in Lean 4.

### 1. Supremum Placement in Eq. (4.7) (Section 4.2)

#### Note

In Section 4.2 of `arXiv:2502.16364v1`, problem $\text{EW-ES}_{t_0}(\alpha, \kappa)$ in Eq. (4.7) is written with $\sup_{W'}$ **inside** the expectation operator:

```latex
\sup_{\mathcal{P}_0 \in \mathcal{A}} E_{\mathcal{P}_0}^{\mathcal{X}_0^-, t_0^-}
  \Bigl[ \sum_{i=0}^M q_i + \kappa \sup_{W'} \bigl(W' + \tfrac{1}{\alpha} \min(W_T - W', 0)\bigr) + \epsilon W_T \Bigr]
```

The text immediately following Eq. (4.7) then states *"Interchanging the order in $\sup\sup\{\cdot\}$ in problem (4.7), we equivalently have (4.8)"*, where Eq. (4.8) places $\sup_{W'}$ **outside** the expectation operator ($\sup_{W'} \sup_{\mathcal{P}_0 \in \mathcal{A}} E[\cdots]$), and the proof of Proposition 4.1 invokes equivalence between Eq. (4.7) and Eq. (4.8).

#### Mathematical impact and counterexample

Under $0 < \alpha < 1$, the pointwise supremum inside the expectation satisfies

$$\sup_{W' \in \mathbb{R}} \Bigl( W' + \frac{1}{\alpha} \min(w - W', 0) \Bigr) = w$$

for every realized terminal wealth $w \in \mathbb{R}$. Consequently, for every admissible control $\mathcal{P}_0$ (`TwoFundMarket.ewEsLiteralInnerSupObjective_eq`),

$$\mathrm{ewEsLiteralInnerSupObjective}(\mathcal{P}_0) = \mathrm{EW}(\mathcal{P}_0) + (\kappa + \epsilon)\, E[W_T],$$

which is **independent of $\alpha$**, whereas the Rockafellar–Uryasev formulation with $\sup_{W'}$ outside $E[\cdots]$ (`ewEsObjective`) satisfies

$$\mathrm{ewEsObjective}(\mathcal{P}_0) = \mathrm{EW}(\mathcal{P}_0) + \kappa\, \mathrm{ES}_\alpha(W_T) + \epsilon\, E[W_T]$$

(`TwoFundMarket.ewEsObjective_eq`). Whenever $\kappa > 0$, $0 < \alpha < 1$, and $W_T$ has an atomless distribution (`NullSingletonClass`), we have $\mathrm{ES}_\alpha(W_T) < E[W_T]$ (`TwoFundMarket.expectedShortfallWealth_lt_integral_terminalWealth`) and therefore strictly

$$\mathrm{ewEsObjective}(\mathcal{P}_0) < \mathrm{ewEsLiteralInnerSupObjective}(\mathcal{P}_0)$$

(`TwoFundMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective`).

On the concrete calibrated solvent market `solventSelectionMarket` at $x_0 = (50, 50)$ with $\epsilon = 1$, $\kappa = 1$, and admissible control `bengenControl solventSelectionMarket 30`, the theorem `Papers.arxiv_2502_16364.solventSelectionMarket_ewEs0_erratum_counterexample` (`FrontierIdentity.lean`) verifies both that the literal inner-supremum expression takes the same value at $\alpha = 1/2$ and $\alpha = 1/4$, and that it strictly exceeds the Rockafellar–Uryasev objective at $\alpha = 1/2$.

#### Formalization

Placing $\sup_{W'}$ outside the expectation ($\sup_{\mathcal{P}_0 \in \mathcal{A}} \sup_{W' \in \mathbb{R}} E[\cdots]$, formalized as `TwoFundMarket.ewEsObjective`) restores the Rockafellar–Uryasev variational formula (`TwoFundMarket.ewEsObjective_eq`), ensures equivalence with the interchanged outer-threshold formulation Eq. (4.8), and yields Proposition 4.1 (`prop_time_i`, `prop_time_ii`), Corollary 4.1 (`optimalEsControlSet_subset_optimalLsControlSet`), Proposition 4.2 (`prop_ew_ls`), and Corollary 4.2 (`corollary_2`).

## Source & Attribution

- **Title**: *Risk Measures for DC Pension Plan Decumulation*
- **Author(s)**: Peter A. Forsyth, Yuying Li
- **Copyright**: Copyright © 2025 Peter A. Forsyth and Yuying Li (original paper); source text also carries the CRSP data-index notice Copyright © 2024 Center for Research in Security Prices (CRSP), The University of Chicago Booth School of Business.
- **Source**: https://arxiv.org/abs/2502.16364 (`arXiv:2502.16364v1`, `math.OC`, 2025-02-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, the supporting `PaperLib/Probability/Distributions/KouDoubleExponential` module, and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled mathematical definition, risk-reward problem, proposition, corollary, dynamic-programming time-(in)consistency argument, and Appendix A / C analytical claim** in `arXiv:2502.16364v1`, together with explicit calibrated two-fund jump-diffusion witnesses and sharpness counterexamples:

- Two-fund discrete-time controlled Kou double-exponential jump-diffusion decumulation model (`Defs.lean`) on canonical `Mathlib` Gaussian, `TauCeti` compound-Poisson, and `PaperLib` Kou double-exponential (`PaperLib.Probability.Distributions.KouDoubleExponential`) laws, with exact compensated drift and correlated Wiener increment moments (`MarketMoments.lean`).
- Admissibility, Borel measurability, prefix-tail splicing (`Admissibility.lean`), control-independent `L¹` envelopes (`Integrability.lean`), and global attainment of the outer threshold value problem in `EW-ES` (`OuterAttainment.lean`, Footnote 5).
- Reward and left-tail risk functionals on canonical `ProbabilityTheory.rvValueAtRisk` and `ProbabilityTheory.rvExpectedShortfall` from `PaperLib.Probability.Decision.RiskMeasure` (`RiskFormulations.lean`).
- Rockafellar–Uryasev wealth equivalence, continuity-in-distribution (`NullSingletonClass`) shortfall identities (Eqs. (4.10), (4.16), (3.4), and (4.18)), Proposition 4.1, Corollary 4.1, Pareto undominatedness, and the repaired Eq. (4.7) vs. Eq. (4.8) equivalence (`ParetoEquivalence.lean`).
- Fubini prefix-tail tower decomposition and subgame time-consistency of `EW-LS` (`TimeConsistency.lean`, Eq. (4.25)), induced time-consistency of `EW-ES` optimal strategies, and a concrete two-step pure-diffusion counterexample showing time-inconsistency of `EW-ES` (`EsTimeInconsistency.lean`).
- Proposition 4.2, Corollary 4.2, calibrated `crspOneStepMarket` (`CrspWitness.lean`) and `solventSelectionMarket` (`SolventWitness.lean`) frontier identities, atomic sharpness counterexample for `NullSingletonClass`, and Appendix C terminal stabilization selection (`FrontierIdentity.lean`).

Numerical PDE/PIDE grid discretizations, Monte Carlo convergence tables, historical CRSP block-bootstrap simulations, and empirical figures/tables in Sections 5–6 and Appendix B (numerical experiments) are computational/empirical outputs outside the deductive theorem inventory.

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Papers/arxiv_2502_16364.lean`](Papers/arxiv_2502_16364/) | Top-level umbrella re-exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2502_16364/Defs.lean) | Parametric Kou jump-diffusion market, CRSP parameters, admissible feedback/tail controls, trajectories |
| [`RiskFormulations.lean`](Papers/arxiv_2502_16364/RiskFormulations.lean) | `EW`, `PS`, `LS`, `ES`, `VaR`, `EW-PS`/`EW-LS`/`EW-ES` objectives, parameter domains, `AlphaStarWellDefined`, `AssumptionAlphaInvertibleAt` |
| [`MarketMoments.lean`](Papers/arxiv_2502_16364/MarketMoments.lean) | Probability measure instances and Appendix A jump-diffusion moments / compensated drift identities |
| [`Admissibility.lean`](Papers/arxiv_2502_16364/Admissibility.lean) | Admissibility bounds, Bengen feasibility, splicing closure, and Borel measurability |
| [`OneStepAtomless.lean`](Papers/arxiv_2502_16364/OneStepAtomless.lean) | One-step trajectory formulas and `NullSingletonClass` (atomless) laws in solvent and borrowing regimes |
| [`Integrability.lean`](Papers/arxiv_2502_16364/Integrability.lean) | Control-independent `L¹` envelopes, integrability, and affine growth bounds |
| [`OuterAttainment.lean`](Papers/arxiv_2502_16364/OuterAttainment.lean) | `BddAbove` bounds, Lipschitz continuity, coercivity at `±∞`, and `exists_solvesOuterVar` |
| [`TimeConsistency.lean`](Papers/arxiv_2502_16364/TimeConsistency.lean) | `Measure.pi` prefix-tail Fubini tower decomposition and `EW-LS` Bellman / subgame time-consistency |
| [`CrspWitness.lean`](Papers/arxiv_2502_16364/CrspWitness.lean) | Calibrated CRSP / 30-day T-bill borrowing witness satisfying `AlphaStarWellDefined` and `AssumptionAlphaInvertibleAt` |
| [`SolventWitness.lean`](Papers/arxiv_2502_16364/SolventWitness.lean) | Solvent log-normal witness separating `bengenControl 30` (optimal) from `bengenControl 40` (suboptimal) |
| [`ParetoEquivalence.lean`](Papers/arxiv_2502_16364/ParetoEquivalence.lean) | Rockafellar–Uryasev wealth bridge, Eq. (4.7) analysis, Eqs. (4.10)/(4.18), Prop. 4.1, Cor. 4.1, Pareto efficiency |
| [`EsTimeInconsistency.lean`](Papers/arxiv_2502_16364/EsTimeInconsistency.lean) | Induced time-consistency of `EW-ES` optima and concrete two-step `EW-ES` time-inconsistency counterexample |
| [`FrontierIdentity.lean`](Papers/arxiv_2502_16364/FrontierIdentity.lean) | Prop. 4.2, Cor. 4.2, concrete CRSP/solvent frontier identities, atomic sharpness, Appendix C stabilization |

Reusable prerequisite added in `PaperLib/`:

- [`PaperLib/Probability/Distributions/KouDoubleExponential.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/KouDoubleExponential.lean): Kou double-exponential distribution measure, CDF, atomlessness, and exponential moment `E[exp Y - 1]`.

## Verification

Verified on `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Probability.Distributions.KouDoubleExponential
lake exe runLinter --no-build PaperLib.Probability.Distributions.KouDoubleExponential
lake exe module-system Papers.arxiv_2502_16364 PaperLib.Probability.Distributions.KouDoubleExponential
lake exe axioms --module Papers.arxiv_2502_16364
lake exe axioms --module PaperLib.Probability.Distributions.KouDoubleExponential
```
