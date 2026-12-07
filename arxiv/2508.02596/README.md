# High Risk Aversion Merton's Problem Without Transversality Conditions (`arXiv:2508.02596v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *High risk aversion Merton's problem without transversality conditions*
- **Author(s)**: Enrico Biffis, Cristina Di Girolami, Salvatore Federico, Fausto Gozzi
- **Copyright**: Copyright © 2025 Enrico Biffis, Cristina Di Girolami, Salvatore Federico, Fausto Gozzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02596 (`arXiv:2508.02596v1`, compiled TeX `2025-07-31_FINAL2.tex`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of `arXiv:2508.02596v1` (`2025-07-31_FINAL2.tex`) inside `namespace Papers.arxiv_2508_02596`. All theorems across Sections 2 and 3—including Lemma 3.1, Proposition 3.2, the infinite-horizon Dynamic Programming Principle (Eq. (3.8), for bounded stopping times $\tau \le h$), Propositions 3.3 and 3.4, Remark 3.5, the Subsection 3.4 half-verification optimality Theorem via monotone convergence, and the Subsection 3.5 transversality counterexample—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, and are jointly instantiated on canonical Wiener space (`optimalStrategy_wienerSpace_isOptimal`, `optimalStrategy_concrete_witness`).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`ItoCalculus.lean`](Papers/arxiv_2508_02596/ItoCalculus.lean) | Preliminaries | `itoProcess_smul`, `itoProcess_sub`, `itoProcess_mul`, `itoProcess_exp_mul`, `itoProcess_stochasticExp_const`, `itoProcess_exponentialMartingale` |
| [`Model.lean`](Papers/arxiv_2508_02596/Model.lean) | Section 2 | `MertonParams`, `moneyMarketAccount`, `riskyAsset`, `IsLocL1Control`, `IsLocL2Control`, `IsWealthProcess`, `IsAdmissible`, `objectiveFunctional`, `valueFunction`, `IsOptimalStrategy` |
| [`ProportionalStrategy.lean`](Papers/arxiv_2508_02596/ProportionalStrategy.lean) | Subsections 3.2, 3.4, 3.5 | `proportionalWealth`, `proportionalStrategy_isAdmissible`, `proportionalStrategy_objectiveDisutility_of_neg`, `constConsumptionWealth`, `constConsumptionWealth_tendsto_atBot`, `transversality_fails_high_consumption`, `exists_admissible_transversality_fails` |
| [`BudgetConstraint.lean`](Papers/arxiv_2508_02596/BudgetConstraint.lean) | Subsection 3.1 | `martingaleDeflator`, `budget_constraint_stoppingTime`, `budget_constraint_real` (**Lemma 3.1**) |
| [`ValueFunction.lean`](Papers/arxiv_2508_02596/ValueFunction.lean) | Subsection 3.2 | `kappaThreshold`, `kappaThreshold_pos`, `kappaThreshold_erratum_counterexample`, `valueDisutility_lt_top`, `valueDisutility_pos`, `valueDisutility_smul`, `valueFunction_eq_power` (**Proposition 3.2**) |
| [`HJBEquation.lean`](Papers/arxiv_2508_02596/HJBEquation.lean) | Subsection 3.3 | `hamiltonianCV`, `hamiltonianMaxSup`, `hamiltonianMax`, `optimalConsumptionFeedback`, `optimalPortfolioFeedback`, `SolvesHJBMerton3`, `SolvesHJBClassical`, `DynamicProgrammingPrinciple`, `optimalValueConstant`, `powerValueReal_solvesHJB_imp_const_eq`, `hjb_nonuniqueness_zero_solution` (**Remark 3.5**) |
| [`CoxHuang.lean`](Papers/arxiv_2508_02596/CoxHuang.lean) | Section 3 | `valueDisutility_eq_top_of_nonpos`, `optimalValueConstant_le_objectiveDisutility`, `valueDisutility_eq_ofReal_optimal` |
| [`VerificationTools.lean`](Papers/arxiv_2508_02596/VerificationTools.lean) | Subsections 3.3–3.4 | `integrable_and_integral_localItoIntegral_eq_zero`, `exitTimeBall`, `ito_stopped_discount_identity`, `contMod` |
| [`StoppedIntegralExtension.lean`](Papers/arxiv_2508_02596/StoppedIntegralExtension.lean) | Subsection 3.3 | `lintegral_nnvolume_Ioi_add`, `lintegral_nnvolume_split_at`, `localItoIntegral_mul_stoppedMeasurable`, `itoProcess_mul_ite_lt`, `lintegral_stopped_mul_shiftedBrownian_eq` |
| [`StrategyConcatenation.lean`](Papers/arxiv_2508_02596/StrategyConcatenation.lean) | Subsection 3.3 | `stoppedValue_wealth_memLp_two`, `concatWealth`, `concatConsumption`, `concatPortfolio`, `concatStrategy_isAdmissible` |
| [`DPP.lean`](Papers/arxiv_2508_02596/DPP.lean) | Subsection 3.3 | `optimalValueConstant_solvesHJB`, `dynamicProgrammingPrinciple` (Eq. (3.8)) |
| [`HJBSupersolution.lean`](Papers/arxiv_2508_02596/HJBSupersolution.lean) | Subsection 3.3 | `valueFunction_hjb_supersolution` (**Proposition 3.3**, supersolution part) |
| [`HJBVerification.lean`](Papers/arxiv_2508_02596/HJBVerification.lean) | Subsection 3.3 | `valueFunction_hjb_subsolution`, `valueFunction_solvesHJB` (**Proposition 3.3**), `valueFunction_solvesHJBMerton3`, `hjb_nonuniqueness` (**Remark 3.5**), `valueConstant_eq` (**Proposition 3.4**) |
| [`HalfVerification.lean`](Papers/arxiv_2508_02596/HalfVerification.lean) | Subsection 3.4 | `optimalFeedbackMap`, `optimalWealthProcess`, `optimalStrategy_finiteHorizon_ito`, `optimalStrategy_finiteHorizon_expectation_ineq`, `optimalStrategy_finiteHorizon_tendsto_objective`, `optimalStrategy_isAdmissible`, `optimalStrategy_objectiveDisutility_eq`, `optimalStrategy_isOptimal` (**Theorem**), `optimalStrategy_wienerSpace_isOptimal`, `optimalStrategy_concrete_witness`, `valueReal_transversality_fails` |
| [`../arxiv-2508.02596.lean`](Papers/arxiv_2508_02596/) | All | Root umbrella module re-exporting all submodules |

## Source Correspondence

| Paper Item | Source Reference | Lean Declaration |
| --- | --- | --- |
| Black–Scholes market, wealth SDE, $\mathcal{A}(x)$, Eq. (2.3), $V(x)$ | Section 2, Eq. (2.2)–(2.4) | `MertonParams`, `IsWealthProcess`, `IsAdmissible`, `valueFunction`, `IsOptimalStrategy` |
| **Lemma 3.1** (martingale deflator budget constraint) | Subsection 3.1, Eq. (3.1) | `budget_constraint_stoppingTime`, `budget_constraint_real` |
| **Proposition 3.2** (finiteness, $V(x) \neq 0$, homogeneity, power form) | Subsection 3.2, Eq. (3.2) | `valueDisutility_lt_top`, `valueDisutility_pos`, `valueDisutility_smul`, `valueFunction_eq_power` |
| Dynamic Programming Principle (Eq. (3.8)) | Subsection 3.3, Eq. (3.8) | `dynamicProgrammingPrinciple` |
| **Proposition 3.3** ($V$ solves HJB Eq. (3.3) / Eq. (3.7) classically on $(0,\infty)$) | Subsection 3.3, Eq. (3.3), Eq. (3.7) | `valueFunction_hjb_supersolution`, `valueFunction_hjb_subsolution`, `valueFunction_solvesHJB`, `valueFunction_solvesHJBMerton3` |
| **Proposition 3.4** (explicit value constant $a$) | Subsection 3.3, Eq. (3.15) | `valueConstant_eq` |
| **Remark 3.5** (non-uniqueness of HJB solutions without boundary conditions) | Subsection 3.3, Eq. (3.3) | `hjb_nonuniqueness_zero_solution`, `hjb_nonuniqueness` |
| **Theorem** (half-verification & optimality of $(\widehat{c}, \widehat{\pi})$ without transversality) | Subsection 3.4, Eq. (3.16)–(3.21) | `optimalStrategy_finiteHorizon_ito`, `optimalStrategy_finiteHorizon_expectation_ineq`, `optimalStrategy_finiteHorizon_tendsto_objective`, `optimalStrategy_isAdmissible`, `optimalStrategy_objectiveDisutility_eq`, `optimalStrategy_isOptimal`, `optimalStrategy_wienerSpace_isOptimal`, `optimalStrategy_concrete_witness` |
| Transversality failure for $\gamma > 1$ under $c_t = \alpha X_t, \pi_t \equiv 0$ ($\alpha \ge 0$) | Subsection 3.5, Eq. (3.22) | `transversality_fails_high_consumption`, `exists_admissible_transversality_fails`, `valueReal_transversality_fails` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for the sign typo in the consumption threshold $\kappa_0$ at line 923 of `2025-07-31_FINAL2.tex` (`arXiv:2508.02596v1`).

Source file audited: `2025-07-31_FINAL2.tex` (`arXiv:2508.02596v1`).

### 1. Sign typo in the consumption threshold $\kappa_0$ (`Subsection 3.2`, line 923)

- **Compiled location**: `2025-07-31_FINAL2.tex`, Subsection 3.2,
  proof of Proposition 3.2, line 923:
  $$\kappa_0 \;:=\; \frac{\rho}{\gamma - 1} - r - \frac{\lambda^2}{2\gamma} \;>\; 0.$$
- **Mathematical issue**: Under the standing high risk aversion finiteness assumption
  Eq. (2.3) ($\gamma > 1$ and $\rho > (1 - \gamma)(r + \lambda^2 / (2\gamma))$),
  dividing by $\gamma - 1 > 0$ yields
  $$\frac{\rho}{\gamma - 1} > -\left(r + \frac{\lambda^2}{2\gamma}\right)
  \iff \frac{\rho}{\gamma - 1} + r + \frac{\lambda^2}{2\gamma} > 0.$$
  With the printed minus signs, the quantity $\frac{\rho}{\gamma - 1} - r - \frac{\lambda^2}{2\gamma}$
  need not be positive (and the interval $(0, \kappa_0)$ can be empty), nor does $\kappa < \kappa_0$
  ensure negativity of the exponential decay rate $(1 - \gamma)(r - \kappa + \lambda^2 / (2\gamma)) - \rho$
  on line 938, which expands as $(\gamma - 1)\bigl(\kappa - (\frac{\rho}{\gamma - 1} + r + \frac{\lambda^2}{2\gamma})\bigr)$.
- **Formal counterexample**: For the admissible parameter tuple $(r, \sigma, \lambda, \rho, \gamma) = (1, 1, 0, 0, 2)$
  satisfying $\sigma = 1 > 0$, $\gamma = 2 > 1$, and $(1 - 2)(1 + 0) = -1 < 0 = \rho$, the printed
  expression evaluates to $0/1 - 1 - 0 = -1 < 0$. Formalized in
  [`Papers.arxiv_2508_02596.kappaThreshold_erratum_counterexample`](Papers/arxiv_2508_02596/ValueFunction.lean).
- **Sharp repair**: Define
  $$\kappa_0 := \frac{\rho}{\gamma - 1} + r + \frac{\lambda^2}{2\gamma} > 0,$$
  formalized in [`Papers.arxiv_2508_02596.kappaThreshold`](Papers/arxiv_2508_02596/ValueFunction.lean) and proved strictly
  positive under Eq. (2.3) in [`Papers.arxiv_2508_02596.kappaThreshold_pos`](Papers/arxiv_2508_02596/ValueFunction.lean),
  which makes the decay exponent $(1 - \gamma)(r - \kappa + \lambda^2 / (2\gamma)) - \rho = (\gamma - 1)(\kappa - \kappa_0)$
  strictly negative for every $\kappa \in (0, \kappa_0)$.
