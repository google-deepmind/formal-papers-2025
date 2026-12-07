# Utility Maximization with Transient Price Impact (`arXiv:2511.12093v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market where price impact is transient"* (`arXiv:2511.12093v2`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *On the utility problem in a market where price impact is transient*
- **Author(s)**: Lóránt Nagy, Miklós Rásonyi
- **Copyright**: Copyright © 2026 Lóránt Nagy, Miklós Rásonyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12093 (`arXiv:2511.12093v2`); arXiv q-fin.PM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, assumptions, lemmas, propositions, examples, and the main existence theorem of `arXiv:2511.12093v2` (`impfin.tex`) under standard Lean axioms:

- **Discrete-Time Transient Impact Model (Section 2)**: Filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^T, P)$ with $T \ge 2$ and $P$-trivial initial $\sigma$-algebra $\mathcal{F}_0$; predictable strategies $\mathcal{A}$ and liquidating strategies $\mathcal{A}_0$; exponential resilience decay $\rho_{j,t}$, recursive half-spread $\zeta_t^X$, cash account $\xi_t^X$, explicit double-sum representation, utility integrability assumptions, and uniform market depth lower bound $\delta_t \ge \delta > 0$.
- **Single-Step Dynamic Programming Machinery (Sections 3–4)**: Step innovation $\kappa_{d+1}$ and quadratic upper bound $\lambda_t(\omega, h)$; Carathéodory continuous conditional expectation version $L(\omega, x, j, h)$; $-\infty$ wealth limit via reverse Fatou's lemma; action-truncation bound; pointwise continuous essential supremum version $G(\omega, x, j)$; substitution stability for $\mathcal{H}$-measurable state inputs; measurable optimal action selection $H^*$ via cell discretization and Kabanov–Stricker random subsequences; action-independent upper envelope $\bar{G}(\omega, x)$; and local cube lower bounds.
- **Backward Induction & Optimal Strategy Existence (Section 5 & Theorem 2.4)**: Terminal liquidation boundary step $\tilde{G}_{T-1}$, penultimate envelope $\hat{G}_{T-1}$, uniform cube lower bound, full backward value-function tower $\tilde{G}_{T-1}, \ldots, \tilde{G}_0$, forward candidate strategy construction $X^*(z) \in \mathcal{A}_0$, and attainment of $\bar{u}(z) = \tilde{G}_0(z) = \sup_{X \in \mathcal{A}_0} \mathbb{E}[u(z + \xi_T^X - B)]$.
- **Counterexamples & Numerical Non-Concave Utility Example (Section 2)**: Non-convexity of attainable terminal cash sets, non-concavity of indirect utility even for concave $u$, non-necessity of monotone depth/resilience, and the four-period $\mathrm{Bernoulli}(0.77)$ numerical example with shifted logistic utility.

## Module Map

### Paper Modules (`Papers.arxiv_2511_12093`)

- [`Papers/arxiv_2511_12093.lean`](Papers/arxiv_2511_12093/): Root umbrella importing and re-exporting all nine modules below.
- [`MarketModel.lean`](Papers/arxiv_2511_12093/MarketModel.lean): Market primitives (`TransientMarket`), initial $\sigma$-algebra triviality (`IsTrivialSigmaAlgebra`), strategies (`IsAdmissibleStrategy`, `IsLiquidatingStrategy`, `strategyIncrement`, `strategyFromIncrements`), dynamics (`discount`, `spread`, `cashAccount`, `cashAccount_eq_explicit`), extended-real expected utility (`expectedUtility`), utility/depth hypotheses (`IsAdmissibleUtility`, `isAdmissibleUtility_of_concave`, `HasDepthLowerBound`), and innovation bounds (`innovation`, `lambdaBound`, `innovation_le_lambda`).
- [`SingleStepDefs.lean`](Papers/arxiv_2511_12093/SingleStepDefs.lean): Single-step assumptions (`HasStepRegularity`, `HasStepUpperEnvelope`, `HasStepLowerBound`), continuous conditional expectation version (`IsCondExpVersion`, `exists_continuous_condExpVersion`), truncation and substitution identities (`condExp_indicator_singleStepPayoff_ae_eq`, `integrable_singleStepPayoff_comp_iff_and_expectedUtility_eq`), and $-\infty$ asymptotic behavior (`condExpVersion_tendsto_atBot_iSup`, `condExpVersion_tendsto_atBot_of_zero`).
- [`SingleStepCutoff.lean`](Papers/arxiv_2511_12093/SingleStepCutoff.lean): Action-truncation threshold (`exists_actionCutoff_le`) and pointwise continuous conditional essential supremum (`IsPointwiseEssSupVersion`, `exists_pointwise_essSup_condExpVersion`).
- [`SingleStepSelection.lean`](Papers/arxiv_2511_12093/SingleStepSelection.lean): Substitution into conditional essential suprema (`actionPayoffFamilyComp`, `isFamilyEssSup_comp_pointwiseEssSupVersion`), measurable optimal action selection (`exists_optimal_action`), action-independent upper envelope (`exists_upperEnvelope_of_pointwiseEssSup`), and uniform cube lower bound (`exists_lowerBound_of_pointwiseEssSup`).
- [`ContinuousVersionComp.lean`](Papers/arxiv_2511_12093/ContinuousVersionComp.lean): Substitution of measurable random vectors into continuous versions of conditional expectations (`condExp_indicator_piReal_eq`, `integrable_and_expectedUtility_piReal_eq`, `condExp_piReal_comp_of_integrable`).
- [`TerminalStep.lean`](Papers/arxiv_2511_12093/TerminalStep.lean): Terminal value (`terminalValue`), liquidation vector (`liquidateVec`), penultimate payoff (`terminalLiquidationPayoff`), and base step of backward induction (`exists_penultimate_value`).
- [`DynamicProgramming.lean`](Papers/arxiv_2511_12093/DynamicProgramming.lean): Almost-sure constancy on $P$-trivial $\sigma$-algebras (`ae_eq_integral_of_isTrivialSigmaAlgebra`), backward dynamic programming tower (`exists_dynamicProgramming_values`), and main optimal strategy existence theorems (`exists_optimal_liquidatingStrategy`, `exists_optimal_liquidatingStrategy_integral`, `exists_optimal_liquidatingStrategy_with_valueZero`).
- [`ConvexityExamples.lean`](Papers/arxiv_2511_12093/ConvexityExamples.lean): Counterexamples for non-convex attainable cash sets (`not_convex_dominatedTerminalCash`), non-monotone depth/resilience (`not_hasMonotoneDepthResilience_diffusion`), and non-concave indirect utility (`not_differentiableAt_oneStepReturnUtility_two`, `not_concaveOn_oneStepReturnUtility`).
- [`NumericalExample.lean`](Papers/arxiv_2511_12093/NumericalExample.lean): Explicit four-period $\mathrm{Bernoulli}(0.77)$ non-concave utility numerical example (`logistic`, `numexUtility`, `numexMarket`, `numexGrid`, `numexGridValue₀`, `numexTestStrategy`, `numexUtility_le_numexGridValue₀`, `numexUtility_four_lt_numexGridValue₀_four`).

### Shared Mathematical Prerequisites (`PaperLib`)

- `PaperLib.MeasureTheory.Function.FamilyEssSup`: Lattice-closed countable essential suprema of measurable function families (`IsFamilyEssSup`, `familyEssSup`, `exists_countable_subfamily_iSup_ae_eq`).
- `PaperLib.MeasureTheory.Function.RandomSubsequence`: Kabanov–Stricker measurable random subsequence extraction (`exists_measurable_subseq_tendsto_ae`, `exists_measurable_subseq_tendsto_trim_ae`).
- `PaperLib.MeasureTheory.Function.ContinuousCondExp`: Continuous versions of conditional expectations indexed by $\mathbb{R}^n$ (`exists_continuous_condExp_piReal`).
- `PaperLib.MeasureTheory.Function.CaratheodoryEssSup`: Pointwise continuous essential suprema of Carathéodory conditional expectation kernels (`exists_pointwise_continuous_essSup_piReal`).
