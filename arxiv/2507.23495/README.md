# Incorporating Structural Uncertainty in Causal Decision Making (`arXiv:2507.23495v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, propositions, theorems, examples, and analytical comparative statics in Maurits Kaptein, *Incorporating structural uncertainty in causal decision making* (`arXiv:2507.23495v1`).

## Formalization Notes

During formalization of Maurits Kaptein, *Incorporating structural uncertainty in causal decision making* (`arXiv:2507.23495v1`, `BivariateCausalDecisions.tex`), five statement refinements or clarifications were documented alongside compiling counterexamples and sharp repairs in [`Papers/arxiv_2507_23495/WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) and [`Papers/arxiv_2507_23495/Optimality.lean`](Papers/arxiv_2507_23495/Optimality.lean).

### 1. Proposition 1 (`BivariateCausalDecisions.tex:256-263`): Uniqueness of Limiting Optimal Actions & Midpoint Divergence

- **Source statement**: Proposition 1 states that as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$, $a_{MA} \to a_{MS}$ and both converge to "the optimal action under $\mathcal{G}_1$" (and symmetrically to "the optimal action under $\mathcal{G}_2$" as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$), and remarks that maximum divergence occurs at $P(\mathcal{G}_1 \mid \mathbf{D}) = P(\mathcal{G}_2 \mid \mathbf{D}) = 0.5$.
- **Note**: Without assuming that the optimal action under $\mathcal{G}_1$ (respectively $\mathcal{G}_2$) is unique, the set of minimizers of $R_1$ (respectively $R_2$) can contain multiple points, allowing $a_{MA}(p_1)$ and $a_{MS}(p_1)$ to select distinct minimizers as $p_1 \to 1$. Moreover, for general asymmetric Bayes loss-minimizing actions, maximum action divergence $|a_{MA}(p_1) - a_{MS}(p_1)|$ need not occur at $p_1 = 1/2$.
- **Counterexamples**:
  - `Papers.arxiv_2507_23495.counterexample_prop1_nonunique` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) takes $A = [0, 1]$, $R_1(a) = 0$, and $R_2(a) = a$. Every $a \in [0, 1]$ is optimal under $\mathcal{G}_1$, yet for every $p_1 \in [1/2, 1)$ the unique model-averaging action is $a_{MA}(p_1) = 0$ while $a_{MS}(p_1) = 1$ is a valid model-selection action at distance $1$.
  - `Papers.arxiv_2507_23495.counterexample_prop1_midpoint_divergence` takes $A = [0, 1]$, $R_1(a) = 2a$, and $R_2(a) = 1 - a$ (unique minimizers $a^*_1 = 0, a^*_2 = 1$): at $p_1 = 1/2$ both strategies uniquely select $0$ (distance $0$), whereas at $p_1 = 2/5$ we have $a_{MA} = 0$ and $a_{MS} = 1$ (distance $1 > 0$).
- **Formalization**: Assuming a unique minimizer $a^*_1$ of $R_1$ on compact $A$ (respectively $a^*_2$ of $R_2$), `tendsto_modelAveragingAction_one` and `tendsto_dist_modelAveraging_modelSelection_one` (respectively `tendsto_modelAveragingAction_zero` and `tendsto_dist_modelAveraging_modelSelection_zero`) prove that both $a_{MA}(p_1)$ and $a_{MS}(p_1)$ converge to $a^*_1$ (respectively $a^*_2$) and $\mathrm{dist}(a_{MA}(p_1), a_{MS}(p_1)) \to 0$. Under convex action averaging (`convexActionAveraging_dist_ms_le_midpoint`) and quadratic marginal-effect loss (`quadratic_expected_loss_diff_le_midpoint`), maximum divergence occurs at $p_1 = 1/2$.

### 2. Proposition 2 (`BivariateCausalDecisions.tex:268-270`): Unimodality / Convexity for Decision Convergence

- **Source statement**: Proposition 2 states that if $|a^*_1 - a^*_2| \le \varepsilon$, then regardless of structural uncertainty magnitude, $|a_{MA} - a_{MS}| \le \varepsilon$.
- **Note**: Under Assumption 1 (`BivariateCausalDecisions.tex:152-160`, compact action space and continuous expected losses) alone—even when $a^*_1$ and $a^*_2$ are unique—non-convex or multimodal losses $R_1, R_2$ can produce a weighted average $p_1 R_1 + (1 - p_1) R_2$ whose global minimizer $a_{MA}$ jumps far outside $[a^*_1, a^*_2]$.
- **Counterexample**: `Papers.arxiv_2507_23495.counterexample_prop2_general_continuous` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) constructs continuous piecewise-linear losses $R_1, R_2$ on $A = [-1, 1]$ with unique minimizers $a^*_1 = -1/20$ and $a^*_2 = 1/20$ ($|a^*_1 - a^*_2| = 1/10$), yet at $p_1 = 1/2$ the unique model-averaging action is $a_{MA} = 1$, giving $|a_{MA} - a_{MS}| = 21/20 > 1/10$.
- **Formalization**: When $R_1$ and $R_2$ are unimodal around $a^*_1$ and $a^*_2$ on $A \subseteq \mathbb{R}$, `unimodal_modelAveraging_mem_Icc`, `unimodal_modelAveraging_dist_le`, and `unimodal_modelAveraging_dist_le_eps` show $a_{MA} \in [\min(a^*_1, a^*_2), \max(a^*_1, a^*_2)]$ and $|a_{MA} - a_{MS}| \le |a^*_1 - a^*_2| \le \varepsilon$ (and `convexActionAveraging_dist_le` covers convex action combinations $a_{MA} = p_1 a^*_1 + (1 - p_1) a^*_2$).

### 3. Proposition 3 (`BivariateCausalDecisions.tex:292-300`): Lower Bound Under $\kappa$-Sensitivity

- **Source statement**: Given Definition 1 (`BivariateCausalDecisions.tex:275-279`, $|L(a_1, \mathcal{G}_i, \boldsymbol{\theta}_i) - L(a_2, \mathcal{G}_i, \boldsymbol{\theta}_i)| \ge \kappa \delta$ whenever $|a_1 - a_2| \ge \delta$) and $\Delta = |a^*_1 - a^*_2| > 0$, Proposition 3 claims
  $$\mathbb{E}[L(a_{MS}, \mathcal{G}^{\text{true}}, \boldsymbol{\theta}^{\text{true}})] - \mathbb{E}[L(a_{MA}, \mathcal{G}^{\text{true}}, \boldsymbol{\theta}^{\text{true}})] \ge \kappa \cdot \Delta \cdot \min\{P(\mathcal{G}_1 \mid \mathbf{D}), P(\mathcal{G}_2 \mid \mathbf{D})\} \cdot P_{\text{err}}.$$
- **Note**: For linear (or piecewise-linear) $\kappa$-sensitive losses, the minimizer of $p_1 L_1(a) + (1 - p_1) L_2(a)$ can coincide with the model-selection action $a_{MS}$ even when $p_1 \in (1/2, 1)$ and $\Delta > 0$, yielding zero expected loss reduction while the right-hand side is strictly positive; convex action averaging can even incur strictly higher expected loss than model selection.
- **Counterexample**: `Papers.arxiv_2507_23495.counterexample_prop3` and `counterexample_prop3_unique_and_actionAveraging` in [`WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean) take $A = [0, 1]$, $L_1(a) = a$, and $L_2(a) = 1 - a$. Both losses are $1$-sensitive with unique minimizers $a^*_1 = 0$ and $a^*_2 = 1$ ($\Delta = 1$), yet at $p_1 = 3/5$ ($p_2 = 2/5 = P_{\text{err}}$) both strategies uniquely choose $a_{MS} = a_{MA} = 0$, incurring zero loss difference against the claimed lower bound $1 \cdot 1 \cdot (2/5) \cdot (2/5) = 4/25$ (while convex action averaging $a'_{MA} = 2/5$ yields $-2/25 < 0$).
- **Formalization**: Two sharp bounds hold unconditionally:
  1. `modelAveragedLoss_le_of_isModelAveragingAction` proves non-negativity of the posterior expected loss advantage: $0 \le R_{\mathrm{MA}}(a_{MS}) - R_{\mathrm{MA}}(a_{MA})$.
  2. For the quadratic intervention loss $L(a) = \frac{1}{2}(E_i - a)^2 + \lambda a^2$ of Section 6.4 (whose curvature is $\kappa = 1 + 2\lambda$), `quadratic_expected_loss_diff_exact` establishes the exact identity
     $$\Delta L = \frac{1 + 2\lambda}{2} \Delta^2 \min(p_1, 1 - p_1)^2,$$
     scaling quadratically in $\Delta$ and $\min(p_1, 1 - p_1)$.

### 4. Theorem 2 (`BivariateCausalDecisions.tex:358-386`): Measure-Theoretic Regularity for General Measurable Rules

- **Source statement**: Theorem 2 states that under Assumptions 1 and 2, $\delta(\mathbf{D}) = a_{MA}$ minimizes frequentist risk $R(\delta) = \mathbb{E}[L(\delta(\mathbf{D}), \mathcal{G}^{\text{true}}, \boldsymbol{\theta}^{\text{true}})]$ over all measurable decision rules.
- **Note**: In `HierarchicalCausalModel`, Bayesian disintegration is stated for fixed actions $a \in \mathcal{A}$. Passing from fixed actions to general measurable decision rules $\delta : \mathcal{D} \to A$ without postulating a regular conditional probability kernel requires standard approximation and dominated-convergence regularity.
- **Formalization**: `frequentistRisk_eq_expected_posterior_of_measurable` and `frequentist_optimal_modelAveraging` in [`Optimality.lean`](Papers/arxiv_2507_23495/Optimality.lean) assume `[MetricSpace 𝒜]`, `[BorelSpace 𝒜]`, continuity of $L(\cdot, \omega)$ and $R_i(\cdot, d)$ on compact nonempty $A$, measurability of $\delta_{MA}$ and $\delta$, and integrable uniform dominating envelopes `boundLoss` and `boundPost`, proving the law of total expectation and frequentist optimality via simple-function approximation (`SimpleFunc.approxOn`) and dominated convergence. For finite-range measurable rules (such as binary treatment rules $\delta(\mathbf{D}) \in \{0, 1\}$), `frequentistRisk_eq_expected_posterior_of_finiteRange` and `frequentist_optimal_modelAveraging_of_finiteRange` hold without metric, continuity, or envelope hypotheses.

### 5. Example 3 (`BivariateCausalDecisions.tex:402-413`): Action Averaging vs. Bayes Loss-Minimizing Model Averaging

- **Source statement**: Example 3 states that under the hard-threshold loss $L(a, \mathcal{G}_i, \boldsymbol{\theta}_i) = 0$ if $|\mathrm{ATE}_i \cdot a| > \tau$ and $M$ otherwise ($M \gg 0$, $\tau > 0$), when competing structures imply opposite-sign effects and $P(\mathcal{G}_1 \mid \mathbf{D}) \approx 0.5$, "model averaging may yield $a \approx 0$, incurring loss $M$ under both structures," whereas model selection may avoid loss entirely.
- **Note**: By Theorem 1 (`bayes_optimal_le_modelSelection`), Bayes loss-minimizing model averaging (`IsModelAveragingAction`, Eq. (15)) can never incur strictly higher posterior expected loss than model selection; in fact, $a = 1$ achieves loss $0$ under both $\mathrm{ATE}_1 = 1$ and $\mathrm{ATE}_2 = -1$ when $0 < \tau < 1$. The $a = 0$ failure occurs specifically for convex action averaging $p_1 a^*_1 + (1 - p_1) a^*_2$.
- **Formalization**: `extremeThresholdLoss_actionAveraging_fails` proves that convex action averaging $p_1 a^*_1 + (1 - p_1) a^*_2 = 0$ incurs expected loss $M$ while model selection $a_{MS} = 1$ incurs loss $0 < M$, and `extremeThresholdLoss_modelAveraging_optimal` confirms that $a = 0$ is not a Bayes model-averaging action and every `IsModelAveragingAction` achieves expected loss $0$.

## Source & Attribution

- **Title**: *Incorporating structural uncertainty in causal decision making*
- **Author(s)**: Maurits Kaptein
- **Copyright**: Copyright © 2025 Maurits Kaptein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23495 (`arXiv:2507.23495v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `Papers.arxiv_2507_23495` across the three concrete modules under [`Papers/arxiv_2507_23495/`](Papers/arxiv_2507_23495/).
- **Mathematical Coverage**: Covers all formal definitions, regularity and hierarchical-model assumptions, propositions, theorems, decision examples, and closed-form comparative statics in Sections 3–5 of `BivariateCausalDecisions.tex` (`arXiv:2507.23495v1`), including Section 6.1 and Sections 6.4–6.5. The empirical R Monte Carlo simulation tables/figures in Section 6.6 and qualitative future-work discussion in Sections 7–8 are prose/numerical only and contain no mathematical theorems.
- **Statement Discrepancies**: Five statement refinements and clarifications across Propositions 1–3, Theorem 2, and Example 3 are documented in `## Formalization Notes` alongside compiling counterexamples, sharp repairs, and exact optimality clarifications.

## Module Map

1. **[`Papers/arxiv_2507_23495/Framework.lean`](Papers/arxiv_2507_23495/Framework.lean)**:
   - Candidate bivariate causal graphs `BivariateGraph` ($\mathcal{G}_1 : X \to Y$ and $\mathcal{G}_2 : Y \to X$) and measure-theoretic structural causal models `ForwardSCM`, `ReverseSCM`, and `BivariateSCM` built from `MeasureTheory.ProbabilityMeasure` and `ProbabilityTheory.Kernel`.
   - Pearl's intervention operator `BivariateSCM.doX`, causal effect functional `causalEffect` ($\tau_i(x)$), average treatment effect `ate` ($\mathrm{ATE}_i$), marginal causal effect `marginalCausalEffect` ($E_i(x)$), and vanishing causal-effect theorems under $\mathcal{G}_2$ (`causalEffect_reverse_const`, `ate_reverse_eq_zero`, `marginalCausalEffect_reverse_eq_zero`).
   - Decision regularity conditions `RegularDecisionProblem` (Assumption 1), existence of optimal actions (`exists_optimalAction₁`, `exists_optimalAction₂`, `exists_modelSelectionAction`, `exists_modelAveragingAction`), and model selection (`IsModelSelectionAction`) vs. model averaging (`IsModelAveragingAction`).
   - Heteroskedastic and nonlinear DGP causal effect formulas (`heteroskedasticCausalEffect`, `nonlinearCausalEffect`, derivatives, and interval-integral ATE identities).
2. **[`Papers/arxiv_2507_23495/WhenMatters.lean`](Papers/arxiv_2507_23495/WhenMatters.lean)** (`BivariateCausalDecisions.tex:247-308`, Sections 6.4–6.5):
   - Proposition 1: Convergence of model-averaging and model-selection actions to the unique optimal action under $\mathcal{G}_1$ as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 1$ and under $\mathcal{G}_2$ as $P(\mathcal{G}_1 \mid \mathbf{D}) \to 0$, midpoint maximum divergence `convexActionAveraging_dist_ms_le_midpoint`, non-uniqueness counterexample `counterexample_prop1_nonunique`, and asymmetric midpoint counterexample `counterexample_prop1_midpoint_divergence`.
   - Proposition 2: Convex action averaging bound `convexActionAveraging_dist_le`, general continuous multimodal counterexample `counterexample_prop2_general_continuous`, and unimodal repair `unimodal_modelAveraging_mem_Icc` / `unimodal_modelAveraging_dist_le` / `unimodal_modelAveraging_dist_le_eps`.
   - Definition 1 & Proposition 3: $\kappa$-sensitivity `IsKappaSensitive`, linear-loss counterexamples `counterexample_prop3` and `counterexample_prop3_unique_and_actionAveraging`, Bayes-risk dominance `modelAveragedLoss_le_of_isModelAveragingAction`, and exact quadratic loss difference `quadratic_expected_loss_diff_exact`.
   - Examples 1–2 and Sections 6.4–6.5 comparative statics: binary treatment thresholds (`treatmentLoss`, `isOptimalActionOn_binary_treatment_one`, `isOptimalActionOn_binary_treatment_zero`), general and marginal quadratic intervention losses (`continuousInterventionLoss`, `quadraticInterventionLoss`), closed-form MA/MS actions (`quadraticModelAveraging_eq`, `quadraticModelSelection_eq`), and monotonicity in posterior certainty, effect magnitude $|E_1|$, and intervention cost $\lambda$.
3. **[`Papers/arxiv_2507_23495/Optimality.lean`](Papers/arxiv_2507_23495/Optimality.lean)**:
   - Assumption 2: Well-specified hierarchical Bayesian causal model `HierarchicalCausalModel` and two-component mixture constructor `HierarchicalCausalModel.ofTwoComponentMixture`.
   - Theorem 1: Bayesian optimality of model averaging (`bayes_optimal_posterior_loss`, `bayes_optimal_isMinOn`, `bayes_optimal_le_modelSelection`).
   - Theorem 2: Frequentist risk `frequentistRisk`, law of total expectation for finite-range and general measurable decision rules (`frequentistRisk_eq_expected_posterior_of_finiteRange`, `frequentistRisk_eq_expected_posterior_of_measurable`), and frequentist optimality of model averaging (`frequentist_optimal_modelAveraging_of_finiteRange`, `frequentist_optimal_modelAveraging`).
   - Proposition 4 & Example 3: Suboptimality under posterior misspecification (`misspecified_posterior_suboptimal`), failure of action averaging vs. optimality of Eq. (15) model averaging under hard-threshold losses (`extremeThresholdLoss_actionAveraging_fails`, `extremeThresholdLoss_modelAveraging_optimal`), and joint non-vacuity witness `nonvacuous_hierarchical_model_witness`.
