# Isolated Vertices in Two Duplication-Divergence Models with Edge Deletion (`arXiv:2501.11077v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, recursion formulas, martingale
concentration tools, and asymptotic degree-count theorems of `arXiv:2501.11077v1` inside
`namespace Papers.arxiv_2501_11077`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three localized statement discrepancies encountered while formalizing
Tiffany Y. Y. Lo, Gesine Reinert, and Ruihua Zhang, *"Isolated vertices in two
duplication-divergence models with edge deletion"*, `arXiv:2501.11077v1`
(`arxiv_main.tex`), together with machine-checked counterexamples on
the paper's canonical `SimpleGraph (Fin m)` trajectory models and the corresponding sharp repaired
theorems.

### 1. Pure-deletion isolated-vertex limit at `q = q_m = 0` (Section 3, lines 257–258)

- **Compiled source statement (`arxiv_main.tex`, lines 257–258, `arXiv:2501.11077v1`)**:
  After observing that when $q = q_m = 0$ for $m \ge m_0$, Model A has at least $m - m_0$ isolated
  vertices at time $m$ (out of $N_m = m$ vertices) and Model B has fixed vertex count $m_0$ with
  all vertices selected for edge deletion within a finite time almost surely, line 258 concludes:
  *"Consequently, in both models, $N_{m,0}/N_m \to 0$ almost surely as $m \to \infty$ if $q = 0$."*
- **Mathematical analysis**:
  Both preceding observations imply that almost all (respectively, eventually all) vertices are
  isolated, so the almost-sure limit of the isolated-vertex proportion $N_{m,0}/N_m$ is $1$ rather
  than $0$ (a typographical `0` for `1` on line 258).
- **Machine-checked counterexamples and adjusted formulations**:
  - **Model A (`Papers/arxiv-2501.11077/ModelAExtremal.lean`)**: for every $m_0 \ge 1$,
    $p, r \in [0, 1]$, and initial graph $G_0 : \mathrm{SimpleGraph}(\mathrm{Fin}\ m_0)$,
    `Papers.arxiv_2501_11077.ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero` proves
    $N_{m,0}/m \to 1$ almost surely, and
    `Papers.arxiv_2501_11077.not_ae_tendsto_modelADegreeCount_zero_div_zero_of_q_eq_zero` refutes
    almost-sure convergence of $N_{m,0}/m$ to $0$.
  - **Model B (`Papers/arxiv-2501.11077/ModelB.lean`)**: for every $m_0 \ge 1$,
    $G_0 : \mathrm{SimpleGraph}(\mathrm{Fin}\ m_0)$, and sequences $p_k, r_k \in [0, 1]$ ($k \ge m_0$)
    with $q_k = 0$, `Papers.arxiv_2501_11077.ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero`
    proves $N_{m,0}/N_m \to 1$ almost surely, and
    `Papers.arxiv_2501_11077.not_ae_tendsto_modelBDegreeCount_zero_div_zero_of_q_eq_zero` refutes
    almost-sure convergence of $N_{m,0}/N_m$ to $0$.

### 2. Leading denominator in Theorem 3.1 (lines 261–268 and 749–755)

- **Compiled source statement (`arxiv_main.tex`, lines 261–268; proof in Section 6, lines 742–759,
  `arXiv:2501.11077v1`)**:
  Theorem 3.1 states that for Model A with $u := 1 - 2q(1 - r) > 0$,
  $$\frac{2(1 - q)}{u} - O(m^{-u}) \le \mathbb{E}\!\left(\frac{N_{m,0}}{m}\right) \le \frac{3(1 - q) + pq(1 - r)}{u} + O(m^{-u}).$$
- **Mathematical analysis**:
  In the proof (lines 744–755), the expected count satisfies
  $\mathbb{E} N_{m+1,0} \le \mathbb{E} N_{m,0}(1 - u/m) + V$ with $V = 3(1 - q) + pq(1 - r)$ and
  corresponding lower drift $v = 2(1 - q)$. Dividing both sides by $m + 1$ to form
  $g(m + 1) = \mathbb{E}(N_{m+1,0})/(m + 1)$ gives
  $$g(m + 1) \le g(m)\frac{m - u}{m + 1} + \frac{V}{m + 1} = g(m)\!\left(1 - \frac{u + 1}{m + 1}\right) + \frac{V}{m + 1},$$
  rather than $g(m)(1 - u/m) + V/m$ (line 750). Thus the stationary leading constants have
  denominator $u + 1 = 2(1 - q(1 - r))$ rather than $u$, matching the concentration constants
  $v / (u + 1) = \rho_0(q, r)$ and $V / (u + 1) = \rho_1(p, q, r)$ in Theorem 3.2 (lines 784–786),
  with sharp remainder $O(m^{-(u + 1)})$ (and hence also $O(m^{-u})$). In particular, at the
  interior-rate parameter choice $(p, q, r) = (0, 3/4, 1)$, one has $u = 1 > 0$ and unedited lower
  constant $2(1 - q)/u = 1/2 \in (0, 1)$, whereas $\mathbb{E}(N_{m,0}/m) \le \rho_1(0, 3/4, 1) + O(m^{-2}) = 3/8 + O(m^{-2})$.
- **Machine-checked counterexample and adjusted formulations (`Papers/arxiv-2501.11077/ModelAConcentration.lean`)**:
  - **Counterexample**: `Papers.arxiv_2501_11077.not_exists_unedited_mean_lower_bound` proves
    that for every $m_0 \ge 1$ and every initial graph $G_0 : \mathrm{SimpleGraph}(\mathrm{Fin}\ m_0)$
    at $(p, q, r) = (0, 3/4, 1)$, there is no constant $C > 0$ such that
    $2(1 - q)/u - C m^{-u} \le \mathbb{E}(N_{m,0}/m)$ holds for all $m \ge m_0$.
  - **Adjusted formulations**: `Papers.arxiv_2501_11077.exists_integral_modelADegreeCount_zero_div_bounds_sharp`
    establishes the sharp $O(m^{-(u + 1)})$ two-sided bounds with denominator $u + 1$ for all
    $0 \le u$, and `Papers.arxiv_2501_11077.exists_integral_modelADegreeCount_zero_div_bounds` /
    `Papers.arxiv_2501_11077.exists_integral_modelADegreeCount_zero_div_ddRho_bounds` give the
    corresponding $O(m^{-u})$ and $(\rho_0, \rho_1)$ formulations for $u > 0$.

### 3. Parameter range in the example following Corollary 3.1 (Section 3, lines 339–340)

- **Compiled source statement (`arxiv_main.tex`, lines 339–340, `arXiv:2501.11077v1`)**:
  Following Corollary 3.1, lines 339–340 state: *"An example of $(p,q,r)$ that
  satisfies the assumption of Item 2 in Corollary 3.1 is $r = 1$, $q \ge 1/3$, and then $p$ can be
  any value in $[0, 1]$."*
- **Mathematical analysis**:
  1. Item 2 (line 332) assumes the strict inequality
     $q > 1 / (3 - (p + 2)(1 - r))$ and concludes $\rho_1 < 1$; at $r = 1$ and $q = 1/3$,
     $1 / (3 - (p + 2)(1 - 1)) = 1/3$ so strict inequality does not hold and $\rho_1(p, 1/3, 1) = 1$.
  2. Corollary 3.1 assumes that $(p, q, r)$ satisfy the hypotheses of Theorem 3.2, including
     $\tau(p, q) = (6 - 4p + p^2)q - 3 < 1$. At $p = 0$, $\tau(0, q) = 6q - 3 < 1 \iff q < 2/3$, so
     for $q \ge 2/3$ the condition $\tau(p, q) < 1$ does not hold across all $p \in [0, 1]$.
  Restricting $q$ to the open interval $1/3 < q < 2/3$ at $r = 1$ ensures that every $p \in [0, 1]$
  satisfies all hypotheses of Corollary 3.1(2) simultaneously.
- **Machine-checked counterexamples and adjusted formulation (`Papers/arxiv-2501.11077/ModelAConcentration.lean`)**:
  - **Counterexamples**: `Papers.arxiv_2501_11077.ddRho1_one_third_one_eq_one` and
    `Papers.arxiv_2501_11077.not_ddRho1_lt_one_at_one_third` verify that at $r = 1, q = 1/3$,
    $(3 - (p + 2)(1 - 1))^{-1} < q$ and $\rho_1(p, 1/3, 1) < 1$ both fail;
    `Papers.arxiv_2501_11077.not_ddTau_zero_lt_one_of_two_thirds_le` verifies that
    $\tau(0, q) < 1$ fails for every $q \ge 2/3$.
  - **Formalization**: `Papers.arxiv_2501_11077.ddRho1_lt_one_and_ddTau_lt_one_of_one_third_lt_lt_two_thirds`
    proves that for $r = 1$, $1/3 < q < 2/3$, and every $p \in [0, 1]$, all hypotheses of
    Corollary 3.1(2) hold simultaneously and $\rho_1(p, q, 1) < 1$.

## Source & Attribution

- **Title**: *Isolated vertices in two duplication-divergence models with edge deletion*
- **Author(s)**: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua Zhang
- **Copyright**: Copyright © 2025 Tiffany Y. Y. Lo, Gesine Reinert, Ruihua Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11077 (`arXiv:2501.11077v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, remarks with mathematical claims, lemmas,
  propositions, theorems, and corollaries in Sections 2–6 of `arXiv:2501.11077v1` are formalized on
  `SimpleGraph (Fin n)` and canonical Ionescu-Tulcea trajectory probability measures
  (`MeasureTheory.Measure`, `MeasureTheory.Filtration`, `MeasureTheory.Supermartingale`,
  `MeasureTheory.TendstoInMeasure`, and `TauCeti` Poisson-binomial distributions).
- **Empirical plots**: The Monte Carlo simulation plots in Figure 2 (Section 3) and Figures 3–5
  (Appendix) are numerical illustrations and are outside the theorem scope.
- **Statement discrepancies**: Three localized statement discrepancies in Section 3 (the $q = 0$
  pure-deletion limit direction, the denominator $u + 1$ vs. $u$ in Theorem 3.1, and the universal
  $p \in [0, 1]$ parameter interval in the post-Corollary 3.1 example) are documented with
  machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2501.11077/Parameters.lean` | Drift/moment parameters `ddParamU`, `ddTau`, `ddKappa`, proportion constants `ddRho0`, `ddRho1`, `ddTheta0`, `ddTheta1`, limiting distribution `ddLimitingDist`, martingale rate functions `weakBMAlpha`, `weakBMBeta`, Remark 3.3(1) and Remark 4.4 parameter inequalities |
| `Papers/arxiv-2501.11077/GammaAsymptotics.lean` | Gamma-ratio product and telescoping identities, Gautschi–Stirling asymptotic bounds, finite power-logarithmic sum estimates, Kronecker's lemma, Stolz–Cesàro lower bounds, probability-mass limit lemma |
| `Papers/arxiv-2501.11077/MartingaleWeights.lean` | Deterministic integrating weights `weakBMWeight`, Doob decomposition, `L²` Pythagorean identity, Markov–Chebyshev tail bounds, inverse-weighted martingale convergence |
| `Papers/arxiv-2501.11077/MartingaleTool.lean` | Lemma 5.1 quantitative lower, upper, and two-sided concentration inequalities and Backhausz–Móri almost-sure asymptotic lower-bound tool |
| `Papers/arxiv-2501.11077/GraphStep.lean` | Duplication-divergence (`dupDivStepGraph`), deletion-and-addition (`delAddStepGraph`), and deletion-only (`delOnlyStepGraph`) transitions on `SimpleGraph (Fin n)` and degree-count (`degreeCount`) algebra |
| `Papers/arxiv-2501.11077/StepExpectation.lean` | One-step expectation operators (`dupDivExpectation`, `modelAStepExpectation`, `modelBStepExpectation`), Remark 2.1(1)–(4) specializations, isolated-clique invariance (`IsIsolatedCliques`) |
| `Papers/arxiv-2501.11077/StepRecursion.lean` | Deterministic one-step degree-count recursions (`k = 0` and `k ≥ 1`), isolated-vertex drift `ddDriftV`, first and second degree-moment step identities |
| `Papers/arxiv-2501.11077/StepSecondMoment.lean` | Deterministic one-step squared degree-count increment bounds in terms of empirical second degree moments |
| `Papers/arxiv-2501.11077/TrajectorySpace.lean` | Sample space `ddTrajSpace`, natural filtration `ddFiltration`, and one-step Markov transition kernels |
| `Papers/arxiv-2501.11077/ModelATrajectory.lean` | Model A graph process `modelAGraph`, degree counts `modelADegreeCount`, Ionescu-Tulcea measure `modelAMeasure`, conditional expectation bridges |
| `Papers/arxiv-2501.11077/ModelBTrajectory.lean` | Model B graph process `modelBGraph`, vertex count `modelBVertCount`, degree counts `modelBDegreeCount`, adapted/deterministic measures `modelBMeasure` and `modelBDetMeasure` |
| `Papers/arxiv-2501.11077/ModelBProperties.lean` | Proposition 4.1(2) stochastic recursions for Model B, Poisson-binomial law of `N_m - m₀`, Remark 2.1(4) trajectory invariance |
| `Papers/arxiv-2501.11077/ModelARecursion.lean` | Proposition 4.1(1) stochastic recursions, expected degree moments `ddExpectedMoment`, Proposition 4.2 squared increment bounds, one-step moment inequalities |
| `Papers/arxiv-2501.11077/Moments.lean` | Lemma 4.3 growth bounds for `ψ_1(m)` and `ψ_2(m)` across all `(κ, τ)` regimes and `O(m^{1 - δ})` isolated-vertex squared increment bounds |
| `Papers/arxiv-2501.11077/ModelAConcentration.lean` | Amended Theorem 3.1 + counterexample, Theorem 3.2 concentration + interior witness, Corollary 3.1 + repaired example + counterexamples, Theorem 3.4 (`p = 1`) |
| `Papers/arxiv-2501.11077/ModelAExtremal.lean` | Pure-deletion (`q = 0`) repaired limit + counterexample, `p = 1` boundary limit, Remark 3.3(3)–(4), Proposition 3.5 (`p = 0, q = 1`), Theorem 3.6 (`p = q = 1`) |
| `Papers/arxiv-2501.11077/ModelBAdapted.lean` | Proposition 3.7 state-dependent adapted regimes, supermartingale convergence, convergence in probability, zero-isolated invariance, nontrivial inhabitation |
| `Papers/arxiv-2501.11077/ModelB.lean` | Proposition 3.8 deterministic summable-perturbation regime, power-law examples, pure-deletion (`q_m = 0`) repaired limit + counterexample |

## Correspondence of Main Paper Results

- **Section 2 & Remark 2.1**: `modelAGraph`, `modelAMeasure`, `modelBGraph`, `modelBMeasure`,
  `hasLaw_modelBVertCount_sub`, `modelAStepExpectation_one_zero`, `modelAStepExpectation_one_one`,
  `modelAStepExpectation_percolation_rrt`, `modelBStepExpectation_zero_one`,
  `ae_isIsolatedCliques_modelBGraph_of_zero_one`.
- **Section 3, `q = q_m = 0` regime**: `ae_tendsto_modelADegreeCount_zero_div_of_q_eq_zero`,
  `not_ae_tendsto_modelADegreeCount_zero_div_zero_of_q_eq_zero`,
  `ae_tendsto_modelBDegreeCount_zero_div_of_q_eq_zero`,
  `not_ae_tendsto_modelBDegreeCount_zero_div_zero_of_q_eq_zero`.
- **Theorem 3.1**:
  `exists_integral_modelADegreeCount_zero_div_bounds_sharp`,
  `exists_integral_modelADegreeCount_zero_div_bounds`,
  `exists_integral_modelADegreeCount_zero_div_ddRho_bounds`,
  `not_exists_unedited_mean_lower_bound`.
- **Theorem 3.2 & Remark 3.3**:
  `exists_measureReal_modelADegreeCount_zero_div_in_ddRho_of_delta`,
  `exists_measureReal_modelADegreeCount_zero_div_in_ddRho`,
  `exists_ddTau_lt_one_and_not_two_mul_le`, `exists_two_mul_le_and_not_ddTau_lt_one`,
  `ae_tendsto_modelADegreeCount_zero_div_of_q_eq_one_r_eq_one`,
  `ae_tendsto_modelADegreeCount_bot_zero_div_of_zero_one_zero`,
  `ae_tendsto_modelADegreeCount_top_zero_div_of_zero_one_zero`.
- **Corollary 3.1**:
  `exists_measureReal_one_sub_le_modelADegreeCount_zero_div`,
  `exists_measureReal_modelADegreeCount_zero_div_lt_ddRho1`,
  `ddRho1_lt_one_and_ddTau_lt_one_of_one_third_lt_lt_two_thirds`,
  `not_ddRho1_lt_one_at_one_third`, `not_ddTau_zero_lt_one_of_two_thirds_le`.
- **Theorem 3.4**:
  `exists_measureReal_modelADegreeCount_zero_div_in_ddTheta_of_p_eq_one`,
  `ae_tendsto_modelADegreeCount_zero_div_of_p_eq_one`.
- **Proposition 3.5**:
  `exists_ae_tendsto_rpow_mul_modelADegreeCount_zero`,
  `exists_integral_modelADegreeCount_zero_le_of_half_le`,
  `tendstoInMeasure_modelADegreeCount_zero_div_of_zero_one`.
- **Theorem 3.6**:
  `ae_forall_tendsto_modelADegreeCount_div_ddLimitingDist`,
  `ae_tendsto_modelADegreeCount_div_ddLimitingDist`, `tsum_ddLimitingDist`,
  `ddLimitingDist_one_left`.
- **Proposition 3.7**:
  `two_thirds_le_ae_of_modelBAdaptedRegime1`, `one_half_le_ae_of_modelBAdaptedRegime2`,
  `supermartingale_modelBDegreeCount_zero`, `exists_ae_tendsto_modelBDegreeCount_zero`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_of_adaptedRegime`,
  `ae_modelBDegreeCount_zero_eq_zero_of_init_zero`.
- **Proposition 3.8**:
  `exists_integral_modelBDegreeCount_zero_le_of_summable`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_nat_of_summable`,
  `tendstoInMeasure_modelBDegreeCount_zero_div_vertCount_of_summable`,
  `exists_powerLaw_summable_modelB_first`, `exists_powerLaw_summable_modelB_second`.
- **Proposition 4.1**:
  `condExp_sub_modelADegreeCount_zero_eq`, `condExp_sub_modelADegreeCount_pos_eq`,
  `condExp_sub_modelBDegreeCount_zero_succ`, `condExp_sub_modelBDegreeCount_pos_succ`.
- **Proposition 4.2**:
  `condExp_sq_sub_modelADegreeCount_zero_le`, `condExp_sq_sub_modelADegreeCount_pos_le`,
  `integral_sq_sub_modelADegreeCount_zero_le`, `integral_sq_sub_modelADegreeCount_pos_le`.
- **Lemma 4.3 & Remark 4.4**:
  `ddExpectedMoment_one_le_of_ddKappa_neg`, `ddExpectedMoment_one_le_of_ddKappa_eq_zero`,
  `ddExpectedMoment_one_le_of_ddKappa_pos`,
  `ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_neg`,
  `ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_eq_zero`,
  `ddExpectedMoment_two_le_of_ddKappa_neg_of_ddTau_pos`,
  `ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_neg`,
  `ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_eq_zero`,
  `ddExpectedMoment_two_le_of_ddKappa_eq_zero_of_ddTau_pos`,
  `ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_nonpos`,
  `ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_ne`,
  `ddExpectedMoment_two_le_of_ddKappa_pos_of_ddTau_pos_eq`,
  `ddKappa_lt_two_sqrt_two_sub_two_of_ddTau_lt_one`, `ddKappa_lt_one_of_ddTau_lt_one`.
- **Lemma 5.1**:
  `weakBM_lower_bound`, `weakBM_upper_bound`, `weakBM_two_sided_bound`,
  `ae_eventually_gt_div_of_condExp_ge`.
