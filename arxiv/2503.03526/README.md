# A Novel First-order Method with Event-driven Objective Evaluations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Varner and Vivak Patel, *A Novel First-order Method with
Event-driven Objective Evaluations*, `arXiv:2503.03526v1` (submitted 2025-03-05).

## Formalization Notes

The notes below record two discrepancies identified in the compiled LaTeX source of Christian Varner
and Vivak Patel, *A Novel First-order Method with Event-driven Objective Evaluations*,
`arXiv:2503.03526v1` (submitted 2025-03-05), together with their Lean 4 counterexamples and
amended statements in `Papers/arxiv_2503_03526/AntiConvergence.lean`.

### 1. State Dimension of the Barzilai–Borwein Update in Example 3

- **Source location**: `sections/counter.tex`, lines
  95–102 (Section 3.1, Example 3, referencing Equation `(eq-deterministic-offo-method)` at lines
  40–42 and Condition 1 / `condition-output-same` at lines 108–122 in `arXiv:2503.03526v1`).
- **Note**: Example 3 writes the long-step Barzilai–Borwein update as a one-step map with a
  single scalar state $\mu \in \mathbb{R}$ ($m = 1$) and $\psi = \theta$:
  $$\mathcal{A}^{\mathrm{BB}}_{\mathrm{OFFO}}(k, \theta, \theta, \mu, \dot F(\theta))
    = \left(\theta - \mu \dot F(\theta),\, \theta - \mu \dot F(\theta),\,
      \frac{\lVert \mu \dot F(\theta) \rVert_2^2}
           {-\mu \dot F(\theta)^\intercal
             \left(\dot F(\theta - \mu \dot F(\theta)) - \dot F(\theta)\right)}\right).$$
  Because the step-size numerator/denominator evaluates $\dot F$ at the lookahead point
  $\theta - \mu \dot F(\theta)$ in addition to $\psi = \theta$, this single-scalar display depends
  on values of $\dot F$ outside $\psi$ and therefore does not satisfy Condition 1
  (`condition-output-same`: agreement of the update whenever $H_1(\psi) = H_2(\psi)$).
- **Lean counterexample**:
  `Papers.arxiv_2503_03526.not_satisfiesFunctionalOutputSame_bbLiteralFunctional`
  (`Papers/arxiv_2503_03526/AntiConvergence.lean`) defines the literal display operator
  `bbLiteralFunctional` and evaluates it on two smooth, lower-bounded, strictly convex quadratics
  $F_1(x) = -x + x^2 / 4$ and $F_2(x) = -x + x^2 / 8$ satisfying Assumptions 1 and 2
  (`IsLowerBounded` and `IsLocallyLipSmooth`). At $\theta = \psi = 0$ and $\mu_0 = 1$,
  $\dot F_1(0) = \dot F_2(0) = -1$, whereas `bbLiteralFunctional` produces distinct positive
  Barzilai–Borwein step sizes $2$ and $4$.
- **Formalized statement**: `Papers.arxiv_2503_03526.barzilaiBorweinOracle`
  (`Papers/arxiv_2503_03526/AntiConvergence.lean`) augments the state vector to
  $\mu = (\alpha_k, \theta_{k-1}, d_{k-1}) \in \mathbb{R}^3$ ($m = 3$) so each step queries
  $\dot F$ only at the current iterate $\psi_k = \theta_k$ and computes the two-point secant step
  size from the buffered pair $(\theta_{k-1}, d_{k-1})$. The theorems
  `satisfiesOutputSame_barzilaiBorweinOracle`,
  `oracleFunSeq_barzilaiBorweinOracle_succ_step`, and
  `satisfiesIterateDiverging_barzilaiBorweinOracle` establish Condition 1, agreement with the
  two-point Barzilai–Borwein recursion, and Condition 2 with $\theta_k = \alpha_0 k$ for
  $d'_k = -(1/2)^k$.

### 2. Node-Slope Assignment Outside the Ancillary Stream in Proposition 1

- **Source location**: `sections/counter.tex`, lines 307,
  336–341, and 362–363 (Section 3.3, Proposition 1 / `prop-catastrophic-divergence` in
  `arXiv:2503.03526v1`).
- **Note**: The conclusion of Proposition 1 writes
  $\liminf_k \lvert d_k \rvert \leq \liminf \lvert \dot F(\theta_k) \rvert$, where $\{d_k\}$ is not
  quantified in the statement of Proposition 1 and two sequences appear in the proof: the open-loop
  derivative sequence $\{d'_k\}$ from Condition 2 (`condition-iterate-diverging`, lines 310–316)
  and the merged-node slope sequence $\{d_j\}$ defined in lines 336–341 by $d_j = -d'_\ell$ when
  $\phi_j = \psi_\ell$ and $d_j = 1$ when $\phi_j \notin \{\psi_\ell : \ell \in \mathbb{N}\}$.
  When $\{d_k\}$ in line 307 refers to the open-loop sequence $\{d'_k\}$ (matching the notation of
  Table 1), setting $d_j = 1$ at nodes $\phi_j \notin \{\psi_\ell\}$ does not ensure
  $\liminf_k \lvert d'_k \rvert \leq \liminf_k \lvert \dot F(\theta_k) \rvert$ when the iterate
  sequence $\{\theta_k\}$ is disjoint from $\{\psi_\ell\}$ and $\liminf_k \lvert d'_k \rvert > 1$.
- **Lean counterexample**:
  `Papers.arxiv_2503_03526.unit_fill_liminf_lt_dPrime_counterexample`
  (`Papers/arxiv_2503_03526/AntiConvergence.lean`) exhibits `shiftOracle : FirstOrderOracle 1`
  satisfying Condition 1 and Condition 2 from $(\theta_0, \psi_0, \mu_0) = (0, 1/2, 0)$ with
  $d'_k = 2$, generating disjoint strictly increasing unbounded sequences $\theta_k = k$ and
  $\psi_k = k + 1/2$. For the objective `FUnit` constructed via Lemma 2 with the unit-fill slopes
  `unitSlopes`, `FUnit` satisfies Assumptions 1 and 2 (`IsLowerBounded FUnit (-1/8)` and
  `IsLocallyLipSmooth FUnit`) and reproduces the trajectory in closed loop, but every node
  $\theta_k$ lies outside $\{\psi_\ell\}$, giving $\lvert \dot F_{\mathrm{unit}}(\theta_k) \rvert = 1$
  for all $k$ and hence
  $\liminf_{k \to \infty} \lvert \dot F_{\mathrm{unit}}(\theta_k) \rvert = 1 < 2
    = \liminf_{k \to \infty} \lvert d'_k \rvert$.
- **Amended formulations**: Both statements are proved in
  `Papers/arxiv_2503_03526/AntiConvergence.lean`:
  1. `prop_catastrophic_divergence_unit_fill` proves that the verbatim unit-fill assignment
     `unitSlopes` satisfies $\liminf_{j \to \infty} \lvert d_j \rvert \leq
     \liminf_{k \to \infty} \lvert \dot F(\theta_k) \rvert$ along the merged node sequence.
  2. `prop_catastrophic_divergence`, `prop_catastrophic_divergence_firstOrder`, and
     `prop_catastrophic_divergence_of_orbit` define `sharpSlopes` by assigning $-d'_\ell$ when
     $\phi_j = \psi_\ell$ and $-d'_r$ at remaining nodes $\phi_j = \theta_r \notin \{\psi_\ell\}$,
     preserving $\dot F(\psi_\ell) = d'_\ell$ for the closed-loop trajectory while proving
     $\liminf_{k \to \infty} \lvert d'_k \rvert \leq
     \liminf_{k \to \infty} \lvert \dot F(\theta_k) \rvert$ unconditionally.

## Source & Attribution

- **Title**: *A Novel First-order Method with Event-driven Objective Evaluations*
- **Author(s)**: Christian Varner, Vivak Patel
- **Copyright**: Copyright © 2025 Christian Varner, Vivak Patel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03526 (`arXiv:2503.03526v1`, submitted 2025-03-05); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 2–6 of `arXiv:2503.03526v1`, covering every mathematical
  assumption, definition, example, condition, algorithm, lemma, proposition, theorem, and
  corollary in the paper. Section 1 (*Introduction*) and Section 8 (*Conclusion*) are narrative
  overview prose, and Section 7 (*Numerical Experiments*) reports empirical Julia benchmark runs
  on simulated quasi-likelihood estimation problems.
- **Ambient carriers**: Multivariate algorithms and convergence results (Sections 2, 4, 5, 6) are
  formulated on finite-dimensional real inner product spaces
  `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`
  (instantiating directly to `EuclideanSpace ℝ (Fin n)` with canonical Fréchet gradient `∇`), and
  one-dimensional anti-convergence constructions (Section 3) are formulated on `ℝ` with state
  vectors in `EuclideanSpace ℝ (Fin m)`.

## Section-to-Module Mapping

| Paper Section & Result (`arXiv:2503.03526v1`) | Lean Module | Primary Declarations (`Papers.arxiv_2503_03526`) |
|:--- |:--- |:--- |
| §2 Assumption 1 (`as:lower-bounded`), Assumption 2 (`as:locally-lipschitz-cont`), Definition 1 (`def-locally-lip`) | `Formulation.lean` | `IsLowerBounded`, `HasLowerBound`, `IsLocallyLipBall`, `IsLocallyLipSmooth`, `isLocallyLipBall_iff_locallyLipschitz`, `exists_pos_lipschitzOnWith_of_isCompact`, `sub_le_inner_add_half_mul_norm_sq_of_locallyLipSmooth` |
| §3.1 OFFO model (`eq-deterministic-offo-method`), Examples 1–3, Conditions 1–2 (`condition-output-same`, `condition-iterate-diverging`), motivating objective (`eq-function-for-cond2`) | `AntiConvergence.lean` | `FirstOrderOracle`, `FunctionalOracle`, `oracleSeq`, `oracleFunSeq`, `diminishingGDOracle`, `wngradOracle`, `bbLiteralFunctional`, `barzilaiBorweinOracle`, `SatisfiesOutputSame`, `SatisfiesFunctionalOutputSame`, `SatisfiesIterateDiverging`, `SatisfiesFunctionalIterateDiverging`, `expQuadObjective` |
| §3.2 Frankenstein component (`eq:component-functions`), Lemma 1 (`lemma-component-function-properties`), Lemma 2 (`lemma-existence-of-objective`) | `Frankenstein.lean` | `frankenstein`, `frankensteinPiecewise`, `lemma_component_function_properties`, `concatObjective`, `lemma_existence_of_objective` |
| §3.3 Proposition 1 (`prop-catastrophic-divergence`) | `AntiConvergence.lean` | `mergedNodes`, `sharpSlopes`, `unitSlopes`, `prop_catastrophic_divergence`, `prop_catastrophic_divergence_firstOrder`, `prop_catastrophic_divergence_of_orbit`, `prop_catastrophic_divergence_unit_fill` |
| §4 Algorithms 1–3 (`alg:novel-step-size`, `alg:triggering-event-logic`, `alg:update`), Lemma 3 (`result-bounded-step-size`), accepted subsequence (`eqn-iterate-subsequence`) | `Algorithm.lean` | `alphaLower`, `alphaUpper`, `updateLipEst`, `innerStepSize`, `result_bounded_step_size`, `innerLoop`, `exitIndex`, `outerStep`, `outerSeq`, `thetaSeq`, `deltaSeq`, `acceptedSubseq`, `concreteQuadraticRun_witness` |
| §5.1 Compact balls (`eqn-compactset-outerloop`), Lemma 4 (`result-compact-sets`), Lemma 5 (`result-sufficient-scaling`), Theorem 1 (`result-accept-new-iterates`), Corollary 1 (`coro-decrease-objective`) | `GlobalConvergence.lean` | `triggerBall`, `gradSupOnBall`, `outerCompactRadius`, `outerCompactSet`, `result_compact_sets`, `result_sufficient_scaling`, `result_accept_new_iterates`, `coro_decrease_objective` |
| §5.2 Theorem 2 (`result-zoutendjik`), Corollary 2 (`result-adjustment-parameter-lower-bound`) | `GlobalConvergence.lean` | `result_zoutendjik`, `result_zoutendjik_of_hasLowerBound`, `result_adjustment_parameter_lower_bound`, `sum_norm_grad_sq_le_of_delta_lower` |
| §6 Theorem 3 (`thm-rate-on-gradient`), Definition 2 (`def-isolated-pl-region`), Theorem 4 (`thm-locally-pl-convergence-rate`) & 2D non-vacuity witnesses | `ConvergenceRates.lean` | `thm_rate_on_gradient`, `IsIsolatedPLRegionWith`, `IsIsolatedPLRegion`, `plNeighborhoodGradSup`, `thm_locally_pl_convergence_rate`, `quadObjective2D_global_rate_witness`, `quadObjective2D_local_pl_rate_witness` |
