# Probabilistic Safety under Arbitrary Disturbance Distributions using Piecewise-Affine Control Barrier Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Teuwen, Schuurmans, and Patrinos (*Probabilistic Safety under Arbitrary Disturbance Distributions using Piecewise-Affine Control Barrier Functions*, `arXiv:2512.04194v1`).

## Formalization Notes

The notes below record three statement discrepancies identified during formalization of Teuwen, Schuurmans, and Patrinos (*Probabilistic Safety under Arbitrary Disturbance Distributions using Piecewise-Affine Control Barrier Functions*, `arXiv:2512.04194v1`, submitted 2025-12-03, revised 2025-12-05), together with compiling counterexamples and amended Lean statements under standard Lean axioms.

### 1. Sign of the Shifted Offset `\tilde{b}_{ij}(x)` in Equation (6c)

- **Source location**: Equation (6c) (`eq:d-b`, `sections/pw-linear-cbfs.tex:35`).
- **Note**: Equation (6c) defines
  $$\tilde{b}_{ij}(x) := b_{ij} - \alpha h(x),$$
  and immediately concludes that $h_i(F(x, u, \xi)) \ge \alpha h(x)$ if and only if $\tilde{h}_i(x, u, \xi) := h_i(F(x, u, \xi)) - \alpha h(x) \ge 0$, which Lemma 3.1 (`lem:bound-single`) and Proposition 3.1 (`prop:combined-bound`) rewrite using $c_{ij}^\top F(x, u, \xi) < \tilde{b}_{ij}(x)$. Because
  $$h_i(y) - \alpha h(x) = \max_{j \in [p_i]}\bigl(c_{ij}^\top y - b_{ij}\bigr) - \alpha h(x) = \max_{j \in [p_i]}\bigl(c_{ij}^\top y - (b_{ij} + \alpha h(x))\bigr),$$
  the minus sign in $b_{ij} - \alpha h(x)$ relaxes rather than tightens the threshold whenever $\alpha h(x) > 0$, so Lemma 3.1 and Proposition 3.1 do not hold under that sign.
- **Counterexample**: `Papers.arxiv_2512_04194.erratum_bTilde_sign_counterexample` (`Papers/arxiv_2512_04194/ExitProbability.lean`) constructs a 1D half-line barrier $h(x) = x_0$ with deterministic dynamics $F(x, u, \xi) = 0$, $\alpha = 1$, and $x = 1 \in S$ ($h(x) = 1$), where $c_{00}^\top f(x, u) - (b_{00} - \alpha h(x)) = 1 \ge -\operatorname{q}_{1/2}(0) = 0$, yet $h(F(x, u, \xi)) = 0 < 1 = \alpha h(x)$ with probability $1 > 1/2$.
- **Formalization**: `PiecewiseAffineBarrier.bTilde` (`Papers/arxiv_2512_04194/Defs.lean`) defines `B.bTilde α i j x := B.b i j + α * B.barrier x`, under which Lemma 3.1 (`lem:bound-single`), Proposition 3.1 (`prop:combined-bound`), and the safety filter formulations in Section 3.2 hold unconditionally.

### 2. Equality Condition in Lemma 3.2 (`lem:union-bound`)

- **Source location**: Lemma 3.2 (`lem:union-bound`, `results/union-bound-polys.tex:8-9`, proof in `results/proofs/proof-union-bound-polys.tex:12-16`).
- **Note**: Lemma 3.2 states that if the $0$-sublevel open polyhedra $P_i = \{y \in \mathbb{R}^n \mid h_i(y) < 0\}$ are pairwise disjoint, then
  $$\mathbb{P}_\xi\{\tilde{h}(x, u, \xi) < 0\} = \sum_{i \in [d]} \mathbb{P}_\xi\{\tilde{h}_i(x, u, \xi) < 0\}.$$
  However, the event $\{\tilde{h}_i(x, u, \xi) < 0\} = \{h_i(F(x, u, \xi)) < \alpha h(x)\}$ tests membership in the $(\alpha h(x))$-sublevel polyhedron $P_i^{(\alpha h(x))} := \{y \in \mathbb{R}^n \mid h_i(y) < \alpha h(x)\}$ rather than $P_i = P_i^{(0)}$. When $\alpha h(x) > 0$, pairwise disjoint open polyhedra $P_i$ can still have overlapping $(\alpha h(x))$-sublevel sets.
- **Counterexample**: `Papers.arxiv_2512_04194.erratum_union_bound_disjoint_open_counterexample` (`Papers/arxiv_2512_04194/ExitProbability.lean`) exhibits two disjoint open quadrants $P_0 = \{y \in \mathbb{R}^2 \mid y_0 < 0 \land y_1 < 0\}$ and $P_1 = \{y \in \mathbb{R}^2 \mid y_0 > 0 \land y_1 > 0\}$ ($P_0 \cap P_1 = \emptyset$), safe state $x = (1, -1)$ with $h(x) = 1$, $\alpha = 1$, and deterministic $F(x, u, \xi) = (0, 0)$, giving $\mathbb{P}_\xi\{\tilde{h} < 0\} = 1 \ne 2 = \sum_{i=0}^1 \mathbb{P}_\xi\{\tilde{h}_i < 0\}$.
- **Formalization**: `prob_deltaH_lt_eq_sum_of_disjoint_sublevel` (`Papers/arxiv_2512_04194/ExitProbability.lean`) establishes exact equality under pairwise disjointness of `B.sublevelPolyhedron (α * B.barrier x)`, and `prob_deltaH_lt_eq_sum_of_disjoint_zero` recovers the `B.openPolyhedron` equality criterion when $\alpha h(x) = 0$.

### 3. Single-Dataset Multi-Step Reuse in Proposition 4.2 (`prop:dd-guarantee-general`)

- **Source location**: Proposition 4.2 (`prop:dd-guarantee-general`, `sections/data-driven.tex:88-99`).
- **Note**: Proposition 4.2 states that for a state-dependent disturbance $g(x, \xi)$, if $h$ is a $(\delta, \gamma)$-pCBF with $\delta \le 1 - (1 - \epsilon)^{1/N}$ and $\gamma \le \tilde{\gamma}/N$, then any data-dependent controller $\kappa_{\mathcal{D}} : \mathbb{R}^n \to U$ satisfying Lemma 4.2 (`cor:conditions-dd`) satisfies
  $$\mathbb{P}_\xi^D \{ P_N(x; \kappa_{\mathcal{D}}) \le \epsilon \} \ge 1 - \tilde{\gamma}, \qquad \forall x \in S.$$
  When the same dataset $\mathcal{D}$ is reused across multiple time steps on an infinite state space $S$ and $g(x, \xi)$ varies with $x$, Lemma 4.2 only guarantees a $(\delta, \gamma)$-pCBF bound at each *fixed* $x \in S$. Along the closed-loop trajectory, $\kappa_{\mathcal{D}}(x_0)$ makes the visited state $x_1$ depend on $\mathcal{D}$, allowing $x_1$ to correlate adversarially with $\mathcal{D}$ so that the empirical quantile estimate fails at $x_1$ for almost every $\mathcal{D}$.
- **Counterexample**: `Papers.arxiv_2512_04194.erratum_dd_guarantee_general_counterexample` (`Papers/arxiv_2512_04194/DataDrivenCounterexample.lean`) constructs a 1D system ($n = m = n_\xi = 1$, $h(x) = x_0$, $U = \mathbb{R}$, $\alpha = 0$, $N = 2$, $\epsilon = 1/2$, $\tilde{\gamma} = 1/2$, $\delta = 1/4$, $\gamma = 1/4$, $D = 5 > D_{\min}(1/4, 1/4)$, and a 16-point uniform disturbance law $\mathbb{P}_\xi$) where $\kappa_{\mathcal{D}}$ satisfies Lemma 4.2 everywhere on $\operatorname{supp}(\mathbb{P}_\xi^5) \times S$ and $h$ is a $(1/4, 1/4)$-pCBF, yet $P_2(0; \kappa_{\mathcal{D}}) \ge 11/16 > 1/2 = \epsilon$ with $\mathbb{P}_\xi^5$-probability $1$.
- **Repairs**: `Papers/arxiv_2512_04194/DataDriven.lean` formalizes three sharp corrected versions:
  1. `exitProb_le_of_dataDriven_uniform`: assuming a single uniform-in-$x$ empirical quantile event $E \subseteq \operatorname{supp}(\mathbb{P}_\xi^D)$ of probability at least $1 - \tilde{\gamma}$ across all $x \in S$;
  2. `exitProb_le_of_dataDriven_finite_safeSet`: assuming $S$ is contained in a finite set $S_{\mathrm{fin}}$ with $|S_{\mathrm{fin}}|\gamma \le \tilde{\gamma}$ (via union bound over $S_{\mathrm{fin}}$);
  3. `annealed_exitProb_le_of_indep_datasets`: drawing fresh independent per-step datasets $\mathcal{D}_0, \dots, \mathcal{D}_{N-1} \sim \mathbb{P}_\xi^D$ at each time step, yielding the annealed bound $1 - ((1 - \delta)(1 - \gamma))^N \le \epsilon + \tilde{\gamma}$.

## Source & Attribution

- **Title**: *Probabilistic Safety under Arbitrary Disturbance Distributions using Piecewise-Affine Control Barrier Functions*
- **Author(s)**: Matisse Teuwen, Mathijs Schuurmans, Panagiotis Patrinos
- **Copyright**: Copyright © 2025 Matisse Teuwen, Mathijs Schuurmans, Panagiotis Patrinos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04194 (`arXiv:2512.04194v1`, submitted 2025-12-03, revised 2025-12-05); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All formalizable definitions, lemmas, propositions, corollaries, algorithmic constructions, and deferred appendix proofs in Sections 2–4 and the piecewise-affine corridor barrier geometry in Section 5.1 (`corridorBarrier`) are formalized. Three discrepancies identified in the source text are documented, disproved by explicit Lean counterexamples, and repaired in `## Formalization Notes`.
- **Excluded empirical sections**: Numerical solver timings, empirical Monte Carlo simulation plots, and solver comparison tables in Sections 5.1–5.2 (`Clarabel`, `Gurobi`, `QPALM`, `CVXPY`) are not formalized.

## Module Overview & Source Correspondence

| Source section / label | Description | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2 (`eq:dynamics`, `def:prob-cbf`) | Piecewise-affine barriers, dynamics, $N$-step exit probability, $\delta$-pCBF, $(\delta,\gamma)$-pCBF | `Papers/arxiv_2512_04194/Defs.lean` | `PiecewiseAffineBarrier`, `trajectory`, `exitProb`, `exitProbConst`, `IsProbCBF`, `IsHighConfProbCBF` |
| Sec. 2 (`prop:relation-delta-epsilon`) | Finite-horizon exit probability bound from $\delta$-pCBF condition (Proposition 2.1) | `Papers/arxiv_2512_04194/ExitProbability.lean` | `exitProb_stepTrajectory_le`, `exitProb_le_of_step_prob`, `exitProb_le_of_isProbCBF` |
| Sec. 3.1 (`eq:pw-lin-barrier`, `eq:shorthands`, `lem:bound-single`, `lem:union-bound`, `prop:combined-bound`, `cor:specs`) | Open polyhedron complement identity, single-polyhedron bound (Lemma 3.1), union bound & disjoint equality (Lemma 3.2), quantile-tightened pCBF verification (Proposition 3.1, Corollary 3.1), and 2D witness | `Papers/arxiv_2512_04194/ExitProbability.lean` | `safeSet_eq_compl_iUnion`, `prob_deltaHi_lt_le_inf'`, `prob_deltaH_lt_le_sum`, `prob_deltaH_lt_eq_sum_of_disjoint_sublevel`, `prob_barrier_lt_le_of_quantile`, `isProbCBF_and_exitProb_le`, `nonvacuity_twoPolyhedron_2D`, `erratum_bTilde_sign_counterexample`, `erratum_union_bound_disjoint_open_counterexample` |
| Sec. 3.2 & 5.1 (`eq:safety-filter-general`, `eq:mip`, `eq:safety-filter-approx`, `alg:main-method`, `sec:risk`, `sec:index-search`, `sec:corridor`) | Exact safety filter, MIP and big-M reformulations, assignment decomposition, uniform risk allocation, lexicographic index search, Algorithm 1 safety bounds, corridor barrier geometry and 3D witness | `Papers/arxiv_2512_04194/SafetyFilter.lean` | `PiecewiseAffineBarrier.quantileShift`, `exactFilterSet`, `exists_mipFeasible_iff_mem_exactFilterSet`, `isBigMMipFeasible_iff_isMipFeasible_of_bigM`, `exactFilterSet_eq_iUnion_assignFilterSet`, `lexicographicCandidateList`, `PiecewiseAffineBarrier.firstFeasibleArgminAssign`, `algorithm1_exitProb_le`, `algorithm1_set_exitProb_le`, `corridorBarrier`, `corridorBarrier_barrier_eq`, `corridorBarrier_safeSet_eq`, `nonvacuity_algorithm1_corridor_3D` |
| Sec. 4 (`lem:quantile-bound`, `eq:dmin`) | Nonparametric order-statistic quantile confidence bounds and sample size threshold (Lemma 4.1) | `PaperLib/Statistics/Nonparametric/QuantileConfidence.lean` | `Statistics.minSampleCount`, `Statistics.binomialQuantileNat`, `Statistics.orderStatistic_quantile_confidence`, `Statistics.min_orderStatistic_quantile_confidence` |
| Sec. 4 (`eq:def-Zij`, `prop:data-driven-ij`, `cor:conditions-dd`, `prop:dd-guarantee-general`, `prop:data-driven-ij-indep`) | Joint facet quantile confidence (Proposition 4.1), data-driven pCBF condition (Lemma 4.2), three repaired finite-horizon bounds (Proposition 4.2), state-independent bound (Proposition 4.3), 1D stochastic witness | `Papers/arxiv_2512_04194/DataDriven.lean` | `PiecewiseAffineBarrier.empSample`, `PiecewiseAffineBarrier.empQuantile`, `dataDriven_quantile_confidence`, `isHighConfProbCBF_of_dataDriven`, `exitProb_le_of_dataDriven_uniform`, `exitProb_le_of_dataDriven_finite_safeSet`, `annealed_exitProb_le_of_indep_datasets`, `exitProb_le_of_dataDriven_indep`, `nonvacuity_dataDriven_1D` |
| Sec. 4.1 (`prop:dd-guarantee-general`) | Counterexample to single-dataset horizon reuse with state-dependent disturbances (Proposition 4.2) | `Papers/arxiv_2512_04194/DataDrivenCounterexample.lean` | `erratum_dd_guarantee_general_counterexample` |
