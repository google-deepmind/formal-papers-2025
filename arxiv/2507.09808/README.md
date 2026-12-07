# Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Di Yu, Shane G. Henderson, and Raghu Pasupathy**, *"Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"* (`arXiv:2507.09808v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Di Yu, Shane G. Henderson, and Raghu Pasupathy, *"Frank-Wolfe Recursions for the Emergency
Response Problem on Measure Spaces"* (`arXiv:2507.09808v1`, `main.tex`), together with the
corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2507_09808`.

---

### 1. Mass-Scaling Factor `1 / b` in the dFW Complexity Bound

- **Source location**: Section 3.2, Theorem 3.1 (`main.tex` lines 312–314),
  adapted from Yu et al. (2024) (which worked over probability measures, $b = 1$).
- **Note**: Over $\mathcal{M}^+(\mathcal{X}, b)$, Theorem 3.1 writes
  $$J(\mu_k) - J^* \le \frac{2 L R^2}{k + 2}, \quad k \ge 1,$$
  where $R = \sup\{\|\mu_1 - \mu_2\| : \mu_1, \mu_2 \in \mathcal{M}^+(\mathcal{X}, b)\} = b$ on
  any nontrivial domain $\mathcal{X}$. Because the quadratic smoothness bound in Appendix B
  (Lemma 10.2, `main.tex` line 1235) and Lemma 3.1 (`main.tex` line 349) carry the $1 / b$ scaling
  $\frac{L}{2b}\|\mu - \tilde{\mu}\|^2$, rescaling from $b = 1$ to general total mass $b > 0$
  introduces a factor of $1 / b$: while $R^2$ scales quadratically in $b$, a quadratic functional
  $J(\mu) = (\mu(A) - c)^2$ has $L = O(b)$ and $J(\mu_1) - J^* = \Theta(b^2)$, whereas
  $2 L R^2 / (k + 2) = O(b^3)$ becomes strictly smaller than $J(\mu_1) - J^*$ for small $b > 0$.
- **Lean counterexample**: `Papers.arxiv_2507_09808.not_dFW_bound_unscaled`
  (`Papers/arxiv_2507_09808/ErrataCounterexamples.lean`) constructs a convex, $L$-smooth functional
  satisfying `IsSmoothFunctional` on the closed unit disk $\mathcal{X} \subset \mathbb{R}^2$ with
  $b = 1/16$ where $J(\mu_1) - J^* = 1/1024 > 1/2048 = 2 L R^2 / (1 + 2)$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2507_09808.dFW_suboptimality_le_of_isSmoothFunctional`
    (`Papers/arxiv_2507_09808/FrankWolfe.lean`): proves
    $J(\mu_k) - J(\mu_{\mathrm{opt}}) \le \frac{2 L R^2}{b(k + 2)}$ under `IsSmoothFunctional`.
  - `Papers.arxiv_2507_09808.ohcaObjective_dFW_suboptimality_le` and
    `Papers.arxiv_2507_09808.ohcaObjective_dFW_suboptimality_le_univ`
    (`Papers/arxiv_2507_09808/Convergence.lean`): instantiate this bound directly on the
    OHCA objective $J$ with $L = 2b + 1$ over both `(P)` and `(P₀)`.

---

### 2. General `L`-Smoothness under `sup_A` Total Variation vs. the OHCA Smooth Functional Inequality

- **Source location**: Section 3.1, Definition 3.4 (equations (7)–(8), `main.tex` lines 269–275),
  Section 3.2, Theorem 3.1 (`main.tex` lines 312–314), and Appendix B, Lemma 10.2
  (`main.tex` lines 1235–1237).
- **Note**: Notice first that in Appendix B (Lemma 10.2), the Smooth Functional Inequality
  $$0 \le J(\tilde{\mu}) - \bigl(J(\mu) + J'_\mu(\tilde{\mu} - \mu)\bigr) \le \frac{L}{2b}\|\mu - \tilde{\mu}\|^2 \quad (L = 2b + 1)$$
  is stated **specifically for the OHCA objective $J$**, for which it holds **unconditionally**
  (`ohcaObjective_smoothFunctional_ineq` in `Papers/arxiv_2507_09808/Differentiability.lean`, since
  pointwise $0 \le e^{-v} - e^{-u} + e^{-u}(v - u) \le \frac{1}{2}(v - u)^2$ for all $u, v \ge 0$).
  However, for an *arbitrary* $L$-smooth functional $J$ under Definition 3.4's single-set supremum
  distance $\|\mu_1 - \mu_2\| := \sup_{A \in \mathcal{B}(\mathcal{X})} |\mu_1(A) - \mu_2(A)|$
  (which equals $\frac{1}{2}\|\mu_1 - \mu_2\|_{\mathrm{TV}}$ in signed-measure total variation),
  integrating a bounded zero-mean function against $\nu - \mu$ incurs a factor of $2$, so general
  $L$-smoothness yields the upper bound $\frac{L}{b}\|\mu - \tilde{\mu}\|^2$ rather than
  $\frac{L}{2b}\|\mu - \tilde{\mu}\|^2$. Notably, Lemma 3.1 still holds with the exact
  $\frac{1}{2}$ factor for *every* $L$-smooth functional because along a point-mass perturbation
  $b\delta_x - \mu$, $J'_\mu(b\delta_x - \mu) = h_\mu(x)$ directly without a factor of $2$.
- **Lean counterexample**: `Papers.arxiv_2507_09808.not_smoothFunctional_half_of_isLSmooth`
  (`Papers/arxiv_2507_09808/ErrataCounterexamples.lean`) exhibits a $(7/10)$-smooth functional on
  the closed unit disk with $b = 1$ for which
  $J(\nu) - J(\mu) - J'_\mu(\nu - \mu) > \frac{L}{2b}\|\mu - \nu\|^2$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2507_09808.smoothFunctional_le_of_isLSmooth` (`Papers/arxiv_2507_09808/Preliminaries.lean`)
    and `Papers.arxiv_2507_09808.dFW_suboptimality_le` (`Papers/arxiv_2507_09808/FrankWolfe.lean`):
    prove the sharp general bounds $\frac{L}{b}\|\mu - \nu\|^2$ and $\frac{4 L R^2}{b(k + 2)}$ for
    arbitrary $L$-smooth functionals.
  - `Papers.arxiv_2507_09808.ohcaObjective_smoothFunctional_ineq`
    (`Papers/arxiv_2507_09808/Differentiability.lean`): proves Lemma 10.2's exact
    $\frac{2b + 1}{2b}\|\mu - \tilde{\mu}\|^2$ inequality unconditionally for the OHCA objective $J$.

---

### 3. Initial Active Set `A₀ = ∅` at Iteration `k = 0` in Lemma 3.1 (Sufficient Decrease)

- **Source location**: Section 3.2, Algorithm 1 (`main.tex` line 322) and
  Lemma 3.1 (`main.tex` lines 346–365).
- **Note**: Line 1 of Algorithm 1 permits either $A_0 \leftarrow \emptyset$ or
  $A_0 \leftarrow \{\mu_0\}$ (and `main.tex` line 332 highlights $A_0 = \emptyset$), while Lemma 3.1
  states the sufficient decrease inequality for all $k \ge 0$ by asserting in `main.tex` line 363
  that $\mu_{k+0.5} := (1 - t_k)\mu_k + t_k b \delta_{x^*(\mu_k)} \in \mathrm{conv}(A_{k+1})$.
  When $A_0 = \emptyset$, $A_1 = \{b\delta_{x^*(\mu_0)}\}$ is a singleton, so whenever $\mu_0$ is
  not a point mass and $t_0 < 1$, $\mu_{0.5} \notin \mathrm{conv}(A_1)$ and $J(\mu_1)$ can strictly
  exceed $J(\mu_0)$. For every $k \ge 1$ (and at $k = 0$ when $\mu_0 \in \mathrm{conv}(A_0)$, e.g.
  $A_0 = \{\mu_0\}$), $\mu_k \in \mathrm{conv}(A_k)$ holds automatically; in particular, Theorem 3.2
  (stated for $k \ge 1$) is unaffected by the choice of $A_0$.
- **Lean counterexample**: `Papers.arxiv_2507_09808.not_fcFW_decrease_of_empty_init`
  (`Papers/arxiv_2507_09808/ErrataCounterexamples.lean`) constructs a convex, $L$-smooth trajectory
  with $A_0 = \emptyset$ and $h_{\mu_0}(x^*(\mu_0)) = 0 \le 0$ for which
  $J(\mu_1) - J(\mu_0) = 1/4 > 0$.
- **Amended Lean theorem**: `Papers.arxiv_2507_09808.fcFW_sufficient_decrease`
  (`Papers/arxiv_2507_09808/FrankWolfe.lean`) proves the exact sufficient decrease bound whenever
  `μ k ∈ measureConvexHull (A k)` (which holds unconditionally for all $k \ge 1$ and for $k = 0$
  when `μ 0 ∈ measureConvexHull (A 0)`).

---

### 4. Absolute Summability vs. Square-Summability of Influence Values in Theorem 3.2

- **Source location**: Section 3.2, Theorem 3.2 (`main.tex` lines 371 and 382–393).
- **Note**: Line 371 asserts both $\lim_{k \to \infty} h_{\mu_k}(x^*(\mu_k)) = 0$
  and $\sum_k |h_{\mu_k}(x^*(\mu_k))| < \infty$. The proof (equation (15), lines 384–387)
  establishes summability of the truncated *squares*
  $$\sum_{k=1}^n \min\left\{h_{\mu_k}(x^*(\mu_k))^2, \left(\frac{LR^2}{b}\right)^2\right\} \le \frac{2 L R^2}{b}(J(\mu_1) - J^*),$$
  which implies $\sum_{k=1}^\infty h_{\mu_k}(x^*(\mu_k))^2 < \infty$,
  $\lim_{k \to \infty} h_{\mu_k}(x^*(\mu_k)) = 0$, and the $O(1/\sqrt{n})$ minimum-influence rate,
  but does not imply $\ell^1$ summability $\sum_k |h_{\mu_k}(x^*(\mu_k))| < \infty$.
- **Lean counterexamples**: `Papers.arxiv_2507_09808.not_summable_abs_influence_fcFW` (with
  $A_0 = \emptyset$) and `Papers.arxiv_2507_09808.not_summable_abs_influence_fcFW_singleton_init`
  (with $\mu_0 \in \mathrm{conv}(A_0)$) in `Papers/arxiv_2507_09808/ErrataHarmonic.lean` construct
  a convex, $L$-smooth functional on the compact segment $[0, 1] \times \{0\} \subset \mathbb{R}^2$
  for which fc-FW with exact global subproblem minimizers satisfies
  $|h_{\mu_{k+1}}(x^*(\mu_{k+1}))| = \frac{1}{k+1}$, whose series diverges harmonically.
- **Verified Lean theorems**: All remaining assertions of Theorem 3.2 hold and are proved in
  `fcFW_tendsto_objective`, `fcFW_tendsto_influence_zero`, `fcFW_summable_sq_influence`,
  `fcFW_min_abs_influence_le`, `fcFW_exists_abs_influence_lt`, and `fcFW_inf'_abs_influence_le`
  (`Papers/arxiv_2507_09808/FrankWolfe.lean`), and instantiated on the OHCA objective in
  `ohcaObjective_fcFW_tendsto_objective`, `ohcaObjective_fcFW_tendsto_influence_zero`,
  `ohcaObjective_fcFW_min_abs_influence_le`, `ohcaObjective_fcFW_inf'_abs_influence_le`, and
  `ohcaObjective_fcFW_exists_abs_influence_lt` (`Papers/arxiv_2507_09808/Convergence.lean`).

---

### 5. Diagonal Flatness in Lemma 7.1 (`P(L₁)` Piecewise Concavity)

- **Source location**: Section 7, Lemma 7.1 (`main.tex` lines 1062–1098) and Lemma 7.2
  (`main.tex` lines 1101–1110).
- **Note**: Lemma 7.1 asserts that for the discrete Manhattan-norm problem $P(L_1)$,
  the influence function $h_\mu(x)$ is *strictly* concave along every segment between distinct
  points $x_1 \ne x_2$ in each order-statistic rectangle $S_{j,k}$ (assuming without loss of
  generality in `main.tex` line 1087 that $\|x_1 - y_i\|_1 < \|x_2 - y_i\|_1$). Along $\pm 45^\circ$
  diagonal segments in $S_{j,k}$ satisfying $|x_{1,0} - x_{2,0}| = |x_{1,1} - x_{2,1}|$, one can
  have $\|x_1 - y_i\|_1 = \|x_2 - y_i\|_1$ for every demand point $y_i$, making
  $t \mapsto \|t x_1 + (1 - t) x_2 - y_i\|_1$ and hence $t \mapsto h_\mu(t x_1 + (1 - t) x_2)$
  constant in $t$. In addition, at the degenerate boundary mass $b = 0$, $h_\mu \equiv 0$ is
  identically zero on $S_{j,k}$.
- **Impact on downstream results**: None for $b > 0$, and **none at all for Theorem 7.1**.
  Specifically, $h_\mu$ is unconditionally concave on $S_{j,k}$ for all $b \ge 0$, and for $b > 0$
  it is **strictly concave along every non-$\pm 45^\circ$ segment**
  ($|x_{1,0} - x_{2,0}| \ne |x_{1,1} - x_{2,1}|$), which includes all horizontal and vertical
  segments in $S_{j,k}$. Coordinate-wise horizontal and vertical perturbations therefore suffice to
  prove **Lemma 7.2** for all $b > 0$, and **Theorem 7.1** ($\mathrm{supp}(\mu^*) \subseteq V$)
  holds **unconditionally for all $b \ge 0$** (since $\mathrm{supp}(0) = \emptyset \subseteq V$ at
  $b = 0$).
- **Lean counterexamples**:
  `Papers.arxiv_2507_09808.not_strictConcaveOn_gridRectangle_l1Influence` (with $n = 2$,
  $y_1 = (0,0)$, $y_2 = (1,1)$, $\lambda_1 = \lambda_2 = 1/2$, $b = 1$, $\beta$ given by
  `waalewijnDeathFunction`, and $x_1 = (1,0), x_2 = (0,1) \in S_{1,1} = [0,1]^2$) and
  `Papers.arxiv_2507_09808.not_minimizers_gridRectangle_subset_rectVertices_zero_mass` ($b = 0$)
  in `Papers/arxiv_2507_09808/ManhattanNorm.lean`.
- **Amended and unconditional Lean theorems**:
  - `concaveOn_gridRectangle_l1Influence`, `strict_concave_gridRectangle_l1Influence`, and
    `strict_concave_gridRectangle_l1Influence_of_exists_ne` (amended Lemma 7.1).
  - `minimizers_gridRectangle_subset_rectVertices` (Lemma 7.2 for all $b > 0$).
  - `support_optimal_ohcaL1Objective_subset_gridVertices` (unconditional Theorem 7.1 for all
    $b \ge 0$).

---

### Minor Expository / Notation Notes

- **Closed-ball notation in `(P)` vs. Theorem 4.5**: In Section 4's restricted formulation `(P)`
  (`main.tex` line 420), $\bar{B}(y, t)$ is written as $B(y, t) \cap \mathcal{S}$, whereas
  Theorem 4.5 (`main.tex` line 479), Section 5.2 ($n = 3$ centroid
  $o \in \mathrm{cvx}(\mathcal{S}) \setminus \mathcal{S}$), and Section 7's discrete $P(L_1)$
  problem (`main.tex` line 1008) evaluate $\delta_x(\bar{B}(y, t)) = \mathbb{I}_{[\|y - x\|, \infty)}(t)$
  on the full closed ball $B(y, t)$ (equivalently $B(y, t) \cap \mathrm{cvx}(\mathcal{S})$ for
  measures supported on $\mathrm{cvx}(\mathcal{S})$). `Papers/arxiv_2507_09808/Objective.lean`
  formalizes both `ohcaObjective` (using `Metric.closedBall y t`) and `ohcaIncidentBallObjective`
  (using `Metric.closedBall y t ∩ S`), proving their equivalence when $\mu(\mathcal{S}^c) = 0$ and
  proving Theorem 4.1 for both functionals.
- **Display factor in Section 5.2**: In `main.tex` line 664, the numerical evaluation writes
  $h_{\tilde{\mu}}(o) = \frac{1}{3} e^{-b/3}(-0.0129) < 0$ (plugging $b = 1$ into the prefactor
  $\frac{b}{3} e^{-b/3}$ of line 662). For every $b > 0$, the exact prefactor $\frac{b}{3} e^{-b/3}$
  is strictly positive and $3\beta(1/\sqrt{3}) - 2\beta(1) - \beta(0) \in (-0.0130, -0.0128)$, so
  $h_{\tilde{\mu}}(o) < 0$ holds for all $b > 0$ (`waalewijnDeathFunction_not_support_subset_triDemandSet`
  in `Papers/arxiv_2507_09808/DemandPoints.lean`).

## Source & Attribution

- **Title**: *Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces*
- **Author(s)**: Di Yu, Shane G. Henderson, Raghu Pasupathy
- **Copyright**: Copyright © 2025 Di Yu, Shane G. Henderson, Raghu Pasupathy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09808 (`arXiv:2507.09808v1`, `arXiv:2507.09808`); arXiv math.OC (2025-07-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, theorems, analytical special cases, and appendices of `arXiv:2507.09808v1` are formalized inside `namespace Papers.arxiv_2507_09808` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses. Five minor statement discrepancies in the preprint (a missing $1/b$ mass-scaling factor when adapting a $b = 1$ Frank-Wolfe bound to $\mathcal{M}^+(\mathcal{X}, b)$, general $L$-smoothness under single-set total variation, the $k = 0$ empty-active-set case in Lemma 3.1, $\ell^1$ vs. $\ell^2$ summability of influence values in Theorem 3.2, and $\pm 45^\circ$ diagonal flatness in Lemma 7.1) are documented with constructive counterexamples and sharp amended formulations in `## Formalization Notes`. Section 6 consists of numerical experiments alongside the radial influence decomposition in Section 6.1, whose analytical identity is formalized in [`Differentiability.lean`](Papers/arxiv_2507_09808/Differentiability.lean).

## Module Structure & Source Correspondence

- [`Preliminaries.lean`](Papers/arxiv_2507_09808/Preliminaries.lean) — **Section 3.1 (Definitions 3.1–3.5) & Appendix B path calculus**:
  - Fixed-mass Borel measures `fixedMassMeasures` on `Plane2 := EuclideanSpace ℝ (Fin 2)`, scaled Dirac atoms `scaledDirac`, convex combinations `convexCombMeasure`, and finite convex hulls `measureConvexHull` (Definition 3.1).
  - Open-ball support `ballSupport` (Definition 3.2, equation (3)) and its equality `ballSupport_eq_support` with `MeasureTheory.Measure.support`.
  - Gâteaux directional derivatives `HasDirectionalDeriv`, `vonMisesDeriv`, `influenceFunction`, and linear von Mises differentiability `HasVonMisesDeriv` (Definition 3.3, equations (4)–(6)).
  - Single-set supremum total variation distance `tvDist` (equation (8), bridged via `tvDist_eq_half_measureTheory_tvDist` to `MeasureTheory.tvDist`), diameter `tvDiam`, `L`-smoothness `IsLSmooth` (Definition 3.4, equation (7)), Euclidean projection `euclidProj` (backed by `Optimization.metricProj`) and preimage `euclidProjPreimage` (Definition 3.5), and segment derivative / quadratic upper bound `smoothFunctional_le_of_isLSmooth`.
- [`FrankWolfe.lean`](Papers/arxiv_2507_09808/FrankWolfe.lean) — **Section 3.2 (dFW & fc-FW Convergence Theory)**:
  - Deterministic Frank-Wolfe (`IsDFWSequence`) and $O(1/k)$ complexity bounds (`dFW_suboptimality_le_of_isSmoothFunctional`, `dFW_suboptimality_le`; Theorem 3.1).
  - Fully-corrective Frank-Wolfe (`IsFcFWSequence`, Algorithm 1), sufficient decrease (`fcFW_sufficient_decrease`, Lemma 3.1), objective monotonicity/convergence (`fcFW_tendsto_objective`), vanishing influence values (`fcFW_tendsto_influence_zero`), square-summability (`fcFW_summable_sq_influence`), and $O(1/\sqrt{k})$ minimum-influence rate (`fcFW_min_abs_influence_le`, `fcFW_inf'_abs_influence_le`, `fcFW_exists_abs_influence_lt`; Theorem 3.2).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2507_09808/ErrataCounterexamples.lean) & [`ErrataHarmonic.lean`](Papers/arxiv_2507_09808/ErrataHarmonic.lean) — **Counterexamples for Statement Discrepancies**:
  - Constructive witnesses `not_dFW_bound_unscaled`, `not_smoothFunctional_half_of_isLSmooth`, `not_fcFW_decrease_of_empty_init`, `not_summable_abs_influence_fcFW`, and `not_summable_abs_influence_fcFW_singleton_init` (see `## Formalization Notes`).
- [`Objective.lean`](Papers/arxiv_2507_09808/Objective.lean) — **Section 1.1, Section 4 (Theorems 4.1–4.4) & Appendix A**:
  - `DeathFunction`, Stieltjes measure `DeathFunction.measure`, quantile inverse `DeathFunction.inv`, and the empirical survival curve `waalewijnDeathFunction`.
  - Equivalent formulations of the OHCA objective (`ohcaObjective`, `ohcaIncidentBallObjective`, `ohcaObjective_eq_quantile`, `ohcaObjective_eq_intervalIntegral`; equations (1)–(2)).
  - Restricted measure `restrictedMeasure` and Theorem 4.1 (`restrictedMeasure_mem_fixedMassMeasures`, `ohcaObjective_restrictedMeasure_le`, `ohcaIncidentBallObjective_restrictedMeasure_le`), plus transfer `ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull` to ambient problem `(P₀)`.
  - Theorem 4.2 & Appendix A: convexity (`fixedMassMeasures_closedConvexHull_convex`) and weak* / sequential compactness (`isCompact_feasibleFiniteMeasures`, `isSeqCompact_feasibleFiniteMeasures`).
  - Theorem 4.3 (`ohcaObjective_convexCombMeasure_le`), weak* lower semicontinuity (`lowerSemicontinuous_ohcaObjective`), and Theorem 4.4 (`exists_optimal_ohcaObjective`, `exists_optimal_ohcaObjective_univ`).
- [`Differentiability.lean`](Papers/arxiv_2507_09808/Differentiability.lean) — **Section 4 (Theorems 4.5–4.6, Lemma 4.1), Section 6.1 & Appendix B (Lemmas 10.1–10.2)**:
  - Theorem 4.5 (`hasDirectionalDeriv_ohcaObjective`, `vonMisesDeriv_ohcaObjective_eq`, `influenceFunction_ohcaObjective_eq`, `hasVonMisesDeriv_ohcaObjective`, `vonMisesDeriv_ohcaObjective_eq_inv_mul_integral`), radial decomposition `influenceFunction_ohcaObjective_eq_radial_add_const`, and global continuity `continuous_influenceFunction_ohcaObjective`.
  - Appendix B: $(2b + 1)$-smoothness (`ohcaObjective_isLSmooth`, `ohcaObjective_sSup_influence_sub_le`; Lemma 10.1) and the Smooth Functional Inequality (`ohcaObjective_smoothFunctional_ineq`, `ohcaObjective_isSmoothFunctional`; Lemma 10.2).
  - Theorem 4.6 (`ohcaObjective_optimal_iff_influenceFunction_nonneg`) and Lemma 4.1 (`ohcaObjective_ballSupport_subset_influenceFunction_zero`, `ohcaObjective_ballSupport_subset_gradient_zero`, plus $\mu^*$-a.e. forms).
- [`DemandPoints.lean`](Papers/arxiv_2507_09808/DemandPoints.lean) — **Section 5 (Analytical Special Cases `n = 2` & `n = 3`)**:
  - Section 5.1, Theorem 5.1 (`twoDemandOptMeasure_isOptimal`, `twoDemandOptMeasure_isOptimal_univ`, `ballSupport_twoDemandOptMeasure_subset`) across all three $\lambda_1/\lambda_2$ regimes.
  - Section 5.2 (`n = 3` unit equilateral triangle): closed-form influence `influenceFunction_triSymmetricMeasure` and rigorous interval-enclosure proofs `waalewijnDeathFunction_not_support_subset_triDemandSet` and `exists_optimal_not_support_subset_triDemandSet` showing $h_{\tilde{\mu}}(o) < 0$ and $\mathrm{supp}(\mu^*) \not\subseteq \{y_1, y_2, y_3\}$ for every $b > 0$ and every optimal measure $\mu^*$.
- [`ManhattanNorm.lean`](Papers/arxiv_2507_09808/ManhattanNorm.lean) — **Section 7 (Manhattan Norm Comparison & Grid Support)**:
  - Manhattan norm `l1Norm`, `closedL1Ball`, Manhattan-norm OHCA objective `ohcaL1Objective`, and $L_2$/$L_1$ objective comparison inequality `ohcaObjective_le_ohcaL1Objective`.
  - Discrete problem $P(L_1)$, discrete $L_1$ influence formula `influenceFunction_ohcaL1Objective_discrete_eq_radial_add_const`, and order-statistic rectangles/vertices `gridRectangle`, `rectVertices`, `gridVertices` via `Tuple.sort`.
  - Diagonal flatness counterexample `not_strictConcaveOn_gridRectangle_l1Influence` and repaired directional strict concavity `strict_concave_gridRectangle_l1Influence` (Lemma 7.1), Lemma 7.2 `minimizers_gridRectangle_subset_rectVertices`, 2D $L_1$ convex-hull domination `exists_mem_closedConvexHull_l1Norm_le`, and unconditional Theorem 7.1 `support_optimal_ohcaL1Objective_subset_gridVertices`.
- [`Convergence.lean`](Papers/arxiv_2507_09808/Convergence.lean) — **End-to-End OHCA Convergence & Joint Trajectory Existence**:
  - End-to-end Theorem 3.1 (`ohcaObjective_dFW_suboptimality_le`, `ohcaObjective_dFW_suboptimality_le_univ`), Lemma 3.1 (`ohcaObjective_fcFW_sufficient_decrease`), and Theorem 3.2 (`ohcaObjective_fcFW_tendsto_objective`, `ohcaObjective_fcFW_tendsto_influence_zero`, `ohcaObjective_fcFW_min_abs_influence_le`, `ohcaObjective_fcFW_inf'_abs_influence_le`, `ohcaObjective_fcFW_exists_abs_influence_lt`, `ohcaObjective_fcFW_suboptimality_le`) directly on `ohcaObjective`.
  - Joint existence / non-vacuity of `dFW` and `fc-FW` trajectories on compact nonempty $S \subseteq \mathbb{R}^2$ (`exists_isMinOn_influenceFunction_closedConvexHull`, `exists_isDFWSequence_ohcaObjective`, `exists_isMinOn_ohcaObjective_measureConvexHull`, `exists_isFcFWSequence_ohcaObjective`) and joint optimality/support localization for $P(L_1)$ (`exists_optimal_ohcaL1Objective_support_subset_gridVertices`).
