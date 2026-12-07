# Scenario Reduction for Distributionally Robust Optimization (`arXiv:2503.11484`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified in the compiled LaTeX source
of `arXiv:2503.11484` (*Scenario Reduction for Distributionally Robust Optimization*, staged source
revision dated `2026-03-09`), together with compiling counterexamples on genuine carriers satisfying
the paper's standing assumptions and the amended theorems proved in Lean 4.

---

### 1. Corollary 3.2 (`coro:diagonale`): Convex Diagonal Segment vs. Unbounded Affine Line

- **Source location**: `3_Partitioning.tex:76–78` and Appendix proof
  `8_Appendix.tex:70–118` (`arXiv:2503.11484`, revision dated `2026-03-09`).
- **Note**: Corollary 3.2 states that any point $s'$ on the line joining
  $\underline{s}$ and $\overline{s}$ achieves the optimal single-scenario approximation ratio
  $\max_{i=1,\dots,m} \overline{s}_i / \underline{s}_i$, and the proof in `8_Appendix.tex:71–76`
  writes $s' = \lambda \underline{s} + (1 - \lambda) \overline{s}$ with $\lambda \ge 0$. In lines
  102–109 of `8_Appendix.tex`, however, deducing $\lambda (\underline{s}_j / s'_j -
  \underline{s}_i / s'_i) \le 0$ from $\overline{s}_i / s'_i - \overline{s}_j / s'_j \le 0$
  requires $1 - \lambda \ge 0$ (i.e. $\lambda \le 1$) as well as $\lambda \ge 0$. On the scenario
  box $\mathcal{S} = [1, 3] \times [1, 2] \subset \mathbb{R}^2_{>0}$ of Figure 1
  (`optSingleRatio S = 3`), taking $\lambda = 6/5 \ge 0$ yields the strictly positive point
  $s' = (3/5, 4/5) \in \mathbb{R}^2_{>0}$ (satisfying Assumption 2.2) with
  $\alpha(s', \mathcal{S}) \beta(s', \mathcal{S}) = 5 \cdot (4/5) = 4 > 3$, and taking
  $\lambda = -1$ yields $s' = (5, 3) \in \mathbb{R}^2_{>0}$ with ratio $(2/3) \cdot 5 = 10/3 > 3$.
- **Lean counterexample**:
  `Papers.arxiv_2503_11484.exists_affine_line_gt_optSingleRatio`
  (`Papers/arxiv_2503_11484/RepresentativeGeometry.lean`).
- **Formalized statement**: Every point $s' = \lambda \underline{s} + (1 - \lambda) \overline{s}$ on
  the convex line segment $\lambda \in [0, 1]$ (the diagonal of the bounding hyperrectangle) is
  strictly positive and achieves $\alpha(s', \mathcal{S}) \beta(s', \mathcal{S}) =
  \max_i (\overline{s}_i / \underline{s}_i)$, proved in
  `Papers.arxiv_2503_11484.clusterRatio_convex_comb_eq_optSingleRatio`.

---

### 2. Lemma A.3(1) (`App:representatives`): Set Intersection vs. Set Equality of `argmax`

- **Source location**: `8_Appendix.tex:246–280` (`\label{App:representatives}`, item 1;
  `arXiv:2503.11484`, revision dated `2026-03-09`).
- **Note**: Lemma A.3(1) states that a normalized cluster representative
  $\tilde{s} \in \mathbb{R}^n_+$ is optimal with respect to $\gamma = \alpha \beta$ if and only if
  $\mathrm{arg\,max}_i \tilde{s}^i = \mathrm{arg\,max}_i (\overline{s}^i / \tilde{s}^i)$. When
  coordinate maxima have ties (as occurs at the boundary optimal representative
  $\tilde{s} = \underline{s}$ established in Lemma 3.1), the two $\mathrm{arg\,max}$ sets need not
  be equal as sets: on $\mathcal{S} = [1, 3] \times [1, 2]$ ($\underline{s} = (1, 1)$,
  $\overline{s} = (3, 2)$), $\tilde{s} = (1, 1) \in \mathcal{S}$ achieves the optimal ratio
  $\gamma_{\min} = 3$, whereas $\mathrm{arg\,max}_i \tilde{s}_i = \{0, 1\}$ and
  $\mathrm{arg\,max}_i (\overline{s}_i / \tilde{s}_i) = \{0\}$.
- **Lean counterexample**:
  `Papers.arxiv_2503_11484.exists_optimal_representative_argmaxSet_ne`
  (`Papers/arxiv_2503_11484/RepresentativeGeometry.lean`).
- **Formalized statement**: A strictly positive representative $\tilde{s}$ achieves the optimal ratio
  $\max_i (\overline{s}_i / \underline{s}_i)$ if and only if the two coordinate maximizer sets
  $\mathrm{arg\,max}_i (\tilde{s}_i / \underline{s}_i)$ and
  $\mathrm{arg\,max}_i (\overline{s}_i / \tilde{s}_i)$ have nonempty intersection, proved in
  `Papers.arxiv_2503_11484.clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty` (and in
  normalized form `clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty_of_scenLower_one`).

---

### 3. Lemma 4.2 (`lemredellips`): Ellipsoidal Ambiguity Projection and Simplex Nonnegativity

- **Source location**: `4_Ambuiguityreduction.tex:86–92` (`\lemredellips`) and Appendix proof
  `8_Appendix.tex:414–433` (`arXiv:2503.11484`, revision dated `2026-03-09`).
- **Note**: Lemma 4.2 states that for an ellipsoidal ambiguity set on the
  probability simplex,
  $\mathcal{P} = \{p \in [0, 1]^{|\mathcal{S}|}: (p - p^0)^\top \Sigma^{-1} (p - p^0) \le r^2,\
  \sum_i p_i = 1\}$, its linear image $\tilde{\mathcal{P}} = \{A p : p \in \mathcal{P}\}$ under the
  cluster aggregation matrix $A \in \{0, 1\}^{K \times |\mathcal{S}|}$ equals
  $\mathcal{E}_{\mathrm{red}} = \{\tilde{p} \in [0, 1]^K: (\tilde{p} - A p^0)^\top
  (A \Sigma A^\top)^{-1} (\tilde{p} - A p^0) \le r^2,\ \sum_j \tilde{p}_j = 1\}$. While Lemma A.4
  maps the unconstrained ellipsoid $\Omega = \{p \in \mathbb{R}^{|\mathcal{S}|}:
  (p - p^0)^\top \Sigma^{-1} (p - p^0) \le r^2\}$ onto the reduced unconstrained ellipsoid and
  $A$ automatically preserves the affine hyperplane $\sum_i p_i = 1$, intersecting $\Omega$ with
  the nonnegativity orthant $[0, 1]^{|\mathcal{S}|}$ before applying $A$ can be strictly smaller
  than intersecting after applying $A$: for $|\mathcal{S}| = 3$, $K = 2$ with clusters $\{0, 1\}$
  and $\{2\}$, $\Sigma = I_3 \succ 0$, $p^0 = (1/10, 5/10, 4/10) \in \Delta_3$, and $r = 3/4 > 0$,
  both $\tilde{p} = (0, 1)$ and the strictly positive vector $\tilde{p} = (1/100, 99/100)$ belong
  to $\mathcal{E}_{\mathrm{red}}$, yet neither admits a preimage $p \in \mathcal{P}$ because the
  minimum-norm preimages violate $p_0 \ge 0$.
- **Lean counterexample**:
  `Papers.arxiv_2503_11484.exists_ellipsoidalAmbiguitySet_strict_subset`
  (`Papers/arxiv_2503_11484/AmbiguityReduction.lean`).
- **Amended statements**: Universal outer inclusion $\tilde{\mathcal{P}} \subseteq
  \mathcal{E}_{\mathrm{red}}$ is proved in
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet_ellipsoidal_subset`, and exact set
  equality $\tilde{\mathcal{P}} = \mathcal{E}_{\mathrm{red}}$ is proved when minimum-$\Sigma^{-1}$-norm
  preimages remain nonnegative (`reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_nonneg_preimage`),
  including the explicit small-radius interior condition $r^2 \Sigma_{ii} \le (p^0_i)^2$
  (`reducedDiscreteAmbiguitySet_ellipsoidal_eq_of_radius_sq_le`).

---

### 4. Section 5 (`eq:eigvals`): Spectral Cluster Product Guarantee and Representative Scaling

- **Source location**: `5_Extension.tex:88–93` (`\label{eq:eigvals}`; `arXiv:2503.11484`, revision
  dated `2026-03-09`).
- **Note**: For fixed positive-definite cluster representatives $\tilde{Q}_j$ and
  per-cluster spectral ratios $\alpha_j = \max_{i \in \mathcal{S}_j}
  \lambda^{\max}(Q_i) / \lambda^{\min}(\tilde{Q}_j)$ and $\beta_j = \max_{i \in \mathcal{S}_j}
  \lambda^{\max}(\tilde{Q}_j) / \lambda^{\min}(Q_i)$, line 93 states that the overall worst-case
  approximation guarantee is $\max_j \alpha_j \beta_j$. When $\tilde{Q}_j$ are used directly in
  `(DROred)` without per-cluster rescaling, differing relative scales across clusters require the
  product $(\max_j \alpha_j)(\max_j \beta_j)$: for $n = 2$, $K = 2$, $Q_1 = I_2$,
  $\tilde{Q}_1 = \mathrm{diag}(10, 40)$ ($\alpha_1 \beta_1 = 4$), $Q_2 = \mathrm{diag}(4, 1)$,
  $\tilde{Q}_2 = I_2$ ($\alpha_2 \beta_2 = 4$), and $\mathcal{P} = \{(1/11, 10/11)\}$, the unique
  minimizer $\tilde{x} = (1, 0)$ of `(DROred)` over $\mathcal{X} = \{(1, 0), (0, 9/10)\}$ incurs
  true DRO cost $41/11$ against optimal DRO value $81/100$, giving ratio $4100/891 > 4 =
  \max_j (\alpha_j \beta_j)$.
- **Lean counterexample**:
  `Papers.arxiv_2503_11484.exists_unrescaled_eig_max_prod_lt_ratio`
  (`Papers/arxiv_2503_11484/QuadraticExtension.lean`).
- **Amended statements**: Unrescaled representatives satisfy the $(\max_j \alpha_j)(\max_j \beta_j)$
  approximation bound (`Papers.arxiv_2503_11484.quadDROWorstCase_le_eigCluster_sup_mul_sup`), and
  rescaling each representative by $\tilde{Q}'_j = \beta_j^{-1} \tilde{Q}_j$ achieves the single-max
  guarantee $\max_j (\alpha_j \beta_j)$
  (`Papers.arxiv_2503_11484.quadDROWorstCase_le_eigCluster_sup_prod_rescaled`).

---

### 5. Example 2.1(iv) (`assump:func_assumps`): First-Stage Cost in Two-Stage Recourse Objectives

- **Source location**: `2_Scenario_reduction.tex:56–63` (Example 2.1(iv); `arXiv:2503.11484`,
  revision dated `2026-03-09`).
- **Note**: Example 2.1(iv) lists two-stage optimal value functions of the form
  $f(x, s) = c^\top x + \min_{y \in \mathcal{Y}(x)} g(y)^\top s$ with $g(y) \ge 0$ componentwise as
  satisfying Assumption 2.1, whose condition (ii) requires $f(x, \alpha s) \le \alpha f(x, s)$ for
  all $\alpha > 0$. Because the deterministic first-stage term $c^\top x$ does not scale with $s$,
  for $c^\top x > 0$ and $\alpha \in (0, 1)$ (or $c^\top x < 0$ and $\alpha > 1$) one can have
  $f(x, \alpha s) > \alpha f(x, s)$: for $n = m = 1$, $c = x = g = s = (1) > 0$,
  $\mathcal{Y}(x) = \{*\}$, and $\alpha = 1/2 > 0$, $f(x, \alpha s) = 1 + 1/2 = 3/2 > 1 =
  (1/2) \cdot 2 = \alpha f(x, s)$.
- **Lean counterexample**:
  `Papers.arxiv_2503_11484.exists_twoStageRecourseObj_not_posSubhomogeneous`
  (`Papers/arxiv_2503_11484/Defs.lean`).
- **Amended statements**: On nonnegative scenarios, $f(x, s) = c^\top x +
  \inf_{y \in \mathcal{Y}(x)} g(y)^\top s$ (`twoStageRecourseObj`) is coordinatewise monotone for
  all $c$, satisfies $f(x, \alpha s) \le \alpha f(x, s)$ for all $\alpha \ge 1$ whenever
  $c^\top x \ge 0$ (sufficient for in-box and $\beta = 1$ rescaled representatives where
  $\alpha, \beta \ge 1$), and satisfies $f(x, \alpha s) \le \alpha f(x, s)$ for all $\alpha > 0$
  when $c^\top x = 0$, proved in
  `Papers.arxiv_2503_11484.twoStageRecourseObj_mono_and_subhomogeneous_of_one_le` and
  `Papers.arxiv_2503_11484.isMonotonePosHomogeneous_recourse`.

## Source & Attribution

- **Title**: *Scenario Reduction for Distributionally Robust Optimization*
- **Author(s)**: Kevin-Martin Aigner, Sebastian Denzler, Frauke Liers, Sebastian Pokutta, Kartikey Sharma
- **Copyright**: Copyright © 2026 Kevin-Martin Aigner, Sebastian Denzler, Frauke Liers, Sebastian Pokutta, Kartikey Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11484 (`arXiv:2503.11484v3`, staged preprint dated `2026-03-09`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical theory of `arXiv:2503.11484` inside
`namespace Papers.arxiv_2503_11484` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional or custom axioms:

- **Sections 1–2 (Continuous & Discrete DRO, Box LP Duality, Scenario Aggregation)**:
  measure-theoretic and finite-scenario stochastic, robust, and distributionally robust
  optimization, recovery of stochastic optimization on singleton ambiguity sets and classical robust
  optimization over Dirac-containing / simplex ambiguity sets, strong linear programming duality for
  box confidence-interval ambiguity sets (`Eq:DRO_reformulated_box`), monotone positively
  subhomogeneous objective classes (Example 2.1), compact strictly positive scenario scaling bounds
  (Lemma 2.3), and the worst-case $(\alpha \beta)$-approximation (and degree-$\gamma$
  $(\alpha \beta)^\gamma$) theorems for reduced ambiguity sets (Theorem 2.4 and Remark 1).
- **Section 3 & Appendix A (Optimal Representative Geometry, Hyperrectangle Tradeoff Bounds, MIP)**:
  optimal single-cluster representative ratio $\max_i (\overline{s}_i / \underline{s}_i)$
  (Lemma 3.1), optimality along the convex diagonal segment (Corollary 3.2), axis-scaling
  invariance (Lemma A.1), planar optimal wedge and equal-ratio diagonal characterizations
  (Theorem A.2), general $\mathrm{arg\,max}$-intersection optimality criterion and convexity of the
  optimal representative set (Lemma A.3), one-dimensional geometric interval partitioning
  $t_K([a, b]) = (b / a)^{1/K}$ (Lemma 3.4), multi-dimensional hyperrectangle grid tradeoff bound
  $t_K(\mathcal{S}) \le \max_i (\overline{s}_i / \underline{s}_i)^{1/r_i}$ (Theorem 3.3), and the
  discrete clustering MINLP, rescaled MIP linearization, and componentwise Big-M exactness.
- **Section 4 & Appendix A (Ambiguity Set Dimension Reduction)**:
  full row rank of the cluster assignment matrix $A \in \{0, 1\}^{K \times |\mathcal{S}|}$, exact
  projection of box confidence-interval ambiguity sets (Lemma 4.1), Euclidean operator norm bound
  $\|A^\top (A A^\top)^{-1} A\| \le 1$ (Lemma A.5), linear transformations of spheres and
  ellipsoids (Lemma A.4), and ellipsoidal ambiguity set projection (Lemma 4.2, establishing
  universal outer inclusion, exactness when minimum-norm preimages remain nonnegative, and a
  boundary counterexample).
- **Sections 5–6 (Convex Quadratic Objectives, MISDP, Spectral Bounds, Markowitz Portfolio DRO)**:
  Loewner-order equivalence for $f(x, Q) = x^\top Q x$, quadratic DRO $(\alpha \beta)$-guarantees,
  matrix clustering and scalar Big-M exactness (Theorem 5.1), linearized MISDP reformulation and
  eigenvalue Big-M exactness, spectral Loewner bounds (`eq:eigvals`), combined quadratic-plus-linear
  objectives, and instantiation on Markowitz portfolio optimization together with the Approximation
  Factor and Scenario Reduction Factor metrics.

Empirical solver runtimes, $k$-means timing comparisons, MIPLIB benchmark tables, and NASDAQ-100
backtest plots in Section 6 and Appendix B are computational experiments and are outside the scope
of formal proof. Five statement discrepancies encountered during formalization are documented with
explicit counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_2503_11484/Defs.lean` | Section 1 (`Eq:SO`, `Eq:DRO`, `Eq:DRO_reformulated_box`) & Section 2 (`Eq:Approx_quality`, Assumptions 2.1–2.2, Example 2.1, `Eq:ambiguity_reduced`, `Eq:DRO_reduced`) |
| `Papers/arxiv_2503_11484/ScenarioReduction.lean` | Section 2 Lemma 2.3 (`assump:scenario_bounds`), Theorem 2.4 (`thm:abapprox`), Remark 1(1)–(2), intended-domain witness |
| `Papers/arxiv_2503_11484/RepresentativeGeometry.lean` | Section 3.1 Lemma 3.1 (`lem:single_scenario`), Corollary 3.2 (`coro:diagonale`), Appendix A Lemma A.1, Theorem A.2, Lemma A.3 |
| `Papers/arxiv_2503_11484/ScenarioPartitioning.lean` | Section 3.2 `prob:opt_partition`, Lemma 3.4 (`lem:one_dim_approx_bound`), Theorem 3.3 (`thm:approx_bound`), Section 3.3 `Eq:Clustering_MINLP` & `Eq:Clustering_MIP` |
| `Papers/arxiv_2503_11484/AmbiguityReduction.lean` | Section 4 `Eq:reduced_ambiguity`, Lemma 4.1 (`def:reduced_ambiguity_set`), Lemma 4.2 (`Sec:ellipsoidal`), Appendix A Lemmas A.4–A.5 |
| `Papers/arxiv_2503_11484/QuadraticExtension.lean` | Section 5 Theorem 5.1, `Eq:MISDP`, `eq:eigvals`, quadratic-plus-linear extension, Section 6 metrics & Markowitz portfolio DRO |
| `Papers/arxiv_2503_11484.lean` | Root umbrella re-exporting all six modules |
