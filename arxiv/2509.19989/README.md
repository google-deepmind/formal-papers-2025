# Ricci Flow on Weighted Digraphs with Balancing Factor (`arXiv:2509.19989v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
limit-free dual formulations, and analytical cycle and triangle examples of `arXiv:2509.19989v1`.

## Formalization Notes

The notes below record statement and calculation discrepancies identified in the compiled source
`main.tex` of Shuliang Bai, Rui Li, Shuang Liu, and Xin Lai,
*Ricci Flow on Weighted Digraphs with Balancing Factor* (`arXiv:2509.19989v1`), together with the
corresponding repaired Lean declarations and formal counterexample theorems in
`Papers.arxiv_2509_19989` (proved under standard Lean axioms).

---

### 1. Boundary Balancing Values in the Transition Kernel Support (`main.tex`, line 280)

- **Source text**: At the end of the definition of the balancing probability transition kernel
  (`main.tex`, lines 262–280), for $\beta : \mathcal{V} \to [0, 1]$ the text writes
  $$\mathrm{supp}\,P(x, \cdot) = \mathcal{N}^{\mathrm{out}}(x), \quad \mathrm{supp}\,P'(x, \cdot) = \mathcal{N}^{\mathrm{in}}(x) \quad \text{and} \quad \mathrm{supp}\,\mathcal{P}'(x, \cdot) = \mathcal{N}(x).$$
- **Mathematical note**: Besides the prime in $\mathcal{P}'(x, \cdot)$ for $\mathcal{P}(x, \cdot)$,
  for positive edge weights on a strongly connected digraph where both $\mathcal{N}^{\mathrm{in}}(x)$
  and $\mathcal{N}^{\mathrm{out}}(x)$ are nonempty,
  $\mathcal{P}(x, z) = \beta(x) P(x, z) + (1 - \beta(x)) P'(x, z)$ has support equal to the full
  neighborhood $\mathcal{N}(x) = \mathcal{N}^{\mathrm{in}}(x) \cup \mathcal{N}^{\mathrm{out}}(x)$
  whenever $\beta(x) \in (0, 1)$. At the allowed boundary values $\beta(x) = 0$ and $\beta(x) = 1$,
  its support is $\mathcal{N}^{\mathrm{in}}(x)$ and $\mathcal{N}^{\mathrm{out}}(x)$ respectively,
  which are strict subsets of $\mathcal{N}(x)$ whenever
  $\mathcal{N}^{\mathrm{in}}(x) \ne \mathcal{N}^{\mathrm{out}}(x)$.
- **Amended Lean statements & counterexample**:
  - Amended theorems: `Papers.arxiv_2509_19989.support_balancingProbKernel_of_mem_Ioo`,
    `support_balancingProbKernel_zero`, and `support_balancingProbKernel_one`
    (`BalancingKernel.lean`).
  - Formal counterexample:
    `Papers.arxiv_2509_19989.erratum_def31_balancingKernel_support_boundary`
    (`TriangleCounterexamples.lean`), showing on the strongly connected loopless directed $3$-cycle
    with unit weights that at $\beta \equiv 0$ and $\beta \equiv 1$ ($\beta : \mathcal{V} \to [0, 1]$),
    $\mathrm{supp}\,\mathcal{P}(0, \cdot)$ equals $\mathcal{N}^{\mathrm{in}}(0)$ and
    $\mathcal{N}^{\mathrm{out}}(0)$ respectively and differs from $\mathcal{N}(0)$.

---

### 2. Orientation of the Negative Laplacian Gradient (`main.tex`, line 566)

- **Source text**: At the end of the proof of the limit-free curvature representation
  (`main.tex`, line 566), after establishing $\kappa(x, y) = \inf_{f \in \mathcal{F}_{xy}} \nabla_{xy} \mathcal{L} f$
  for $\mathcal{L} = I - \mathcal{P} = -\Delta$, the concluding chain writes
  $$\kappa(x, y) = \inf_{f \in \mathcal{F}_{xy}} \nabla_{xy} \mathcal{L} f = \inf_{f \in \mathcal{F}_{xy}} \nabla_{yx} \Delta f.$$
- **Mathematical note**: Since $\mathcal{L} f = -\Delta f$, one has
  $$\nabla_{xy} \mathcal{L} f = \frac{\mathcal{L} f(y) - \mathcal{L} f(x)}{d(x, y)} = \frac{\Delta f(x) - \Delta f(y)}{d(x, y)} = -\nabla_{xy} \Delta f,$$
  whereas $\nabla_{yx} \Delta f = \frac{\Delta f(x) - \Delta f(y)}{d(y, x)}$ divides by the reverse
  directed distance $d(y, x)$ rather than $d(x, y)$. Whenever $d(y, x) \ne d(x, y)$, the two
  quantities differ by the ratio $d(x, y) / d(y, x)$ (`directedGradient_negLaplaceOp_swap`).
- **Amended Lean statement & counterexample**:
  - Amended theorem: `Papers.arxiv_2509_19989.llyCurvature_eq_sInf_negLaplace` (and
    `llyCurvature_eq_sInf` in `Curvature.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_thm311_negLaplace_swap`
    (`TriangleCounterexamples.lean`), showing on the strongly connected loopless directed $3$-cycle
    with unit weights and $\beta \equiv 1/2$ that $\inf_{f \in \mathcal{F}_{01}} \nabla_{10} \Delta f = 3/4 \ne 3/2 = \kappa(0, 1)$.

---

### 3. Missing Time Factor $t$ in the A Priori Weight Bounds (`main.tex`, line 726)

- **Source text**: In Step 2 (*Long time existence*) of the global existence and uniqueness proof in
  Section 4 (`main.tex`, lines 715–726), integrating the differential inequalities
  $-\frac{4 d_{\max}}{d_{\min}} w_e(t) \le \frac{d w_e(t)}{dt} \le \frac{4 d_{\max}}{d_{\min}} w_e(t)$
  is printed without the time factor $t$ in the exponents:
  $$w_e(0) e^{-\frac{4 d_{\max}}{d_{\min}}} \le w_e(t) \le w_e(0) e^{\frac{4 d_{\max}}{d_{\min}}}.$$
- **Mathematical note**: Integrating $\frac{d w_e}{dt} \in [\pm \frac{4 d_{\max}}{d_{\min}} w_e]$ on
  $[0, t]$ yields the time-dependent bounds
  $$w_e(0) e^{-\frac{4 d_{\max}}{d_{\min}} t} \le w_e(t) \le w_e(0) e^{\frac{4 d_{\max}}{d_{\min}} t},$$
  which remain strictly positive and finite on every compact interval $[0, T]$ and therefore suffice
  for global continuation to $[0, +\infty)$. A time-independent bound fails for sufficiently large $t$
  on asymmetric graphs with non-constant flow.
- **Amended Lean statement & counterexample**:
  - Amended theorems: `Papers.arxiv_2509_19989.normRicciFlow_exp_bounds` and
    `Papers.arxiv_2509_19989.sigmaRicciFlow_exp_bounds` (`RicciFlow.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_thm42_exp_bound_missing_t`
    (`TriangleCounterexamples.lean`), exhibiting positive unit-sum initial weights $w_0$ on the
    strongly connected loopless non-symmetric triangle ($\beta \equiv 1/2$, $4 d_{\max}/d_{\min} = 8$)
    whose unique global Ricci flow solution satisfies $w_{e_1}(20) > w_{e_1}(0) e^8$.

---

### 4. Summation Variable in Condition (4) of $*$-Couplings (`main.tex`, line 743)

- **Source text**: In the definition of a $*$-coupling $B$ for distinct vertices $x \ne y$
  (`main.tex`, lines 742–743), conditions (3) and (4) are written as:
  - (3) $\sum_{v \in \mathcal{V}} B(u, v) = -\mu_x(u)$ for all $u \ne x$,
  - (4) $\sum_{v \in \mathcal{V}} B(u, v) = -\mu_y(v)$ for all $v \ne y$.
- **Mathematical note**: Condition (4) is the column-marginal constraint corresponding to $\mu_y$ and
  requires summing over $u \in \mathcal{V}$ rather than $v \in \mathcal{V}$:
  $$\sum_{u \in \mathcal{V}} B(u, v) = -\mu_y(v) \qquad \text{for all } v \ne y,$$
  matching the undirected $*$-coupling definition in the cited paper of Bai, Lu, Lin, and Yau (2020).
  If $v$ is bound as the summation index on the left-hand side of condition (4), then for any $v \ne y$
  the condition forces $\mu_y(v) = \mu_x(u)$ for all $u \ne x$ and contradicts positivity on every
  strongly connected loopless digraph with at least two vertices.
- **Amended Lean statement & counterexample**:
  - Amended definition & theorem: `Papers.arxiv_2509_19989.IsStarCoupling` and
    `Papers.arxiv_2509_19989.starCurvature_eq_llyCurvature` (`DiscreteFlow.lean`).
  - Formal counterexamples: `Papers.arxiv_2509_19989.not_isLiteralStarCoupling` (`DiscreteFlow.lean`)
    and `Papers.arxiv_2509_19989.erratum_def51_starCoupling` (`TriangleCounterexamples.lean`), showing
    on the directed $2$-cycle (`cycleTwoDigraph`, $\beta \equiv 1/2$, unit weights) that the literal
    supremum vanishes ($0$) whereas $\kappa(0, 1) = 2$.

---

### 5. Edge-Weight Subscript in $\mu_{v_3}^\alpha(v_1)$ (`main.tex`, line 1094)

- **Source text**: In the general-weight lazy distribution display for $\mu_{v_3}^\alpha(v_1)$ on the
  non-symmetric triangle (`main.tex`, lines 1093–1094), the first equality correctly writes
  $$(1 - \alpha)\Big(\beta(v_3) \cdot 1 + (1 - \beta(v_3)) \cdot \tfrac{w_{e_4}}{w_{e_2} + w_{e_4}}\Big),$$
  while the simplified right-hand side prints $w_{e_1}$ in place of $w_{e_2}$:
  $$(1 - \alpha)\left[1 - (1 - \beta(v_3))\tfrac{w_{e_1}}{w_{e_1} + w_{e_4}}\right].$$
- **Mathematical note**: Since the in-edges at $v_3$ are $e_2 = (v_2 \to v_3)$ and $e_4 = (v_1 \to v_3)$,
  simplifying $\beta(v_3) + (1 - \beta(v_3)) \frac{w_{e_4}}{w_{e_2} + w_{e_4}}$ gives
  $$(1 - \alpha)\left[1 - (1 - \beta(v_3))\tfrac{w_{e_2}}{w_{e_2} + w_{e_4}}\right],$$
  which agrees with $\mu_{v_3}^\alpha(v_2) = (1 - \alpha)(1 - \beta(v_3))\tfrac{w_{e_2}}{w_{e_2} + w_{e_4}}$
  on line 1095 so that $\sum_z \mu_{v_3}^\alpha(z) = 1$. (At $t = 0$ with $w^0 = (1, 1, 1, 1)$, both
  expressions evaluate to $(1 - \alpha)\frac{1 + \beta(v_3)}{2}$.)
- **Amended Lean statement & counterexample**:
  - Amended theorem: `Papers.arxiv_2509_19989.nonsymmetricTriangle_lazyProbDist_general`
    (`TriangleExamples.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_ex62_mu3_general_weight`
    (`TriangleCounterexamples.lean`), showing for positive weights $w = (1, 2, 1, 1)$, $\beta \equiv 1/2$,
    and $\alpha = 1/2$ that $\mu_{v_3}^\alpha(v_1) = 1/3 \ne 3/8$.

---

### 6. Frozen-Curvature Exponential Formula in Case 1 (`main.tex`, line 1244)

- **Source text**: In Case 1 ($\beta \equiv 0.5$) of the non-symmetric triangle (`main.tex`,
  lines 1243–1244), after computing the initial curvatures $\kappa(0) = (1, 1, \frac{7}{4}, \frac{7}{4})$
  and $\overline{\kappa}_\sigma(0) = \frac{11}{8}$ at $w^0 = (1, 1, 1, 1)$, the text writes
  $$w_e(t) = w_e^0 \exp\big(-t(\kappa_e - \overline{\kappa}_\sigma)\big).$$
- **Mathematical note**: Under the continuous Ricci flow ODE
  $\frac{d w_e}{dt} = w_e(t)(-\kappa_e(w(t)) + \overline{\kappa}_\sigma(w(t)))$, the curvature
  $\kappa_{e_1}(w(t)) = \frac{1}{2} + \frac{w_{e_1}(t)}{w_{e_1}(t) + w_{e_4}(t)}$ varies with the edge
  weights as soon as $w_{e_1}(t) \ne w_{e_4}(t)$. Freezing $\kappa_e$ and $\overline{\kappa}_\sigma$ at
  their $t = 0$ values gives $w^{\mathrm{frozen}}(t) = (e^{3t/8}, e^{3t/8}, e^{-3t/8}, e^{-3t/8})$, whose
  total volume $2(e^{3t/8} + e^{-3t/8})$ strictly exceeds $\sigma = 4$ for every $t > 0$ and which does
  not satisfy the Ricci flow ODE; the qualitative initial derivative signs stated on line 1245 hold at
  $t = 0$.
- **Amended Lean statement & counterexample**:
  - Repaired initial-drift theorem: `Papers.arxiv_2509_19989.case1_sigmaAvgCurvature_and_signs`
    (`TriangleExamples.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_case1_exp_formula`
    (`TriangleCounterexamples.lean`), proving that the frozen-curvature exponential trajectory fails to
    solve `IsSigmaRicciFlowSolution` and has $\kappa_{e_1}(w^{\mathrm{frozen}}(t)) > 1$ for all $t > 0$.

---

### 7. Neighborhood Union Degree vs. Incident-Edge Degree Ratio in Case 2 (`main.tex`, lines 222–224 & 1250–1252)

- **Source text**: Section 2 (`main.tex`, lines 222–224) defines $\mathcal{N}(x) := \mathcal{N}^{\mathrm{in}}(x) \cup \mathcal{N}^{\mathrm{out}}(x)$
  and $\deg_x := |\mathcal{N}(x)|$, and Remark 3.1 (`main.tex`, line 298) writes
  $\beta(x) = \deg_x^{\mathrm{out}} / \deg_x$. In Case 2 of the non-symmetric triangle (`main.tex`,
  lines 1250–1252), the heading writes $\beta(x) = d_x^{\mathrm{out}} / d_x$ and evaluates
  $\beta(v_1) = \frac{2}{3}, \beta(v_2) = \frac{1}{2}, \beta(v_3) = \frac{1}{3}$ ("every edge,
  regardless of direction, is treated equally").
- **Mathematical note**: Because $v_1$ and $v_3$ are connected by the antiparallel edges
  $e_3 = (v_3 \to v_1)$ and $e_4 = (v_1 \to v_3)$, $\mathcal{N}^{\mathrm{in}}(x)$ and
  $\mathcal{N}^{\mathrm{out}}(x)$ overlap at $v_1$ and $v_3$: $|\mathcal{N}(v_1)| = |\{v_2, v_3\}| = 2$
  gives $\deg_{v_1}^{\mathrm{out}} / |\mathcal{N}(v_1)| = 1$ (which exceeds $1$ if in- and out-degrees
  are summed over $|\mathcal{N}(v_1)|$), whereas the incident-edge degree sum
  $\deg_x^{\mathrm{out}} + \deg_x^{\mathrm{in}}$ gives
  $\deg_x^{\mathrm{out}} / (\deg_x^{\mathrm{out}} + \deg_x^{\mathrm{in}}) = (2/3, 1/2, 1/3)$ and coincides
  with $\deg_x^{\mathrm{out}} / |\mathcal{N}(x)|$ whenever $\mathcal{N}^{\mathrm{in}}(x) \cap \mathcal{N}^{\mathrm{out}}(x) = \emptyset$.
- **Amended Lean statement & counterexample**:
  - Amended definitions & bridge: `Papers.arxiv_2509_19989.incidentDegRatioBalance`,
    `incidentDegRatioBalance_eq_degRatioBalance_of_disjoint`, and
    `nonsymmetricTriangle_incidentDegRatioBalance` (`TriangleExamples.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_case2_degRatio`
    (`TriangleCounterexamples.lean`), showing `degRatioBalance` evaluates to $(1, 1/2, 1/2) \ne (2/3, 1/2, 1/3)$
    on `nonsymmetricTriangleDigraph`.

---

### 8. Omitted $1/\sigma$ Normalization Factor in Case 2 Average Curvature (`main.tex`, line 1274)

- **Source text**: In Case 2 of the non-symmetric triangle (`main.tex`, lines 1272–1274), with initial
  weights $w^0 = (1, 1, 1, 1)$ (total volume $\sigma = 4$) and edge curvatures
  $\kappa = (\frac{7}{6}, \frac{7}{6}, \frac{5}{3}, \frac{5}{3})$, the text states
  $\overline{\kappa}_\sigma = \frac{17}{3}$.
- **Mathematical note**: By the $\sigma$-normalized average curvature formula
  $\overline{\kappa}_\sigma = \frac{1}{\sigma} \sum_{h \in \mathcal{E}} \kappa_h w_h$ (`main.tex`,
  line 789), the unnormalized sum is $\frac{7}{6} + \frac{7}{6} + \frac{5}{3} + \frac{5}{3} = \frac{17}{3}$,
  and dividing by $\sigma = 4$ gives $\overline{\kappa}_\sigma = \frac{17}{12}$ (matching the convention
  used in Case 1, where $\frac{1}{4}(1 + 1 + \frac{7}{4} + \frac{7}{4}) = \frac{11}{8}$, and in Cases 3
  and 4, where $\frac{1}{4}(\frac{2}{5} + \frac{6}{5} + \frac{13}{10} + \frac{8}{5}) = \frac{9}{8}$, as
  well as the stated negative drift on $e_3$ and $e_4$ since $\frac{5}{3} > \frac{17}{12}$).
- **Amended Lean statement & counterexample**:
  - Amended theorem: `Papers.arxiv_2509_19989.case2_sigmaAvgCurvature_and_signs`
    (`TriangleExamples.lean`).
  - Formal counterexample: `Papers.arxiv_2509_19989.erratum_case2_avgCurvature`
    (`TriangleCounterexamples.lean`), proving `sigmaAvgCurvature = 17/12 ≠ 17/3` and showing that
    substituting $17/3$ reverses the sign of the drift on $e_3$.

---

### 9. Sign Slips in Intermediate $W_1(\mu_{v_2}^\alpha, \mu_{v_3}^\alpha)$ Displays in Cases 3 & 4 (`main.tex`, lines 1289–1290 & 1322–1323)

- **Source text**:
  - In Case 3 ($\beta \equiv 0.2$, `main.tex`, lines 1288–1290), the display writes
    $$W_1(\mu_{v_2}^\alpha, \mu_{v_3}^\alpha) = \tfrac{1}{5}(1 - \alpha) d(v_1, v_3) + [\alpha - \tfrac{4}{5}(1 - \alpha)] d(v_2, v_3) = \alpha + \tfrac{1}{5}(1 - \alpha),$$
    while line 1300 states $\kappa_\alpha(v_2, v_3) = \frac{6}{5}(1 - \alpha)$ and line 1305 states
    $\kappa(v_2, v_3) = \frac{6}{5}$.
  - In Case 4 ($\beta \equiv 0.8$, `main.tex`, lines 1321–1323), the display writes
    $$W_1(\mu_{v_2}^\alpha, \mu_{v_3}^\alpha) = \tfrac{7}{10}(1 - \alpha) d(v_2, v_1) + [\alpha - \tfrac{4}{5}(1 - \alpha)] d(v_2, v_3) = \alpha - \tfrac{3}{5}(1 - \alpha),$$
    while line 1333 states $\kappa_\alpha(v_2, v_3) = \frac{2}{5}(1 - \alpha)$ and line 1338 states
    $\kappa(v_2, v_3) = \frac{2}{5}$.
- **Mathematical note**: Since $d(v_1, v_3) = 1$, $d(v_2, v_3) = 1$, and $d(v_2, v_1) = 2$ on the
  non-symmetric triangle, for all $\alpha \in [\frac{1}{2}, 1]$ one has:
  - In Case 3: $\frac{1}{5}(1 - \alpha) \cdot 1 + [\alpha - \frac{4}{5}(1 - \alpha)] \cdot 1 = \alpha - \frac{3}{5}(1 - \alpha)$,
    and the optimal transport plan (sending $\frac{2}{5}(1 - \alpha)$ from $v_1 \to v_1$,
    $\frac{1}{5}(1 - \alpha)$ from $v_1 \to v_3$, and $\alpha - \frac{2}{5}(1 - \alpha)$ from
    $v_2 \to v_3$) achieves cost $W_1(\mu_{v_2}^\alpha, \mu_{v_3}^\alpha) = \alpha - \frac{1}{5}(1 - \alpha)$,
    which yields the stated $\kappa_\alpha(v_2, v_3) = 1 - W_1 = \frac{6}{5}(1 - \alpha)$.
  - In Case 4: $\frac{7}{10}(1 - \alpha) \cdot 2 + [\alpha - \frac{4}{5}(1 - \alpha)] \cdot 1 = \alpha + \frac{3}{5}(1 - \alpha)$,
    which equals the true optimal transport cost $W_1(\mu_{v_2}^\alpha, \mu_{v_3}^\alpha) = \alpha + \frac{3}{5}(1 - \alpha)$
    and yields the stated $\kappa_\alpha(v_2, v_3) = 1 - W_1 = \frac{2}{5}(1 - \alpha)$.
- **Amended Lean statements & counterexamples**:
  - Amended theorems: `Papers.arxiv_2509_19989.case3_wasserstein` and
    `Papers.arxiv_2509_19989.case4_wasserstein` (`TriangleExamples.lean`).
  - Formal counterexamples: `Papers.arxiv_2509_19989.erratum_case3_wasserstein` and
    `Papers.arxiv_2509_19989.erratum_case4_wasserstein` (`TriangleCounterexamples.lean`,
    covering all $\alpha \in [\frac{1}{2}, 1)$).

## Source & Attribution

- **Title**: *Ricci Flow on Weighted Digraphs with Balancing Factor*
- **Author(s)**: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai
- **Copyright**: Copyright © 2025 Shuliang Bai, Rui Li, Shuang Liu, Xin Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19989 (`arXiv:2509.19989v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Discrepancies & Repairs**: Nine statement and calculation discrepancies identified in the
  compiled preprint `main.tex` are amended in the Lean statements
  and documented alongside compiling Lean counterexamples in `## Formalization Notes` (covering the boundary
  balancing-kernel support in Section 3.1, the negative Laplacian gradient orientation in
  Section 3.2, the missing time factor $t$ in the a priori exponential weight display in Section 4,
  the column-sum summation variable in the $*$-coupling definition in Section 5.1, and five
  algebraic/calculation items in the non-symmetric triangle benchmark of Section 6).
- **Numerical Plots**: In Section 6, all analytical formulas, sign regimes, closed-form trajectories
  (including the non-uniform balancing $3$-cycle trajectory of `\label{fig:3cycle_varybeta}`), and
  Case 1–4 curvature and initial-drift evaluations are formalized; numerical curve-plotting scripts
  behind the embedded PDF figures are outside formal scope.

## Module Overview

All paper-specific declarations reside inside `namespace Papers.arxiv_2509_19989` and are
re-exported by `Papers/arxiv_2509_19989.lean`:

| Module | Source Section | Summary of Formalized Results |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Section 2 | Directed simple paths (`directedPathSet`), path length (`directedPathLength`), extended-real and finite shortest-path directed distance (`directedDistanceEReal`, `directedDistance`), directed metric properties and asymmetry witness (`isDirectedMetric_directedDistance`, `directedDistance_asymm_witness`), diameter (`graphDiameter`), neighborhoods and degrees (bridged to `Digraph.inDegree` and `Digraph.outDegree`), and compactness of basepoint-normalized $1$-Lipschitz functions (`isCompact_lipOneBase`). |
| `BalancingKernel.lean` | Section 3.1 & 3.2 | Probability transition kernels (`outProbKernel`, `inProbKernel`, `balancingProbKernel`, `degRatioBalance`) on `ProbabilityTheory.IsProbDist`, exact kernel support characterizations (`support_outProbKernel`, `support_inProbKernel`, `support_balancingProbKernel_of_mem_Ioo`, `support_balancingProbKernel_zero`, `support_balancingProbKernel_one`), kernel $\ell^1$ weight-Lipschitz bound (`sum_abs_balancingProbKernel_sub_le`), $\alpha$-lazy random walks (`lazyProbDist`), directed Laplace operator (`laplaceOp`, `negLaplaceOp`), and $1$-Wasserstein optimal transport (`wassersteinDist`, `probWassersteinDist`) over `MeasureTheory.IsDiscreteCoupling` with Kantorovich–Rubinstein duality (`probWassersteinDist_eq_dual`) and joint convexity (`probWassersteinDist_convex`). |
| `Curvature.lean` | Section 3.2 & Sections 4–5 | Directed gradients and compact unit-gradient spaces (`directedGradient`, `gradOneLip`, `gradOneLipBaseAt`, `gradOneLipBase`, `gradOneLipBaseRight`), $\alpha$-Ricci and Lin–Lu–Yau curvatures (`alphaRicciCurvature`, `llyCurvature`), concavity/monotonicity/upper bounds, limit-free gradient infimum representation (`llyCurvature_eq_sInf`, `llyCurvature_eq_sInf_negLaplace`), scaling invariance (`llyCurvature_smul`), global Lipschitz continuity in edge weights (`abs_llyCurvature_sub_le`), and unified edge-weight, volume, edge-curvature, average-curvature, and curvature-bound API (`DigraphEdge`, `graphVolume`, `edgeCurvature`, `avgCurvature`, `sigmaAvgCurvature`, `curvatureLipBound`). |
| `RicciFlow.lean` | Section 4 & Section 5.2 | Unnormalized, unit-normalized, and $\sigma$-normalized continuous Ricci flow ODEs (`IsUnnormRicciFlowSolution`, `IsNormRicciFlowSolution`, `IsSigmaRicciFlowSolution`), volume conservation, unnormalized-to-normalized scaling correspondence (`normRicciFlow_of_unnormRicciFlow`, `sigmaRicciFlow_of_unnormRicciFlow`), time-dependent exponential weight bounds (`normRicciFlow_exp_bounds`, `sigmaRicciFlow_exp_bounds`), and global existence and uniqueness on $[0, +\infty)$ (`existsUnique_normRicciFlowSolution`, `existsUnique_sigmaRicciFlowSolution`). |
| `DiscreteFlow.lean` | Section 5 | Limit-free $*$-couplings (`IsStarCoupling`), $*$-coupling curvature (`starCurvature`), existence of $*$-couplings (`exists_isStarCoupling`), full duality $\kappa^\ast(x, y) = \kappa(x, y)$ (`starCurvature_eq_llyCurvature`), unit- and $\sigma$-normalized discrete Ricci flow updates (`discreteFlowStep`, `discreteFlowIter`, `sigmaDiscreteFlowStep`, `sigmaDiscreteFlowIter`), exact step-size nonnegativity/positivity characterizations (`discreteFlowStep_nonneg_iff`, `sigmaDiscreteFlowStep_nonneg_iff`), and global positivity and volume preservation (`discreteFlowIter_pos_and_sum_eq_one`, `sigmaDiscreteFlowIter_pos_and_sum_eq_sigma`). |
| `GeneralCycleExamples.lean` | Section 6 | Directed $n$-cycle (`cycleDigraph n` for $n \ge 2$) with canonical bridges to `Digraph.cayley`, `Digraph.directedCycleTwo`, and `SimpleGraph.cycleGraph`, strong connectivity, looplessness, exact unit shortest-path metric $d(i, j) = (j + n - i) \bmod n$, diameter $n - 1$, shift invariance of lazy walks and curvatures, and stationarity of continuous and discrete $\sigma$-normalized Ricci flows under uniform weights (`cycleDigraph_isSigmaRicciFlowSolution_const`, `cycleDigraph_sigmaDiscreteFlowIter_const`). |
| `CycleExamples.lean` | Section 6 | Explicit $W_1$ distances, $\alpha$-Ricci curvatures, Lin–Lu–Yau curvatures, and stationary flows on the directed $2$-cycle (`cycleTwo_llyCurvature`), directed $3$-cycle across all uniform balancing regimes (`cycleThree_llyCurvature_cases`), and higher cycles $n \ge 4$ (`cycleFourPlus_llyCurvature`). |
| `VaryBetaCycle.lean` | Section 6 | Exact weight-independent $W_1$ distances, edge curvatures $(4/5, 6/5, 8/5)$, and the closed-form global $\sigma$-normalized Ricci flow solution `varyBetaFlow` for the non-uniform balancing $3$-cycle $\beta = (0.2, 0.4, 0.7)$ (`cycleThree_varyBeta_flow`). |
| `TriangleExamples.lean` | Section 6 | Four-edge non-symmetric directed triangle (`nonsymmetricTriangleDigraph`), exact pairwise distances, diameter $2$, general and uniform lazy distributions (`nonsymmetricTriangle_lazyProbDist_general`, `nonsymmetricTriangle_lazyProbDist_init`), Case 1–4 $W_1$ distances and $\alpha$-Ricci curvatures for all $\alpha \in [1/2, 1]$, Lin–Lu–Yau curvatures, $\sigma$-normalized average curvatures, initial ODE drift signs, and Case 3/Case 4 complementary balancing symmetry (`case3_case4_symmetry`). |
| `TriangleCounterexamples.lean` | Sections 3.1, 3.2, 4, 5.1, 6 | Formal counterexamples on finite strongly connected loopless digraphs verifying each statement and calculation discrepancy documented in `## Formalization Notes`. |

## Shared Mathematical Foundations

Paper-independent carriers and foundational results on finite directed graphs are formalized in
`PaperLib.Combinatorics.Digraph.Curvature.Transport` (building on
`Mathlib.Combinatorics.Digraph.Basic`, `TauCeti.Combinatorics.Digraph.ArrowWalk`,
`TauCeti.MeasureTheory.OptimalTransport.Finite.Duality`, and
`PaperLib.Combinatorics.Digraph.{Basic,Connectivity,Metric}`):

- `Digraph.IsDirectedMetric`, weighted directed path lengths and shortest-path distances
  (`Digraph.weightedPathLength`, `Digraph.weightedDist`), directed Lipschitz functions
  (`Digraph.DirectedLipschitz`), diameter (`Digraph.directedDiam`), and finite $1$-Wasserstein
  transport (`Digraph.directedWasserstein`) with Kantorovich–Rubinstein duality and joint convexity.
