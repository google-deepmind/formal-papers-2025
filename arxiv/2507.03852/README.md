# Network Behavioral-Feedback SIR Epidemic Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in **Martina Alutto, Leonardo Cianfanelli, Giacomo Como, and Fabio Fagnani**, *Network Behavioral-Feedback SIR Epidemic Model* (`arXiv:2507.03852v2`).

## Formalization Notes

The following statement discrepancies were noted in the LaTeX source (`Automatica_bf_final_sub.tex`) of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, and Fabio Fagnani, *Network Behavioral-Feedback SIR Epidemic Model* (`arXiv:2507.03852v2`). Both have been formalized with explicit counterexamples and amended statements in `Papers/arxiv_2507_03852/Transient.lean`.

### 1. Strict Monotonicity and Derivative Positivity in Theorem 4.1 (Theorem 2 in the manuscript)

- **Source location**: `arXiv:2507.03852v2`, Section 4, Theorem 4.1 (numbered Theorem 2 in the manuscript's continuous theorem numbering) and its proof (`Automatica_bf_final_sub.tex`).
- **Note**: Theorem 4.1 states that *"if $x_i g_i(x_i)$ is increasing and $f_j(y_j) y_j$ is increasing and concave for every $i, j = 1, \dots, n$ and $(x, y)$ in $\mathcal{S}$"*, then $\bar{y}(t) = \sum_{j=1}^n f_j(y_j(t)) y_j(t)$ is strictly decreasing on $[0, \infty)$ when $\dot{\bar{y}}(0) \le 0$ and strictly unimodal when $\dot{\bar{y}}(0) > 0$. In the proof, the authors differentiate $\dot{\bar{y}}$ a second time and deduce from monotonicity alone that
  $$f_j'(y_j(\tau)) y_j(\tau) + f_j(y_j(\tau)) > 0, \qquad g_j'(x_j(\tau)) x_j(\tau) + g_j(x_j(\tau)) > 0.$$
  Two issues arise:
  1. Even when $g : [0, 1] \to (0, \infty)$ is $C^\infty$ and $x \mapsto x g(x)$ is strictly increasing on $[0, 1]$, its derivative $g'(x) x + g(x)$ can vanish at an isolated inflection point in $(0, 1)$ (for instance, $g(x) = \frac{64}{27}(x^2 - \frac{9}{4}x + \frac{27}{16})$ satisfies $x g(x) = \frac{64}{27}(x - \frac{3}{4})^3 + 1$, which is strictly increasing on $[0, 1]$ with derivative $0$ at $x = 3/4$). Moreover, the paper assumes only $C^1$ regularity of $A$, so $\ddot{\bar{y}}$ need not exist.
  2. If *"increasing"* is interpreted as non-strictly increasing (`MonotoneOn`), part (i) fails: when $n = 1$, $\gamma = 1$, $f_1(y) = 1$, and $g_1(x) = 4 - 4x$ on $[0, 1/2]$ and $1/x$ on $(1/2, 1]$ ($C^1$ and strictly positive on $[0, 1]$, with $x g_1(x) = \min(1 - (2x - 1)^2, 1)$ non-decreasing on $[0, 1]$), the feasible initial state $(x(0), y(0)) = (3/4, 1/4)$ satisfies $\dot{\bar{y}}(0) = 0 \le 0$ while $\bar{y}(t) = 1/4$ is constant on $[0, 1/2]$, so $\bar{y}$ is not strictly decreasing on $[0, \infty)$. Likewise, dropping monotonicity of $x g_i(x)$ allows $\dot{\bar{y}}(0) < 0$ followed by $\dot{\bar{y}}(1/2) > 0$.
- **Lean witnesses**:
  - `Papers.arxiv_2507_03852.theoBary_zero_deriv_smooth_witness` (`Papers/arxiv_2507_03852/Transient.lean`): constructs a $C^\infty$ positive $g$ on $[0, 1]$ with `StrictMonoOn (fun x ↦ x * g x) (Icc 0 1)` whose derivative vanishes at $3/4$.
  - `Papers.arxiv_2507_03852.theoBary_monotoneOn_counterexample` (`Papers/arxiv_2507_03852/Transient.lean`): constructs a $C^1$ positive single-node system with `MonotoneOn` $x g_1(x)$ and $\dot{\bar{y}}(0) = 0$ where $\bar{y}(t) = 1/4$ on $[0, 1/2]$ and `¬ StrictAntiOn ybar (Ici 0)`.
  - `Papers.arxiv_2507_03852.theoBary_strictMono_sharpness` (`Papers/arxiv_2507_03852/Transient.lean`): constructs a $C^\infty$ positive single-node system where $x g_1(x)$ is not monotone and $\bar{y}$ decreases initially ($\dot{\bar{y}}(0) < 0$) before increasing ($\dot{\bar{y}}(1/2) > 0$).
- **Amended statements**: `Papers.arxiv_2507_03852.nbf_aggInfected_strictAntiOn_of_deriv_nonpos` and `Papers.arxiv_2507_03852.nbf_aggInfected_unimodal_of_deriv_pos` (`Papers/arxiv_2507_03852/Transient.lean`) assume `ContDiffOn ℝ 1`, `StrictMonoOn` of $x \mapsto x g_i(x)$ and $y \mapsto y f_j(y)$, and `ConcaveOn` of $y \mapsto y f_j(y)$ on $[0, 1]$ (requiring neither $C^2$ regularity nor $g_j' x_j + g_j > 0$), establishing unimodality via a first-order concave tangent-line comparison.

### 2. Monotonicity of the Five-Node Rank-1 Trajectory in Example 5

- **Source location**: `arXiv:2507.03852v2`, Section 4, Example 5 and Figure 2 (`Automatica_bf_final_sub.tex`).
- **Note**: Example 5 considers the $n = 5$ NBF-SIR model with rank-1 interaction matrix $A(x, y) = 0.8(\mathbf{1} - x) y^{\mathsf{T}}$ and recovery rate $\gamma = 1$, stating that *"as illustrated in the figure, the aggregate infection curve exhibits a multimodal behavior"*. Here $g_i(x_i) = \frac{4}{5}(1 - x_i)$, $f_j(y_j) = y_j$, and $\bar{y}(t) = \sum_{j=1}^5 y_j(t)^2$. Differentiating along any solution in $\mathcal{S}$ gives
  $$\dot{\bar{y}}(t) = \left(\frac{8}{5} \sum_{j=1}^5 y_j(t) x_j(t)(1 - x_j(t)) - 2\right) \bar{y}(t).$$
  Because every feasible state $(x, y) \in \mathcal{S}$ satisfies $0 \le x_j \le 1$ and $0 \le y_j \le 1 - x_j$, each summand satisfies $y_j x_j(1 - x_j) \le x_j(1 - x_j)^2 \le \frac{4}{27}$, so $\sum_{j=1}^5 y_j x_j(1 - x_j) \le \frac{20}{27}$ and hence
  $$\dot{\bar{y}}(t) \le \left(\frac{8}{5} \cdot \frac{20}{27} - 2\right) \bar{y}(t) = -\frac{22}{27}\,\bar{y}(t) \le 0$$
  for all $t \ge 0$ and **every** initial condition $(x(0), y(0)) \in \mathcal{S}$. Consequently, for every initial condition in $\mathcal{S}$ with $y(0) \neq \mathbf{0}$, $\bar{y}(t)$ is strictly decreasing on $[0, \infty)$ (and hence unimodal with its unique maximum at $t = 0$). Increasing the interaction scale factor from $0.8$ to $8$, i.e., $A(x, y) = 8(\mathbf{1} - x) y^{\mathsf{T}}$ with $\gamma = 1$, yields genuine non-unimodal rank-1 trajectories.
- **Lean witness and repaired construction**:
  - `Papers.arxiv_2507_03852.ex_no_uni_disproof` (`Papers/arxiv_2507_03852/Transient.lean`): proves that for $n = 5$, $\gamma = 1$, and $A(x, y) = \frac{4}{5}(\mathbf{1} - x) y^{\mathsf{T}}$, every $z_0 \in \mathcal{S}$ satisfies $\dot{\bar{y}}(t) \le -\frac{22}{27}\bar{y}(t) \le 0$ for all $t \ge 0$, and `StrictAntiOn ybar (Ici 0)` whenever $z_0.2 \neq \mathbf{0}$.
  - `Papers.arxiv_2507_03852.ex_no_uni_repaired_multimodal` (`Papers/arxiv_2507_03852/Transient.lean`): proves that for $n = 5$, $\gamma = 1$, and $A(x, y) = 8(\mathbf{1} - x) y^{\mathsf{T}}$ with symmetric initial state $x_i(0) = 827/1000$, $y_i(0) = 173/1000$, $\bar{y}$ decreases initially ($\dot{\bar{y}}(0) < 0$), later increases ($\dot{\bar{y}}(1/20) > 0$), converges to $0$ as $t \to +\infty$, and is not unimodal.

## Source & Attribution

- **Title**: *Network Behavioral-Feedback SIR Epidemic Model*
- **Author(s)**: Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani
- **Copyright**: Copyright © 2025 Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03852 (`arXiv:2507.03852v2`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions.

- **Formalized analytical content**:
  - **Model formulation and qualitative properties (Section 2, Appendix A)**: state-space regions `[0, 1]^n`, `[0, 1]^{2n}`, feasible invariant set $\mathcal{S} = \{(x, y) \in [0, 1]^{2n} : x + y \le \mathbf{1}\}$, disease-free equilibrium manifold $\mathcal{S}^* = \{(x^*, \mathbf{0}) : x^* \in [0, 1]^n\}$, diagonal scaling $[x]M$, autonomous NBF-SIR vector field, local rank-one interaction matrices $A_{ij}(x,y) = g_i(x_i) f_j(y_j)$ and behavioral-feedback matrices $A_{ij}(x,y) = g_i(x_i) / (1 + \alpha y_j)$ (Example 1), global forward existence, uniqueness, $C^1$ regularity, forward invariance of $\mathcal{S}$, monotonicity and exponential integral representation of $x_i(t)$, positivity preservation of $x_i(t)$ and $y_i(t)$, exact characterization of $\mathcal{S}^*$, and asymptotic convergence $(x(t), y(t)) \to (x^*, \mathbf{0})$ with $\mathbf{0} \le x^* \le x(0)$ (Proposition 1).
  - **Equilibrium stability and stability regions (Section 3)**: block Jacobian $J(x^*, \mathbf{0})$, characteristic polynomial factorization, Fréchet differentiability at $(x^*, \mathbf{0})$, spectral threshold instability when $\lambda_{\max}([x^*]A(x^*, \mathbf{0})) > \gamma$ and nonlinear Lyapunov stability on $\mathcal{S}$ when $\lambda_{\max}([x^*]A(x^*, \mathbf{0})) < \gamma$ (Theorem 3.1, numbered Theorem 1 in the manuscript), monotonicity of the stability region under $A_{ij} + x_i \partial A_{ij} / \partial x_i \ge 0$ and $\partial A_{ij} / \partial x_k \ge 0$ for $k \ne i$ (Proposition 2), nonemptiness and boundary localization of the susceptible-maximizing equilibrium set $\mathcal{X} \subseteq \partial \mathcal{S}^{**}$, invariance of $\mathcal{S}^{**}$ and $\mathcal{X}$ under modifications of $A$ preserving $A(x, \mathbf{0})$, and complete analytical characterizations of the two-node matrix families and feedback models (Examples 2–4).
  - **Transient rank-one dynamics (Section 4)**: weighted aggregate infection curve $\bar{y}(t) = \sum_{j=1}^n f_j(y_j(t)) y_j(t)$, force of infection $h_{ij}(x_i, y_j)$, Perron-root trace identity and left eigenvector $f(y)$ for local rank-one matrices, strict decrease for $\dot{\bar y}(0) \le 0$ and unimodality with a unique peak $\hat{t} > 0$ for $\dot{\bar y}(0) > 0$ under $C^1$ regularity, strict monotonicity, and concavity of $y_j f_j(y_j)$ (Theorem 4.1, numbered Theorem 2 in the manuscript), verification of all hypotheses for behavioral-feedback and constant positive rank-one models, sharpness counterexamples, and domain-wide analysis of the five-node rank-one example (Example 5).
- **Numerical figures outside formal theorem scope**:
  - Numerical MATLAB plots in Figure 1 and Figure 2 of `Automatica_bf_final_sub.tex` (the underlying analytical geometry and trajectory behavior of those examples are formalized rigorously in `Stability.lean` and `Transient.lean`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.03852v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2507_03852.lean` | Re-exports all four modules below |
| §2 Model definition (Example 1, Proposition 1) & Appendix A | `Papers/arxiv_2507_03852/Model.lean` | `unitBox`, `unitCube`, `feasibleSet`, `equilibriaSet`, `scaledMatrix`, `nbfField`, `localRankOneMatrix`, `feedbackMatrix`, `nbf_existsUnique_globalForwardODESol`, `nbfSolution`, `nbf_x_antitoneOn`, `nbf_x_eq_mul_exp_neg_integral`, `nbf_x_pos_iff`, `nbf_y_pos_of_pos`, `nbf_equilibria_iff`, `nbf_exists_tendsto_equilibrium`, `nbf_feedback_finTwo_sanity` |
| §3 Stability of the equilibrium points (Theorem 3.1 / Theorem 1, Proposition 2) | `Papers/arxiv_2507_03852/Stability.lean` | `jacobianEq`, `jacobianEq_charpoly`, `hasFDerivAt_nbfField_equilibrium`, `nbf_unstable_of_perronRoot_gt`, `nbf_stable_of_perronRoot_lt`, `partialX`, `stability_monotone_of_partialX_nonneg`, `stabilityRegion`, `stabilityBox`, `maxSusceptibleSet`, `maxSusceptibleSet_subset_frontier_stabilityBox`, `image_maxSusceptibleSet_subset_frontier_stabilityRegion`, `stabilityRegion_congr_zero`, `maxSusceptibleSet_congr_zero` |
| §3 Stability region examples (Examples 2–4) | `Papers/arxiv_2507_03852/Examples.lean` | `perronRoot_vecMulVec`, `exA_perronRoot_eq`, `exA_homogeneous`, `exA_asymmetric_rankOne`, `exA_convex_of_det_pos`, `exA_compl_convex_of_det_neg`, `exA_fig1c_convex`, `exA_fig1d_compl_convex`, `exBMatrix`, `exB_perronRoot_eq`, `exB_stabilityBox_convex`, `exB_finTwo_maxSusceptibleSet`, `exCMatrix`, `exC_perronRoot_eq`, `exC_compl_stabilityBox_convex`, `exC_finTwo_maxSusceptibleSet` |
| §4 Transient behavior of the NBF-SIR model (Theorem 4.1 / Theorem 2, Example 5) | `Papers/arxiv_2507_03852/Transient.lean` | `aggInfected`, `forceOfInfection`, `localRankOne_perronRoot`, `localRankOne_leftEigenvector`, `derivWithin_aggInfected`, `aggInfected_lt_of_derivWithin_nonpos`, `nbf_aggInfected_strictAntiOn_of_deriv_nonpos`, `nbf_aggInfected_unimodal_of_deriv_pos`, `nbf_aggInfected_tendsto_zero`, `feedbackMatrix_satisfies_theoBary`, `constRankOne_satisfies_theoBary`, `theoBary_monotoneOn_counterexample`, `theoBary_zero_deriv_smooth_witness`, `theoBary_strictMono_sharpness`, `ex_no_uni_disproof`, `ex_no_uni_repaired_multimodal` |

See `## Formalization Notes` for two statement discrepancies noted during formalization of `arXiv:2507.03852v2`.
