# Formalization of `arXiv:2504.17102v1` — *Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems*
- **Authors**: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang
- **Formalized Version**: `arXiv:2504.17102v1` ([`https://arxiv.org/abs/2504.17102`](https://arxiv.org/abs/2504.17102), the source archive)

Every statement discrepancy documented below pertains to compiled LaTeX source in `arXiv:2504.17102v1` and is accompanied by a compiled Lean 4 counterexample on genuine Euclidean and neural-network carriers satisfying all remaining standing and local assumptions, alongside the sharp amended theorem proved under standard Lean axioms. Non-breaking typographical notes are listed separately in [Minor Notation & Typographical Notes](#minor-notation--typographical-notes).

---

### Discrepancy 1 — Openness and Connectedness of $\mathcal{X}$ in the Smooth Jacobian Criterion

1. **Source location (`arXiv:2504.17102v1`)**: `sections/notations.tex`, Section 2, Theorem 1 (lines 25–31, summarizing Tran, Rüffer, and Kellett 2018):
   $$\eta I \le \Theta(x)^\top \Theta(x) \preceq \rho I, \qquad F(x)^\top F(x) - I \preceq -\mu I, \qquad F(x) = \Theta(f(x)) \frac{\partial f}{\partial x}(x) \Theta^{-1}(x).$$
2. **Statement discrepancy & counterexample**:
   - In summarizing the smooth Riemannian contraction criterion of Tran, Rüffer, and Kellett (2018), Theorem 1 states that the system $x_{k+1} = f(x_k)$ is contracting in $\mathcal{X}$ whenever $f$ is continuously differentiable and the matrix inequalities hold on $\mathcal{X}$, omitting the openness and connectedness hypotheses on the forward-invariant domain $\mathcal{X} \subseteq \mathbb{R}^n$ that are later stated explicitly in Section 3 for the non-smooth contraction criterion.
   - Without connectedness of $\mathcal{X}$, a smooth bistable system can be locally constant around distinct equilibria in separate connected components of an open, bounded, forward-invariant set $\mathcal{X}$. Specifically, on $\mathbb{R}^1$ with $\mathcal{X} = (-3, -1) \cup (1, 3)$, a smooth $C^\infty$ map $f : \mathbb{R}^1 \to \mathbb{R}^1$ satisfying $f(x) = -2$ for $x \le -1$ and $f(x) = 2$ for $x \ge 1$ maps $\mathcal{X}$ into $\mathcal{X}$ and has $\frac{\partial f}{\partial x}(x) = 0$ throughout $\mathcal{X}$. Taking $\Theta(x) = I_1$, $\mu = \frac{1}{2}$, $\eta = \frac{1}{2}$, and $\rho = 2$ satisfies every matrix inequality of Theorem 1 on $\mathcal{X}$, yet $-2 \in \mathcal{X}$ and $2 \in \mathcal{X}$ are two distinct fixed points of $f$, so $f$ cannot be contracting on $\mathcal{X}$ with respect to any metric.
3. **Compiled Lean counterexample** ([`JacobianCriterion.lean`](Papers/arxiv_2504_17102/JacobianCriterion.lean)):
   - `Papers.arxiv_2504_17102.exists_disconnected_counterexample_jacobianMatrixInequality`
4. **Repaired Lean theorem** ([`JacobianCriterion.lean`](Papers/arxiv_2504_17102/JacobianCriterion.lean)):
   - `Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality` (restoring `IsOpen 𝒳`, `IsPreconnected 𝒳`, `Set.MapsTo f 𝒳 𝒳`, and `ContDiffOn ℝ 1 f 𝒳`, and requiring no continuity or measurability assumption on $\Theta$).

---

### Discrepancy 2 — Candidate-Lyapunov Bounds in the Sublevel Invariance and Attraction Criterion

1. **Source location (`arXiv:2504.17102v1`)**: `sections/method.tex`, Section 4.1, Theorem 3 (lines 7–13, summarizing Yang et al. 2024):
   $$(-F(x) \ge 0 \land f(x) \in \mathcal{B}) \lor (V(x) \ge \rho), \qquad F(x) := V(f(x)) - (1 - \kappa) V(x), \quad \kappa > 0.$$
2. **Statement discrepancy & counterexamples**:
   - In summarizing Yang et al. (2024), Theorem 3 states for arbitrary $V$, $\mathcal{B}$, $\rho$, and $\kappa > 0$ that satisfaction of its Lyapunov disjunction for all $x \in \mathcal{B}$ implies Lyapunov stability and certifies $\mathcal{X} := \{x : V(x) < \rho\} \cap \mathcal{B}$ as both a forward-invariant set and an exponential region of attraction, leaving implicit the candidate-Lyapunov hypotheses on $(V, \mathcal{B}, \rho)$ assumed in Yang et al. (2024): positivity of the level threshold $\rho > 0$, interior containment of the equilibrium $x^* \in \mathrm{int}(\mathcal{B})$, and positive-definite quadratic sandwich bounds $c_1 \|x - x^*\|^2 \le V(x) \le c_2 \|x - x^*\|^2$ ($c_1, c_2 > 0$) on $\mathcal{B}$.
   - If $V$ is permitted to take negative values on $\mathcal{B}$ — for instance on $\mathbb{R}^1$ with $\mathcal{B} = [-2, 2]$, $V(x) = x$, $f(x) = -x$, $\kappa = 2 > 0$, and $\rho = 1 > 0$ — then $-F(x) = 0 \ge 0$ and $f(x) \in \mathcal{B}$ hold for all $x \in \mathcal{B}$, yet $\mathcal{X} = [-2, 1)$ is not forward invariant since $f(-2) = 2 \notin \mathcal{X}$.
   - Even when $0 \in \mathrm{int}(\mathcal{B})$, $V(x) \ge 0$ everywhere with $V(0) = 0$, $\rho = 1 > 0$, and $0 < \kappa = \frac{3}{4} < 1$, if $V$ is merely positive semidefinite rather than radially lower-bounded — for instance on $\mathbb{R}^2$ with $\mathcal{B} = [-2, 2]^2$, $V(x_1, x_2) = x_1^2$, and $f(x_1, x_2) = (\frac{1}{2} x_1, x_2)$ — then Theorem 3's Lyapunov disjunction holds for all $x \in \mathcal{B}$ and $\mathcal{X} = (-1, 1) \times [-2, 2]$ is forward invariant, yet trajectories starting at $(0, 1) \in \mathcal{X}$ remain constant at $(0, 1)$ and do not converge to $0$.
3. **Compiled Lean counterexamples** ([`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean)):
   - `Papers.arxiv_2504_17102.exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov`
   - `Papers.arxiv_2504_17102.exists_not_attracting_of_semidefinite_lyapunov`
4. **Repaired Lean theorems** ([`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean)):
   - `Papers.arxiv_2504_17102.mapsTo_certifiedSublevel_of_lyapunovBoxCondition` (forward invariance of $\mathcal{X}$ requiring only $0 < \kappa$, $0 < \rho_V$, and $0 \le V(x)$ on $\mathcal{B}$)
   - `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition` (equilibrium fixed point, forward invariance, Lyapunov stability, and exponential attraction under quadratic candidate-Lyapunov sandwich bounds around $x^* \in \mathrm{int}(\mathcal{B})$).

---

### Discrepancy 3 — Parameter Overloading of $\rho$ and Domain Regularity Hypotheses in the Verification Theorem

1. **Source location (`arXiv:2504.17102v1`)**: `sections/method.tex`, Section 4.2, Theorem 4 (lines 22–35; and carried into Theorem 5 in Section 4.3, lines 50–55):
   $$G(x, \delta) := (f(x) - f(x + \delta))^\top M(f(x)) (f(x) - f(x + \delta)) - \rho^2 \delta^\top M(x) \delta,$$
   $$(-G(x, \delta) \ge 0) \lor (x + \delta \notin \mathcal{B}) \lor (V(x) \ge \rho) \lor (V(x + \delta) \ge \rho).$$
2. **Statement discrepancy & counterexamples**:
   - First, Theorem 4 uses a single symbol $\rho$ for both the Lyapunov sublevel threshold in $\mathcal{X} = \{x : V(x) < \rho\} \cap \mathcal{B}$ (which in Section 5 Table 1 takes values such as $\rho = 10.0$ and $\rho = 580$) and the contraction factor in $G(x, \delta)$ and $\rho' \in (\rho, 1)$ (likewise carried into $G(x, \delta)$ inside $L_{\mathrm{violate}}$ in Theorem 5, Section 4.3, line 53). Whenever the sublevel threshold satisfies $\rho \ge 1$, the target rate interval $(\rho, 1)$ is empty, and Theorem 4's verification disjunction only bounds the local metric Lipschitz constant by $\rho \ge 1$ rather than $< 1$. On $\mathbb{R}^1$ with $\mathcal{B} = [-2, 2]$, quadratic Lyapunov function $V(x) = x^2$, $\rho = 2$, $\kappa = \frac{7}{16}$, $\varepsilon = \frac{1}{4}$, ReLU network closed-loop dynamics $f$ of slope $\frac{3}{2}$ on $[\frac{1}{2}, \frac{3}{4}]$ and $|f(x)| \le \frac{3}{4}|x|$ everywhere, and identity Gram metric $M(x) = I_1$, both Theorem 3's Lyapunov condition and Theorem 4's verification disjunction hold on the open convex forward-invariant sublevel set $\mathcal{X} = (-\sqrt{2}, \sqrt{2})$, yet $(\rho, 1) = \emptyset$ and $f$ fails to be a contraction in the induced Riemannian metric $d(x, y) = |x - y|$ for every rate $\rho' \in (0, 1)$.
   - Second, the proof of Theorem 4 invokes Theorem 2 (Section 3), which additionally requires openness and preconnectedness of $\mathcal{X}$, continuity of $f$ on $\mathcal{X}$, and uniform continuity and uniform positive definiteness $\mu I \preceq M(x)$ ($\mu > 0$) of $M$ on $\mathcal{X}$. Even after separating $\rho_V = \frac{1}{4} > 0$ from $\rho = \frac{1}{2} \in (0, 1)$, a smooth double-well function $V(x) = (x^2 - 4)^2$ on $\mathcal{B} = [-3, 3]$ with $\varepsilon = \frac{1}{2}$ produces a disconnected open forward-invariant sublevel set $\mathcal{X}$ whose components are separated by more than $\varepsilon$, allowing a smooth bistable map $f$ to satisfy both the Lyapunov condition and Theorem 4's verification disjunction while admitting two distinct fixed points in $\mathcal{X}$.
3. **Compiled Lean counterexamples** ([`ContractionVerification.lean`](Papers/arxiv_2504_17102/ContractionVerification.lean)):
   - `Papers.arxiv_2504_17102.exists_conflated_rho_counterexample_contractionBoxCondition`
   - `Papers.arxiv_2504_17102.exists_disconnected_sublevel_counterexample_contractionBoxCondition`
4. **Repaired Lean theorems** ([`ContractionVerification.lean`](Papers/arxiv_2504_17102/ContractionVerification.lean), [`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean)):
   - `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition` (certifying contraction at the sharp rate $\rho \in (0, 1)$ itself once $\rho_V$ and $\rho$ are separated and Theorem 2's regularity and connectedness hypotheses hold)
   - `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition_of_mem_Ioo` (certifying contraction at every $\rho' \in (\rho, 1)$)
   - `Papers.arxiv_2504_17102.isContractionMetric_gramMetric_annMatrix_relu` (discharging openness, convexity, preconnectedness, forward invariance, and uniform continuity automatically for convex sublevels $\{x : V(x) < \rho_V\} \subseteq \mathrm{int}(\mathcal{B})$ and ReLU neural Gram metrics)
   - `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_sublevel` and `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_box` (exact equivalence of Theorem 4's verification disjunction with $L_{\mathrm{violate}} \le 0$ in Theorem 5, Section 4.3, with separated $\rho_V$ and $\rho$).

---

### Minor Notation & Typographical Notes

These minor typographical conventions in `arXiv:2504.17102v1` require no additional hypotheses beyond standard mathematical definitions:

- **Metric separation axiom** (`sections/notations.tex`, line 5): lists reflexivity $d(x, x) = 0$, symmetry, and the triangle inequality when introducing metrics, whereas Section 3 (`sections/main_theory.tex`, line 54) cites Lee (2018, *Introduction to Riemannian Manifolds*) for the metric property of $d(x, y) = \inf_{\gamma \in \Gamma_{x,y}} L(\gamma)$, which includes point separation $d(x, y) = 0 \implies x = y$ (preventing the trivial pseudometric $d \equiv 0$). `Papers.arxiv_2504_17102.IsMetric` includes point separation, and `Papers.arxiv_2504_17102.isMetric_riemannianDist` proves full metric-space separation from $\mu I \preceq M(x)$ ($\mu > 0$).
- **Infinity-norm ball center notation** (`sections/notations.tex`, line 5): writes $B(0; \varepsilon) = \{y : \|y - x\|_\infty \le \varepsilon\}$ on the left-hand side when defining $B(x; \varepsilon)$; formalized around $x$ as `Papers.arxiv_2504_17102.infBall x ε`.
- **Domain and ball symbols in Section 4.2** (`sections/method.tex`, lines 20, 31, and 35): line 20 refers to Section 4 instead of Section 3, line 31 writes $\mathcal{S}$ for $\mathcal{X}$, and line 35 writes $y \in B(0; \varepsilon) \cap \mathcal{X}$ for $y \in B(x; \varepsilon) \cap \mathcal{X}$.
- **Positive dimension in continuous-curve approximation** (`sections/main_theory.tex`, Lemma 1, lines 25–27): on a nondegenerate interval $a < b$, piecewise regularity $\|\gamma_s'(t)\| \neq 0$ requires ambient dimension $n \ge 1$ (`[NeZero n]` in `Papers.arxiv_2504_17102.exists_admissibleCurve_approx_of_continuousOn`), whereas `Papers.arxiv_2504_17102.nonempty_admissibleCurveBetween` and `Papers.arxiv_2504_17102.isContractionMetric_riemannianDist` hold unconditionally for all $n \in \mathbb{N}$ via degenerate $[0, 0]$ curves when $x = y$.

## Source & Attribution

- **Title**: *Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems*
- **Authors**: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang
- **Copyright**: Copyright © 2025 Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2504.17102 (`arXiv:2504.17102v1`, the source archive)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in [`Papers/arxiv_2504_17102.lean`](Papers/arxiv_2504_17102/) and `Papers/arxiv_2504_17102/*.lean`, together with this `README.md`, constitute an AI-generated Lean 4 formalization adapted from `arXiv:2504.17102v1` (translating the mathematical definitions, theorems, remarks, and proofs into Lean 4 and supplying formal counterexamples and repaired statements in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

- **Theoretical coverage (Sections 2–4)**: Covers all definitions, lemmas, theorems, and mathematical remarks in the compiled LaTeX source (`sections/notations.tex`, `sections/main_theory.tex`, and `sections/method.tex`) on Euclidean spaces `EuclideanSpace ℝ (Fin n)`, real matrices `Matrix (Fin n) (Fin n) ℝ`, piecewise-regular $C^1$ curves, and feedforward artificial neural networks (`NeuralNetwork.ANN` with `NeuralNetwork.relu` activation).
- **Computational & empirical boundary (Sections 4.3 & 5)**: All four explicit-Euler discrete-time benchmark systems of Section 5 (`sections/experiments.tex`) are formalized on `EuclideanSpace ℝ (Fin 2)`, together with complete symbolic certifications of both the nonlinear cubic polynomial Euler system and the non-smooth ReLU `NeuralNetwork.ANN`-controlled inverted pendulum with a state-dependent ReLU `NeuralNetwork.ANN` Gram contraction metric. The heuristic projected-gradient-descent counterexample training loop (Algorithm 1 in Section 4.3) and the large-scale pretrained network weight checkpoints and GPU $\alpha,\!\beta$-CROWN numerical branch-and-bound runs summarized in Table 1 and Figure 1 of Section 5 are empirical computational experiments and are not re-executed inside Lean.

---

## Module Overview

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2504_17102.lean`](Papers/arxiv_2504_17102/) | 128 | Paper umbrella re-exporting all seven submodules |
| [`Defs.lean`](Papers/arxiv_2504_17102/Defs.lean) | 1,053 | Closed-loop discrete-time systems, trajectories, positive (semi)definite quadratic forms and matrix-induced norms, $\ell_\infty$ closed balls, metrics, contraction, geometric trajectory convergence, and Euclidean Lipschitz contraction |
| [`JacobianCriterion.lean`](Papers/arxiv_2504_17102/JacobianCriterion.lean) | 941 | Fréchet Jacobian matrices, scaled Jacobians $F(x) = \Theta(f(x)) \frac{\partial f}{\partial x}(x) \Theta(x)^{-1}$, the smooth matrix-inequality contraction criterion on open connected domains (Theorem 1), and a smooth bistable counterexample on a disconnected domain |
| [`AdmissibleCurves.lean`](Papers/arxiv_2504_17102/AdmissibleCurves.lean) | 1,325 | Piecewise-regular $C^1$ admissible curves $\Gamma_{a,b}$, reversal/shift/concatenation, polygonal curve interpolation, zero-step vertex-chain compression, endpoint curve spaces $\Gamma_{x,y}$, uniform curve approximation (Section 3, Lemma 1), and nonemptiness on open preconnected domains |
| [`NonsmoothContraction.lean`](Papers/arxiv_2504_17102/NonsmoothContraction.lean) | 998 | Riemannian arc length $L(\gamma)$, geodesic distance $d(x, y) = \inf_{\gamma \in \Gamma_{x,y}} L(\gamma)$, metric-space axioms, Euclidean sandwich bounds, and the main derivative-free non-smooth contraction theorem (Theorem 2) |
| [`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean) | 809 | Lyapunov box-disjunction invariance and exponential attraction (Theorem 3), signed and positive-semidefinite sharpness counterexamples, contraction margin $G(x, \delta)$ (Theorem 4), violation-loss equivalence (Theorem 5), and ReLU `NeuralNetwork.ANN` Gram metrics $M(x) = \mu I + R(x)^\top R(x)$ (Section 4.3) |
| [`ContractionVerification.lean`](Papers/arxiv_2504_17102/ContractionVerification.lean) | 902 | Formal box-and-ball contraction verification certificates (Theorem 4), parameter-separation ReLU and disconnected-sublevel counterexamples, and convex-domain bi-Lipschitz distance and Euclidean trajectory bounds |
| [`Benchmarks.lean`](Papers/arxiv_2504_17102/Benchmarks.lean) | 1,355 | Explicit-Euler discretizations of the Van der Pol, cubic polynomial, two-machine power, and inverted-pendulum systems (Section 5), plus end-to-end symbolic Lyapunov and Riemannian contraction certificates on the cubic polynomial system and the non-smooth ReLU `ANN`-controlled inverted pendulum |

---

## Source-to-Lean Correspondence

| Compiled Source (`arXiv:2504.17102v1`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| `sections/notations.tex` (Section 2, System Equation (1), lines 1–5) | Closed-loop dynamics $x_{k+1} = g(x_k, \pi(x_k)) = f(x_k)$, trajectories $\phi(k, x_0)$, matrix norms $\|x\|_P$, $\ell_\infty$ balls $B(x; \varepsilon)$ | [`Defs.lean`](Papers/arxiv_2504_17102/Defs.lean): `Papers.arxiv_2504_17102.closedLoop`, `Papers.arxiv_2504_17102.trajectory`, `Papers.arxiv_2504_17102.quadForm`, `Papers.arxiv_2504_17102.matrixNorm`, `Papers.arxiv_2504_17102.infBall` |
| `sections/notations.tex` (Section 2, Definition 1, lines 10–22) | Contraction metrics $d(f(x), f(y)) \le \rho d(x, y)$, asymptotic trajectory convergence, Euclidean Lipschitz case | [`Defs.lean`](Papers/arxiv_2504_17102/Defs.lean): `Papers.arxiv_2504_17102.IsMetric`, `Papers.arxiv_2504_17102.IsContractionMetric`, `Papers.arxiv_2504_17102.IsContractionMetric.tendsto_dist_trajectory_zero`, `Papers.arxiv_2504_17102.IsContractingOn`, `Papers.arxiv_2504_17102.isContractionMetric_euclideanSubDist_of_lipschitz` |
| `sections/notations.tex` (Section 2, Theorem 1, lines 25–31) | Smooth Jacobian matrix-inequality criterion $\eta I \preceq \Theta^\top \Theta \preceq \rho I$, $F^\top F - I \preceq -\mu I$ | [`JacobianCriterion.lean`](Papers/arxiv_2504_17102/JacobianCriterion.lean): `Papers.arxiv_2504_17102.jacobianMatrix`, `Papers.arxiv_2504_17102.scaledJacobian`, `Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality` |
| `sections/main_theory.tex` (Section 3, Theorem 2, lines 4–23 & 54–88) | Non-smooth contraction under $\varepsilon$-local metric contraction and uniform continuity of $M$ | [`NonsmoothContraction.lean`](Papers/arxiv_2504_17102/NonsmoothContraction.lean): `Papers.arxiv_2504_17102.curveLength`, `Papers.arxiv_2504_17102.riemannianDist`, `Papers.arxiv_2504_17102.isMetric_riemannianDist`, `Papers.arxiv_2504_17102.isContractionMetric_riemannianDist`, `Papers.arxiv_2504_17102.isContractingOn_of_localMetricContraction` |
| `sections/main_theory.tex` (Section 3, Lemma 1, lines 25–50) | Uniform $\varepsilon$-approximation of continuous curves in open $\mathcal{X} \subseteq \mathbb{R}^n$ by piecewise-regular curves | [`AdmissibleCurves.lean`](Papers/arxiv_2504_17102/AdmissibleCurves.lean): `Papers.arxiv_2504_17102.IsAdmissibleCurveOn`, `Papers.arxiv_2504_17102.AdmissibleCurveBetween`, `Papers.arxiv_2504_17102.exists_admissibleCurve_approx_of_continuousOn`, `Papers.arxiv_2504_17102.nonempty_admissibleCurveBetween` |
| `sections/method.tex` (Section 4.1, Theorem 3, lines 7–13) | Box-disjunction Lyapunov certificate for forward invariance and exponential attraction of $\mathcal{X} = \{V < \rho_V\} \cap \mathcal{B}$ | [`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean): `Papers.arxiv_2504_17102.lyapunovDiff`, `Papers.arxiv_2504_17102.lyapunovBoxCondition`, `Papers.arxiv_2504_17102.certifiedSublevel`, `Papers.arxiv_2504_17102.mapsTo_certifiedSublevel_of_lyapunovBoxCondition`, `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition` |
| `sections/method.tex` (Section 4.2, Theorem 4, lines 22–35) | Derivative-free box-and-ball contraction verification condition on $\mathcal{B} \times B(0; \varepsilon)$ | [`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean), [`ContractionVerification.lean`](Papers/arxiv_2504_17102/ContractionVerification.lean): `Papers.arxiv_2504_17102.contractionMargin`, `Papers.arxiv_2504_17102.contractionBoxCondition`, `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition`, `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition_of_mem_Ioo`, `Papers.arxiv_2504_17102.isContractionMetric_gramMetric_annMatrix_relu` |
| `sections/method.tex` (Section 4.3, Gram Metric Parametrization & Theorem 5, lines 46–55) | Gram metric parametrization $M(x) = \mu I + R(x)^\top R(x)$ and equivalence with $L_{\mathrm{violate}} \le 0$ | [`LyapunovVerification.lean`](Papers/arxiv_2504_17102/LyapunovVerification.lean): `Papers.arxiv_2504_17102.gramMetric`, `Papers.arxiv_2504_17102.annMatrix`, `Papers.arxiv_2504_17102.uniformContinuousOn_gramMetric_annMatrix_relu`, `Papers.arxiv_2504_17102.violationLoss`, `Papers.arxiv_2504_17102.violationLoss_nonpos_iff`, `Papers.arxiv_2504_17102.contractionBoxCondition_iff_violationLoss_on_sublevel` |
| `sections/method.tex` (Section 4.3, Remark, lines 92–93) | Bi-Lipschitz Euclidean bounds $\sqrt{\mu}\|x - y\| \le d(x, y) \le \sqrt{\eta}\|x - y\|$ and $\sqrt{\eta / \mu}$ trajectory bounds on convex $\mathcal{X}$ | [`ContractionVerification.lean`](Papers/arxiv_2504_17102/ContractionVerification.lean): `Papers.arxiv_2504_17102.riemannianDist_biLipschitz_of_convex`, `Papers.arxiv_2504_17102.norm_trajectory_sub_le_prev_of_convex`, `Papers.arxiv_2504_17102.norm_trajectory_sub_le_pow_of_convex` |
| `sections/experiments.tex` (Sections 5.1–5.2) | Explicit-Euler Van der Pol, cubic polynomial, two-machine power, and ReLU neural-network-controlled inverted pendulum systems | [`Benchmarks.lean`](Papers/arxiv_2504_17102/Benchmarks.lean): `Papers.arxiv_2504_17102.vanDerPolEuler`, `Papers.arxiv_2504_17102.polynomialSystemEuler`, `Papers.arxiv_2504_17102.twoMachinePowerEuler`, `Papers.arxiv_2504_17102.invertedPendulumEuler`, `Papers.arxiv_2504_17102.isContractionMetric_polynomialSystemEuler`, `Papers.arxiv_2504_17102.not_differentiableAt_pendulumClosedLoop_zero`, `Papers.arxiv_2504_17102.isContractionMetric_pendulumClosedLoop` |

---

## Formalization Context

Three compiled-statement discrepancies in `arXiv:2504.17102v1` are documented with compiled Lean 4 counterexamples and amended statements in `## Formalization Notes`:

1. **Discrepancy 1** (Section 2, Theorem 1): omits openness and connectedness of $\mathcal{X}$ when summarizing Tran, Rüffer, and Kellett (2018); witnessed by `Papers.arxiv_2504_17102.exists_disconnected_counterexample_jacobianMatrixInequality` and repaired in `Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality`.
2. **Discrepancy 2** (Section 4.1, Theorem 3): omits candidate-Lyapunov positivity and quadratic sandwich bounds around $x^* \in \mathrm{int}(\mathcal{B})$ when summarizing Yang et al. (2024); witnessed by `Papers.arxiv_2504_17102.exists_not_mapsTo_certifiedSublevel_of_signed_lyapunov` and `Papers.arxiv_2504_17102.exists_not_attracting_of_semidefinite_lyapunov` and repaired in `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_of_lyapunovBoxCondition`.
3. **Discrepancy 3** (Section 4.2, Theorem 4, and Section 4.3, Theorem 5): overloads $\rho$ for both the sublevel threshold $\{V(x) < \rho\}$ and the contraction rate in $(0, 1)$ and leaves the non-smooth contraction domain connectedness and regularity assumptions implicit; witnessed by `Papers.arxiv_2504_17102.exists_conflated_rho_counterexample_contractionBoxCondition` and `Papers.arxiv_2504_17102.exists_disconnected_sublevel_counterexample_contractionBoxCondition` and repaired in `Papers.arxiv_2504_17102.isContractionMetric_of_contractionBoxCondition`.

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2504_17102
```
