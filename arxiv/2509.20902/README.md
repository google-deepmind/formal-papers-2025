# Universal Complexity Bounds for Universal Gradient Methods in Nonlinear Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yurii Nesterov, *"Universal Complexity Bounds for Universal Gradient
Methods in Nonlinear Optimization"*, `arXiv:2509.20902v1` (September 25, 2025).

## Formalization Notes

The notes below record the mathematical statement discrepancies and minor typographical
adjustments identified while formalizing Yurii Nesterov, *"Universal Complexity Bounds for
Universal Gradient Methods in Nonlinear Optimization"*, `arXiv:2509.20902v1` (`SelfGMArXiv.tex`,
September 25, 2025) under standard Lean axioms. Items 1–5 affect compiled mathematical claims
under the paper's standing assumptions, are accompanied by self-contained compiling counterexamples
on canonical carriers in `Papers/arxiv-2509.20902/ErrataExamples.lean`, and are paired with the
sharp amended statements proved in the formalization. Item 6 records the minor Bregman notation typo
fixed in the statement of Theorem 5, followed by minor proof and typographical notes.

---

### 1. Uniformly Bounded Gradients vs. Assumption 1 (`SelfGMArXiv.tex`, Section 2, line 345)

- **Source location**: `SelfGMArXiv.tex:345` (`arXiv:2509.20902v1`), following Lemma 1
  (lines 315–343) and Assumption 1 (lines 310–312): states
  that Assumption 1 ($\hat{\mu}_f(t)$ well-defined on $\Gamma$ and
  $\lim_{\tau \to 0^+} \tau^{-1} \hat{\mu}_f(\tau) = 0$) is ensured either by a Hölder condition on
  $\nabla f$ or *"by uniform boundedness of the norm of its gradients on $\mathrm{dom}\, f$"*.
- **Note**: Uniform boundedness $\|\nabla f(x)\|_* \le G$ on an unbounded
  convex domain $D$ (equivalently the $\nu = 0$ Hölder bound
  $\|\nabla f(x) - \nabla f(y)\|_* \le 2 G \|x - y\|^0$) ensures the first clause of Assumption 1
  ($\hat{\mu}_f(t) \le 2 G t < \infty$ via (2.5)), because $\int_0^t 2 G\, d\tau = 2 G t$
  is $O(t)$, but does not ensure $\lim_{\tau \to 0^+} \tau^{-1} \hat{\mu}_f(\tau) = 0$ when
  $\nabla f$ fails to be uniformly continuous on $D$.
- **Compiling counterexample**:
  `Papers.arxiv_2509_20902.bounded_grad_not_hasGlobalCurvatureDom_counterexample`
  (`Papers/arxiv-2509.20902/ErrataExamples.lean`) defines the smooth chirp function
  $f(x) = \sin(x^2) / \sqrt{1 + x^2}$ (`chirpBoundedGradObj`) on $D = \mathbb{R}$ and proves under
  standard Lean axioms that $D$ is convex and nonempty, $f$ is everywhere Fréchet differentiable
  with $\|Df(x)\|_* \le 3$ and $\|Df(x) - Df(y)\|_* \le 6 \|x - y\|^0$, and every curvature set
  $\mathrm{globalCurvatureSet}\, f\, D\, t$ is bounded above, yet
  `¬ Optimization.HasGlobalCurvatureDom chirpBoundedGradObj Set.univ` because along
  $\tau_n = \sqrt{2\pi n + 5\pi/2} - \sqrt{2\pi n + 3\pi/2} \to 0^+$ one has
  $\hat{\mu}_f(\tau_n) / \tau_n \ge 1/8$.
- **Amended statements**: `Optimization.hasGlobalCurvatureDom_of_holderGrad`
  (`PaperLib/Optimization/FirstOrder/GlobalCurvature.lean`) proves Assumption 1 for Hölder
  gradients with $\nu > 0$ (or $L = 0$), and
  `Papers.arxiv_2509_20902.globalCurvatureBound_le_of_norm_grad_le` together with
  `Papers.arxiv_2509_20902.hasGlobalCurvatureDom_of_uniformContinuousOn_grad`
  (`Papers/arxiv-2509.20902/UniversalRates.lean`) establish finiteness $\hat{\mu}_f(t) \le 2 G t$
  under $\|\nabla f\|_* \le G$ and full `HasGlobalCurvatureDom` when $\nabla f$ is uniformly
  continuous on $D$.

---

### 2. Boundary Case $N = 1$ in Theorem 3 (`SelfGMArXiv.tex`, Section 4, lines 902–916)

- **Source location**: `SelfGMArXiv.tex:902–916` (`arXiv:2509.20902v1`), Theorem 3
  ((4.12), (4.13), and proof base step at line 932):
  assumes $M_0 \le \hat{\gamma}_f(\Delta_0)$ and $N \ge 1$ satisfying
  $\Delta_0 > N \hat{\sigma}_f(2^{5/2} \Delta_0 / (N \delta))$, and asserts that for all
  $0 \le k \le \bar{k}$, $M_k \le \hat{\gamma}_f(\varepsilon_N)$ where
  $\varepsilon_N = 2 \Delta_0 / N$.
- **Note**: At $N = 1$ with $\Delta_0 = f(x_0) - f_* > 0$, one has
  $\varepsilon_1 = 2 \Delta_0 > \Delta_0$. Because $\hat{\gamma}_f$ is non-increasing
  ((4.8)) and strictly decreasing on $C^{1,\nu}$ objectives with $\nu \in (0, 1)$, the
  base-step deduction $M_0 \le \hat{\gamma}_f(\Delta_0) \le \hat{\gamma}_f(\varepsilon_N)$ at line
  932 reverses direction for $N = 1$. For $N \ge 2$, $\varepsilon_N = 2 \Delta_0 / N \le \Delta_0$,
  so antitonicity applies in the intended direction.
- **Compiling counterexample**: `Papers.arxiv_2509_20902.th_GGM_N_eq_one_counterexample`
  (`Papers/arxiv-2509.20902/ErrataExamples.lean`) instantiates $E = \mathbb{R}$, $Q = \mathbb{R}$,
  $f(x) = \frac{2}{3} |x|^{3/2}$ (`exConsRight`), $x_0 = 1$, $f_* = 0$, $\Delta_0 = 2/3$,
  $M_0 = \hat{\gamma}_f(\Delta_0) > 0$, $N = 1$, and an explicit $\delta > 0$ satisfying
  $\Delta_0 > 1 \cdot \hat{\sigma}_f(2^{5/2} \Delta_0 / \delta)$, proving all standing and local
  hypotheses of Theorem 3 at $N = 1$ together with
  $\hat{\gamma}_f(2 \Delta_0 / 1) = 2^{-1/3} M_0 < M_0 = \mathrm{ggmLip}\, Q\, f\, g\, \delta\, x_0\, M_0\, 0$,
  violating (4.13) at $k = 0 \le \bar{k}$.
- **Amended statements**: `Papers.arxiv_2509_20902.ggm_terminates` and
  `Papers.arxiv_2509_20902.ggm_terminates_univ` (`Papers/arxiv-2509.20902/NonconvexGGM.lean`)
  prove Theorem 3 in full for all $N \ge 2$.

---

### 3. Iterate Index in the Weighted Average Objective of PGM (`SelfGMArXiv.tex`, Section 5, lines 1111–1120)

- **Source location**: `SelfGMArXiv.tex:1111, 1116, 1119` (`arXiv:2509.20902v1`), display
  before Theorem 4: defines
  $S_k = \sum_{i=0}^k L_{i+1}^{-1}$ and
  $\tilde{f}_k = S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} \tilde{f}(x_i)$, and states the convergence
  guarantees ((5.12) and line 1119) for $\tilde{f}_k^*$.
- **Note**: Summing $\tilde{f}(x_i)$ rather than $\tilde{f}(x_{i+1})$ evaluates
  the $k = 0$ average solely at the arbitrary starting point $x_0$ ($\tilde{f}_0 = \tilde{f}(x_0)$),
  where the composite regularizer $\Psi(x_0)$ can be arbitrarily large relative to the smooth
  curvature scale $\gamma_f(\varepsilon)$ and Bregman distance $\beta_d(x_0, x^*)$. As confirmed by
  the telescoping step in lines 1166–1172 of the paper's proof, the bound applies to the shifted
  weighted average $S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} \tilde{f}(x_{i+1})$.
- **Compiling counterexample**: `Papers.arxiv_2509_20902.th_PGM_unshifted_avg_counterexample`
  (`Papers/arxiv-2509.20902/ErrataExamples.lean`) takes $E = \mathbb{R}$, $Q = \mathbb{R}$,
  $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi(x) = 10 \|x\|$, $\varepsilon = 1$
  ($\gamma_f(1) = 1$), $L_0 = 1$, $x_0 = 1$, $x^* = 0$, and $k = 0$, verifying all hypotheses of
  Theorem 4 while showing that the unshifted average equals $21/2$, strictly exceeding both the
  optimal rate bound $\tilde{f}(x^*) + \varepsilon/2 + 2 \gamma_f(\varepsilon) \beta_d(x_0, x^*) = 3/2$
  and the right-hand side of (5.12) at $y = x^*$.
- **Amended statements**: `Papers.arxiv_2509_20902.pgmAvgObj`,
  `Papers.arxiv_2509_20902.pgm_rate_bound`, and `Papers.arxiv_2509_20902.pgm_convergence`
  (`Papers/arxiv-2509.20902/PrimalUniversalGM.lean`) define
  $\tilde{f}_k^* = S_k^{-1} \sum_{i=0}^k L_{i+1}^{-1} \tilde{f}(x_{i+1})$ and prove Theorem 4 for
  all $k \ge 0$.

---

### 4. Coefficient $1 / S_k$ vs. $2 / S_k$ in Inequality (5.12) (`SelfGMArXiv.tex`, Section 5, line 1116)

- **Source location**: `SelfGMArXiv.tex:1116` (`arXiv:2509.20902v1`), display
  (5.12) in Theorem 4: writes $+\, S_k^{-1} \beta(x_0, y)$ on the
  right-hand side, whereas line 1172 of the proof derives $+\, (2 / S_k) r_0(y)$ (which is also
  used to obtain $(2 / (k + 1)) \gamma_f(\varepsilon) \beta(x_0, x^*)$ in line 1119).
- **Note**: Because each single-step inequality (line 1166) has weight
  $(2 L_{i+1})^{-1}$ in front of $\tilde{f}(x_{i+1})$, normalizing by $\frac{1}{2} S_k$ multiplies
  the telescoped Bregman term $r_0(y) = \beta(x_0, y)$ by $2 / S_k$. With $1 / S_k$, inequality
  (5.12) fails even for the repaired average `pgmAvgObj`.
- **Compiling counterexample**: `Papers.arxiv_2509_20902.eq_RatePGM_one_div_S_counterexample`
  (`Papers/arxiv-2509.20902/ErrataExamples.lean`) takes $E = \mathbb{R}$, $Q = \mathbb{R}$,
  $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi = 0$, $\varepsilon = 1$, $L_0 = 1 \le \gamma_f(1)$,
  $x_0 = 4$, $y = 0$, and $k = 0$: here $i_0 = 0$, $x_1 = 0$, $L_1 = 1/2$, $S_0 = 2$, and
  `pgmAvgObj ... 0 = 0`, whereas the printed (5.12) right-hand side with
  $S_0^{-1} \beta(x_0, y)$ evaluates to $-7/2 < 0$.
- **Formalized statement**: `Papers.arxiv_2509_20902.pgm_rate_bound`
  (`Papers/arxiv-2509.20902/PrimalUniversalGM.lean`) proves (5.12) with the sharp
  factor $(2 / S_k) \beta_d(x_0, y)$.

---

### 5. Trial-Point Argument in the Universal Dual Gradient Method (`SelfGMArXiv.tex`, Section 5, lines 1210, 1212, 1226)

- **Source location**: `SelfGMArXiv.tex:1210, 1212` (`arXiv:2509.20902v1`), scheme
  (5.16), paired with Theorem 5 ((5.17), lines
  1222–1230): Step 1 checks
  $\tilde{f}(\mathcal{B}_{2^{i_k} L_k}(x_{k, i_k})) \le \psi^*_{2^{i_k} L_k}(x_{k, i_k}) + \varepsilon/2$
  and Step 2 sets $y_k = \mathcal{B}_{2^{i_k} L_k}(x_{k, i_k})$, evaluating $\mathcal{B}_{2^{i_k} L_k}$
  and $\psi^*_{2^{i_k} L_k}$ at the updated minimizer $x_{k, i_k}$ rather than at $x_k$.
- **Note**: In the proof of Theorem 5 (lines 1235–1239 for $k = 0$ and lines
  1255–1257 for the induction step), $\min_{x \in \mathrm{dom}\,\Psi} \phi_{k+1}(x)$ bounds
  $\phi_k^* + (2 L_{k+1})^{-1} \psi^*_{2^{i_k} L_k}(x_k)$ at $x_k$, not at $x_{k, i_k}$ (for
  $k = 0$, $x_{0, i_0} = \mathcal{B}_{2^{i_0} L_0}(x_0)$ is already one proximal step from $x_0$).
  Testing the line-search inequality at $x_{0, i}$ instead of $x_0$ can accept an underestimated
  scale $2^{i_0} L_0 < \gamma_f(\varepsilon)$ when $x_{0, i}$ lands near the minimizer, causing
  (5.17) to fail at $k = 0$.
- **Compiling counterexample**: `Papers.arxiv_2509_20902.met_DGM_printed_step_counterexample`
  (`Papers/arxiv-2509.20902/ErrataExamples.lean`) takes $E = \mathbb{R}$, $Q = \mathbb{R}$,
  $f(x) = d(x) = \frac{1}{2} \|x\|^2$, $\Psi = 0$, $\varepsilon = 1$ ($\gamma_f(1) = 1$),
  $L_0 = 3/4 \le \gamma_f(1)$, and $x_0 = 4$. At $i = 0$, $x_{0,0} = -4/3$ satisfies the printed
  Step-1 test ($32/81 \le 1/2$), so $i_0 = 0$, $L_1 = 3/8$, $S_0 = 8/3$, and
  $y_0^{\mathrm{printed}} = \mathcal{B}_{3/4}(x_{0,0}) = 4/9$. Then at $k = 0$,
  $(2 L_1)^{-1} \tilde{f}(y_0^{\mathrm{printed}}) = 32/243 > 0$, whereas
  $\phi_1^* + S_0 (\varepsilon / 4) = -32/9 + 2/3 = -26/9 < 0$, giving a counterexample to (5.17).
- **Amended statements**: `Papers.arxiv_2509_20902.dgmStepCond`,
  `Papers.arxiv_2509_20902.dgmApprox`, `Papers.arxiv_2509_20902.dgm_rate_bound`, and
  `Papers.arxiv_2509_20902.dgm_convergence` (`Papers/arxiv-2509.20902/DualUniversalGM.lean`)
  evaluate Step 1's line-search test and Step 2's $y_k = \mathcal{B}_{2^{i_k} L_k}(x_k)$ at $x_k$
  (consistent with Nesterov 2015, *Math. Program.* 152, Dual Gradient Method (4.2) and the proof in
  lines 1235–1260) and prove Theorem 5 in full.

---

### 6. Bregman Divergence Notation in Theorem 5 (`SelfGMArXiv.tex`, Section 5, line 1229)

- **Source location**: `SelfGMArXiv.tex:1229` (`arXiv:2509.20902v1`), concluding display of
  Theorem 5: prints $\tilde{f}^*_k - \tilde{f}(x^*) \le \frac{\varepsilon}{2} +
  \frac{2\gamma_f(\varepsilon)}{k+1} d(x_0, x^*)$.
- **Note**: In the notation of Section 5, $d(\cdot)$ is a univariate prox-function whereas the
  Bregman divergence is $\beta(x_0, x^*)$. The proof of Theorem 5 (lines 1265–1270) derives the
  bound with $\beta(x_0, x^*)$, matching Theorem 4 (line 1119), so $d(x_0, x^*)$ is a minor
  statement typo for $\beta(x_0, x^*)$.
- **Formalized statement**: `Papers.arxiv_2509_20902.dgm_convergence`
  (`Papers/arxiv-2509.20902/DualUniversalGM.lean`) states and proves the Theorem 5 convergence rate
  with `bregmanDivergence d xStar x₀`.

---

### Minor Proof and Typographical Notes

- **Equation (4.6) (`SelfGMArXiv.tex`, Section 4, line 792)**: prints $\hat{s}_t(t)$ for
  $\hat{s}_f(t)$ (formalized in `Papers.arxiv_2509_20902.integralComplexityGauge_smul_le`,
  `ComplexityGauge.lean`).
- **Lemma 9 proof (`SelfGMArXiv.tex`, Section 4, line 829)**: the proof invokes
  $\delta_f^+(r) \le \hat{\sigma}(r)$ for nonconvex $f$ on $D$, which relies on (2.13) (proved
  in Lemma 4 only under convexity on $\mathbb{E}$). Inequality (4.9) still holds unconditionally on
  $D$ via direct case splitting on $\|y - x\| \ge r$ and $0 < \|y - x\| < r$, as proved in
  `Papers.arxiv_2509_20902.abs_sub_sub_le_integralCurvatureScaleBound` (`UniversalOracle.lean`).
- **Algorithm (4.11) Step 1c (`SelfGMArXiv.tex`, Section 4, line 889)**: prints $f(x^+_k)$ for
  $f(x_k^i)$ (formalized in `Papers.arxiv_2509_20902.ggmStepCond`, `NonconvexGGM.lean`).
- **Lemma 11 proof (`SelfGMArXiv.tex`, Section 5, line 1075)**: prints
  $s_f^2(\varepsilon / 2)^2$ for $s_f^2(\varepsilon / 2)$ (`UniversalOracle.lean`).
- **Theorem 4 proof (`SelfGMArXiv.tex`, Section 5, line 1131)**: prints
  $r_k := \beta(k_k, y)$ for $r_k(y) := \beta(x_k, y)$ (`PrimalUniversalGM.lean`).
- **Theorem 5 proof (`SelfGMArXiv.tex`, Section 5, lines 1235, 1237)**: prints
  $\psi^*_{2^{i_0} L_0}(y_0)$ for $\psi^*_{2^{i_0} L_0}(x_0)$ and omits
  $f(x_0) + \langle \nabla f(x_0), y_0 - x_0 \rangle$ in $\phi_1(y_0)$ (`DualUniversalGM.lean`).
- **Algorithm (6.1) and Theorem 6 proof (`SelfGMArXiv.tex`, Section 6, lines 1302, 1349)**:
  line 1302 prints $\langle \nabla f(x_{k+1, i_k}), y + \Psi(y)]$ for
  $\langle \nabla f(x_{k+1, i_k}), y \rangle + \Psi(y)$ (confirmed by line 1388), and line 1349
  prints $t_{k+1, i+1} \le t_{k+1, i}$ for $t_{k, i+1} \le t_{k, i}$ (`FastUniversalGM.lean`).

## Source & Attribution

- **Title**: *Universal Complexity Bounds for Universal Gradient Methods in Nonlinear Optimization*
- **Author(s)**: Yurii Nesterov
- **Copyright**: Copyright © 2025 Yurii Nesterov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20902 (`arXiv:2509.20902v1`, submitted September 25, 2025); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, corollary, optimization scheme, and theorem across Sections 1–7
of `SelfGMArXiv.tex` (`arXiv:2509.20902v1`) is formalized in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero external megatheorems, and zero unproved conjecture hypotheses. Five statement
discrepancies in `arXiv:2509.20902v1` are documented in `## Formalization Notes`
alongside self-contained compiling counterexamples in `Papers/arxiv-2509.20902/ErrataExamples.lean`
and their sharp amended theorems, together with the Theorem 5 Bregman notation correction and
minor proof/typographical notes.

## Module Architecture

### Reusable Curvature Foundations (`PaperLib/Optimization/FirstOrder/`)

- `PaperLib/Optimization/FirstOrder/GlobalCurvature.lean` (`namespace Optimization`):
  Curvature domain $\Gamma(D)$, Global Curvature Bound $\hat{\mu}_f(D; t)$ (`globalCurvatureBound`),
  domain regularity `HasGlobalCurvatureDom`, gradient oscillation modulus $\hat{\mu}_1$ and
  integral upper bound (`globalCurvatureBound_le_integral_gradOsc`,
  `globalCurvatureBound_le_of_holderGrad`, `hasGlobalCurvatureDom_of_holderGrad`), quadratic lower
  scaling $\hat{\mu}_f(\beta t) \ge \beta^2 \hat{\mu}_f(t)$ (`globalCurvatureBound_smul_ge`),
  continuity on $\Gamma(D)$, convex linear upper scaling $\hat{\mu}_f(\beta r) \le \beta \hat{\mu}_f(r)$
  (`globalCurvatureBound_smul_le_of_convexOn`), strict monotonicity, and coercivity at $+\infty$.
- `PaperLib/Optimization/FirstOrder/CurvatureIntegral.lean` (`namespace Optimization`):
  First-order tangent and symmetrized gradient bounds (`abs_sub_sub_le_globalCurvatureBound`,
  `abs_sub_apply_sub_le_two_mul_globalCurvatureBound`), integrated curvature characteristic
  $\hat{\sigma}_f(D; r) = \int_0^r \tau^{-1} \hat{\mu}_f(D; \tau)\,d\tau$
  (`globalCurvatureIntegral`), monotonicity, $\lim_{r \to 0^+} r^{-1} \hat{\sigma}_f(r) = 0$,
  concavity of $\tau \mapsto \hat{\sigma}_f(\sqrt{\tau})$ (`concaveOn_globalCurvatureIntegral_sqrt`),
  tangent upper bound (`globalCurvatureIntegral_le_tangent`), shifted quadratic Bregman
  approximation $|D_f(y, x)| \le \delta_f^+(r) + \frac{1}{2} L_f(r) \|y - x\|^2$
  (`abs_bregmanDivergence_le_globalCurvatureDelta_add_scale`), discrete quadratic step lemma
  (`le_of_add_sq_step`), monotonicity of $\delta_f^+$, and antitonicity of $L_f$.

### Paper Formalization (`Papers/arxiv-2509.20902/`, `namespace Papers.arxiv_2509_20902`)

- `Papers/arxiv-2509.20902/ClosedBregmanMap.lean`:
  Closed-convex existence and uniqueness for strongly convex plus lower semicontinuous composite
  subproblems in finite-dimensional real normed spaces, the closed-domain Bregman proximal mapping
  $\mathcal{B}_M(x)$ (`bregmanMap`, `bregmanMapVal`), derivative-free variational optimality
  (`bregmanMap_optimality`), and estimate-sequence Bregman lower bounds.
- `Papers/arxiv-2509.20902/EuclideanGradMapping.lean`:
  Constrained Euclidean gradient mapping $\mathcal{T}_M(\bar{x})$ (`gradMapping`) and residual
  functional $g_M(\bar{x})$ (`gradMapDual`, `gradMapVec`), variational optimality, descent pairing
  bound, norm contraction $\|g_M(\bar{x})\|_* \le \|\nabla f(\bar{x})\|_*$, and unconstrained
  identity $g_M(\bar{x}) = \nabla f(\bar{x})$.
- `Papers/arxiv-2509.20902/ComplexityGauge.lean`:
  Inverse complexity gauges $s_f$ (`complexityGauge`) and $\hat{s}_f$ (`integralComplexityGauge`),
  curvature scale bounds $\gamma_f$ (`curvatureScaleBound`) and $\hat{\gamma}_f$
  (`integralCurvatureScaleBound`), inversion identities, square-root scaling, and antitonicity.
- `Papers/arxiv-2509.20902/UniversalOracle.lean`:
  Automatic Fréchet differentiability of continuous convex functions satisfying
  `HasGlobalCurvatureDom` (`differentiable_of_convexOn_of_hasGlobalCurvatureDom`), nonconvex and
  convex universal shifted quadratic oracle bounds (`abs_sub_sub_le_integralCurvatureScaleBound`,
  `apply_le_add_fderiv_curvatureScaleBound`, `add_le_bregmanMapVal_add_half`), linear/square-root
  bounds on $s_f(\beta t)$, and equivalence between inverse and direct complexity bounds
  (`div_complexityGauge_sq_le_iff`).
- `Papers/arxiv-2509.20902/NonHolderExamples.lean`:
  Section 1 non-Hölder sum example $f(x) = \frac{1}{2} x^2 + \frac{2}{3} |x|^{3/2}$ (`exConsObj`),
  proving $f \notin \bigcup_{\nu \in [0,1]} C^{1,\nu}(\mathbb{R})$ (`not_holderGrad_exConsObj`)
  while `HasGlobalCurvatureDom exConsObj Set.univ` holds, together with Section 2 exact curvature
  identities for self-adjoint quadratic forms and symmetric matrices (`globalCurvatureBound_matrixQuadForm_max`).
- `Papers/arxiv-2509.20902/HolderSumExamples.lean`:
  Section 3 complexity gauge lower bounds and inverse complexity specializations for Hölder
  gradient classes $C^{1,\nu}_{L_\nu}(\mathbb{E})$ (`div_complexityGauge_sq_le_of_holderGrad`) and
  additive sums $f = f_0 + f_1$ with $f_0 \in C^{1,0}$ and $f_1 \in C^{1,1}$
  (`sumGaugeLowerBound_le_complexityGauge`, `div_complexityGauge_sq_le_of_add_holderGrad`).
- `Papers/arxiv-2509.20902/NonconvexGGM.lean`:
  Section 4 first-order optimality tightness at $T = \mathcal{T}_M(\bar{x})$
  (`gradMapping_crit_lower_bound`), recursive Universal General Gradient Method (`ggmSeq`,
  `ggmStoppedAt`), finite termination and scale bound $M_k \le \hat{\gamma}_f(\varepsilon_N)$ for
  $N \ge 2$ (`ggm_terminates`, `ggm_terminates_univ`), and Hölder-gradient stopping specialization
  (`ggm_terminates_univ_of_holderGrad`).
- `Papers/arxiv-2509.20902/PrimalUniversalGM.lean`:
  Section 5 proximal quadratic growth bounds, recursive Universal Primal Gradient Method (`pgmSeq`,
  `pgmAvgObj`), line-search finiteness, $L_k \le \gamma_f(\varepsilon)$, convergence rate
  (`pgm_rate_bound`, `pgm_convergence`), and inverse/direct complexity bounds
  (`pgm_inverse_complexity`, `pgm_direct_complexity`).
- `Papers/arxiv-2509.20902/DualUniversalGM.lean`:
  Section 5 recursive Universal Dual Gradient Method (`dgmSeq`, `dgmPhi`, `dgmAvgObj`), estimate
  sequence Bregman lower bound, inductive rate bound (`dgm_rate_bound`), optimal convergence rate
  (`dgm_convergence`), and inverse/direct complexity bounds (`dgm_inverse_complexity`,
  `dgm_direct_complexity`).
- `Papers/arxiv-2509.20902/FastUniversalGM.lean`:
  Section 6 Step-2 quadratic root $a_L(A)$ (`ufgmStepCoeff`) and ratio $\tau_L(A)$
  (`ufgmStepRatio`), recursive Universal Fast Gradient Method (`ufgmState`, `ufgmY`, `ufgmA`,
  `ufgmPhi`), finite line-search termination, $L_{k+1} \le 2 \gamma_f(\varepsilon \tau_k)$,
  $\tau_{k+1} \le \tau_k \le 2 / (k + 1)$, and estimate-sequence invariant (`th_UFGM`).
- `Papers/arxiv-2509.20902/FastUniversalRate.lean`:
  Section 6 function-value bound (`ufgm_sub_le_div_ufgmA_add_half`), direct universal complexity
  theorem (`th_RateUFGM`), and logarithmic upper bound on cumulative additional oracle calls
  (`ufgmTotalSteps_le_logb`).
- `Papers/arxiv-2509.20902/UniversalRates.lean`:
  Convex secant characterization (`globalCurvatureBound_eq_sSup_of_convexOn`), exact modulus of
  uniform convexity and quadratic upper scaling (`uniformConvexityModulus_smul_le`), bounded and
  uniformly continuous gradient regularity (`hasGlobalCurvatureDom_of_uniformContinuousOn_grad`),
  Section 7 universal complexity consequences (`ufgm_sub_le_of_worst_case`,
  `ufgm_sub_le_of_holderGrad_suff`, `ufgm_rate_le_simple_rate`,
  `pgm_direct_complexity_of_add_holderGrad`, `dgm_direct_complexity_of_add_holderGrad`,
  `ufgm_sub_le_of_add_holderGrad`), and constrained 2D non-smooth composite witnesses
  (`exists_constrained_2d_composite_witness`).
- `Papers/arxiv-2509.20902/ErrataExamples.lean`:
  Self-contained compiling counterexamples for the five statement discrepancies recorded in
  `## Formalization Notes`.
- `Papers/arxiv-2509.20902.lean`:
  Umbrella module re-exporting all modules in `Papers/arxiv-2509.20902/`.
