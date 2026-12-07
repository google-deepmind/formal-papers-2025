# Why Smooth Stability Assumptions Fail for ReLU Learning (`arXiv:2512.22055v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Katende, *"Why Smooth Stability Assumptions Fail for ReLU Learning"*,
`arXiv:2512.22055v1` (2025).

## Formalization Notes

The notes below record statement clarifications and formalization notes for Ronald Katende,
*"Why Smooth Stability Assumptions Fail for ReLU Learning"*, `arXiv:2512.22055v1`
(`relu_arxiv.tex`).

---

### 1. Convexity / Segment Containment of the Region $\mathcal{D}$ in Assumption 1 and Proposition 2

- **Source location**: Section 3.4, Assumption 1
  (Equation (3.5), lines 328–337) and
  Proposition 2 (Equation (3.6),
  lines 340–362) of `arXiv:2512.22055v1` (`relu_arxiv.tex`).
- **Source statement**:
  Assumption 1 assumes that the update map $T(\theta) := \theta - \eta \nabla \mathcal{L}(\theta)$
  is locally Lipschitz on a region $\mathcal{D} \subset \mathbb{R}^d$ containing the iterates and
  satisfies
  $$\sup_{\theta \in \mathcal{D}} \sup_{A \in \partial_C T(\theta)} \|A\| \le \rho < \infty.$$
  The accompanying *Interpretation* note (lines 336–337) observes that for ReLU networks, $T$ is
  locally Lipschitz on any region $\mathcal{D}$ that stays a positive distance away from activation
  boundaries. Proposition 2 asserts that under Assumption 1, for any $\theta, \theta' \in \mathcal{D}$,
  $$\|T(\theta) - T(\theta')\| \le \rho \|\theta - \theta'\|,$$
  and that if $\rho < 1$, then the iteration $\theta_{t+1} = T(\theta_t)$ is a contraction on
  $\mathcal{D}$ satisfying $\|\theta_t - \theta_t'\| \le \rho^t \|\theta_0 - \theta_0'\|$ whenever
  both trajectories remain in $\mathcal{D}$.
- **Mathematical observation**:
  The proof of Proposition 2 (lines 354–362) invokes Clarke's mean value inequality along the line
  segment $[\theta, \theta']$,
  $$\|T(\theta) - T(\theta')\| \le \sup_{z \in [\theta, \theta']} \sup_{A \in \partial_C T(z)} \|A\| \, \|\theta - \theta'\|,$$
  and then bounds the supremum over $z \in [\theta, \theta']$ by the supremum over
  $z \in \mathcal{D}$ from (3.5). For $T$ to be locally Lipschitz along $[\theta, \theta']$ and for
  $z \in [\theta, \theta']$ to lie in $\mathcal{D}$, the line segment $[\theta, \theta']$ must be
  contained in $\mathcal{D}$ (i.e., $\mathcal{D}$ must be convex when the bound is asserted for all
  pairs $\theta, \theta' \in \mathcal{D}$).
  If $\mathcal{D}$ is a disconnected region that stays a positive distance away from the activation
  boundary $\{wx + b = 0\}$ on both sides—such as the two-component margin region
  $\mathcal{D} = \{\theta \in \mathbb{R}^2 \mid |wx + b| \ge \delta\}$ with $\delta > 0$—then
  Assumption 1 holds on $\mathcal{D}$, but the segment $[\theta, \theta']$ joining a point in the
  active component $\{wx + b \ge \delta\}$ to a point in the inactive component
  $\{wx + b \le -\delta\}$ crosses the activation boundary $\{wx + b = 0\}$, where the gradient of
  $\mathcal{L}$ jumps discontinuously.
- **Verified Lean counterexamples (`Papers/arxiv_2512_22055/NonsmoothContraction.lean`)**:
  1. `Papers.arxiv_2512_22055.exists_reluUpdate_nonconvex_counterexample_prop2`:
     For the paper's one-neuron ReLU squared loss $\mathcal{L}(\theta) = \frac{1}{2}(\sigma(wx+b)-y)^2$
     on $\mathbb{R}^2$ with datum $x = 1 \neq 0$, $y = -4 \neq 0$, step size $\eta = 1/2 > 0$, and
     the region $\mathcal{D} = \{\theta \in \mathbb{R}^2 \mid |w + b| \ge 1\}$ (`bilateralMarginRegion 1 1`,
     which is disjoint from the activation boundary $\{w + b = 0\}$), the update map
     $T(\theta) = \theta - \eta \nabla \mathcal{L}(\theta)$ satisfies Assumption 1
     (`HasUniformClarkeJacobianBound`) on $\mathcal{D}$ with $\rho = 1$. However, for
     $\theta = (1, 0) \in \mathcal{D}$ and $\theta' = (-1, 0) \in \mathcal{D}$,
     $$\|T(\theta) - T(\theta')\| = \sqrt{\frac{13}{2}} > 2 = 1 \cdot \|\theta - \theta'\|.$$
  2. `Papers.arxiv_2512_22055.exists_strict_contraction_nonconvex_counterexample_prop2`:
     On the disconnected region $\mathcal{D} = (-\infty, -1] \cup [1, \infty) \subset \mathbb{R}$,
     the gradient-descent update map $T = \mathrm{gradientUpdateMap}\,\mathcal{L}_{\mathrm{sym}}\,(1/2)$
     of the 1D two-neuron ReLU squared-error loss
     $\mathcal{L}_{\mathrm{sym}}(\theta) = \frac{1}{2}(\sigma(\theta) - 3)^2 + \frac{1}{2}(\sigma(-\theta) - 3)^2$
     (`symmetricTwoNeuronReluLoss`) satisfies Assumption 1 with $\rho = 1/2 < 1$, and the gradient
     trajectories starting at $\theta_0 = 3 \in \mathcal{D}$ and $\theta_0' = -3 \in \mathcal{D}$
     remain in $\mathcal{D}$ for all $t \ge 0$ (as fixed points), yet
     $\|\theta_t - \theta_t'\| = 6 > (1/2)^t \|\theta_0 - \theta_0'\|$ for every $t \ge 1$.
- **Amended statements (`Papers/arxiv_2512_22055/NonsmoothContraction.lean`)**:
  - `Papers.arxiv_2512_22055.norm_sub_le_of_segment_subset`: proves
    $\|T(\theta) - T(\theta')\| \le \rho \|\theta - \theta'\|$ under Assumption 1 whenever
    $\mathrm{segment}\,\mathbb{R}\,\theta\,\theta' \subseteq \mathcal{D}$.
  - `Papers.arxiv_2512_22055.norm_sub_le_of_convex`,
    `Papers.arxiv_2512_22055.norm_iterate_sub_le_of_convex`,
    `Papers.arxiv_2512_22055.norm_trajectory_sub_le_of_convex`, and
    `Papers.arxiv_2512_22055.tendsto_norm_trajectory_sub_zero_of_convex`:
    prove the global pairwise Lipschitz bound (3.6) and the trajectory contraction bound
    $\|\theta_t - \theta_t'\| \le \rho^t \|\theta_0 - \theta_0'\|$ under Assumption 1 for any
    convex region $\mathcal{D}$ (such as a single active or inactive margin region
    `activeMarginRegion x δ` or `inactiveMarginRegion x δ` with $\delta > 0$, or the strict
    contraction witness `exists_relu_strict_contraction_witness_prop2`).

---

### 2. First-Derivative Squared Term in the Surrogate Hessian Lower Bound (Equation 3.4)

- **Source location**: Section 3.3, proof of Proposition 1,
  Equation (3.4) (lines 292–307) of
  `arXiv:2512.22055v1` (`relu_arxiv.tex`).
- **Source statement**:
  From the Hessian formula
  $$\nabla^2 \mathcal{L}_\beta(\theta) = \Big(\big(\sigma_\beta'(s)\big)^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)\Big)(x, 1)(x, 1)^\top, \quad s = s(\theta),$$
  Equation (3.4) states that for any $\theta$,
  $$\|\nabla^2 \mathcal{L}_\beta(\theta)\| \ge \big|(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))\big| \, \|(x, 1)\|^2.$$
- **Mathematical observation**:
  Because $(x, 1)(x, 1)^\top$ has operator norm $\|(x, 1)\|^2$, the exact operator norm of
  $\nabla^2 \mathcal{L}_\beta(\theta)$ is
  $$\|\nabla^2 \mathcal{L}_\beta(\theta)\| = \big|(\sigma_\beta'(s(\theta)))^2 + (\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))\big| \, \|(x, 1)\|^2.$$
  When $(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta)) \ge 0$, both summands inside the
  absolute value are non-negative and Equation (3.4) holds literally. However, when
  $(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta)) < 0$ (which occurs near $s = 0$ whenever
  $y > 0$ and $\sigma_\beta$ is convex with $\sigma_\beta''(s) > 0$, as for softplus), the negative
  term $(\sigma_\beta(s) - y)\sigma_\beta''(s)$ and the positive term $(\sigma_\beta'(s))^2$ have
  opposite signs and can cancel. Under the standing hypothesis
  $\sup_{u \in \mathbb{R}} |\sigma_\beta'(u)| \le 1$ of Proposition 1, the reverse triangle
  inequality gives the lower bound
  $$\|\nabla^2 \mathcal{L}_\beta(\theta)\| \ge \Big(\big|(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))\big| - 1\Big)\|(x, 1)\|^2,$$
  which diverges to $+\infty$ as $|\sigma_\beta''(u_\beta)| \to \infty$ and establishes the
  conclusion $L_\beta \to \infty$ of Proposition 1 without any extra hypotheses.
- **Verified Lean counterexample (`Papers/arxiv_2512_22055/SoftplusSurrogate.lean`)**:
  - `Papers.arxiv_2512_22055.exists_softplus_counterexample_eq_hess_lower`:
    For the softplus family $\sigma_\beta(u) = \beta^{-1} \log(1 + e^{\beta u})$ (`softplus`, which
    satisfies all standing hypotheses of Proposition 1: $C^2$, pointwise convergence to `relu`,
    $\sup_u |\sigma_\beta'(u)| \le 1$, and explicit global $L_\beta$-smoothness for every
    $\beta \ge 1$) at $\beta = 1 \ge 1$, $x = 1 \neq 0$, $y = \log 2 + 1 \neq 0$, and
    $\theta = (0, 0) \in \mathbb{R}^2$, one has $s(\theta) = 0$, $\sigma_1(0) = \log 2$,
    $\sigma_1'(0) = 1/2$, and $\sigma_1''(0) = 1/4$, so
    $(\sigma_1'(0))^2 + (\sigma_1(0) - y)\sigma_1''(0) = 1/4 - 1/4 = 0$. Consequently,
    $$\|\nabla^2 \mathcal{L}_1(0)\| = 0 < \frac{1}{2} = \big|(\sigma_1(0) - y)\sigma_1''(0)\big| \, \|(1, 1)\|^2.$$
- **Amended statements (`Papers/arxiv_2512_22055/SurrogateDivergence.lean`)**:
  - `Papers.arxiv_2512_22055.norm_fderiv_gradient_surrogateLoss`: proves the exact operator-norm
    identity $\|\nabla^2 \mathcal{L}_\beta(\theta)\| = |(\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)| \, \|(x, 1)\|^2$.
  - `Papers.arxiv_2512_22055.hessian_norm_lower_bound_of_nonneg`: proves the literal bound (3.4)
    whenever $0 \le (\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))$.
  - `Papers.arxiv_2512_22055.hessian_norm_lower_bound_of_abs_deriv_le_one`: proves the
    reverse-triangle lower bound
    $(|(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))| - 1)\|(x, 1)\|^2 \le \|\nabla^2 \mathcal{L}_\beta(\theta)\|$
    under $|\sigma_\beta'(s(\theta))| \le 1$, from which Proposition 1
    (`tendsto_surrogate_lipschitz_atTop_nat`, `tendsto_surrogate_lipschitz_atTop_real`) follows in
    full generality.

## Source & Attribution

- **Title**: *Why Smooth Stability Assumptions Fail for ReLU Learning*
- **Author(s)**: Ronald Katende
- **Copyright**: Copyright © 2025 Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22055 (`arXiv:2512.22055v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Foundations

All formalizable definitions, propositions, theorems, and counterexamples in `arXiv:2512.22055v1`
are formalized and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside the namespace `Papers.arxiv_2512_22055`, reusing canonical carriers from
`Mathlib` and `PaperLib`:

- **Canonical carriers**:
  - Euclidean parameter spaces $\mathbb{R}^2$ and $\mathbb{R}^{m \times 2}$ are modeled by
    `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin m × Fin 2)`, arbitrary-depth multi-layer
    ReLU network architectures and parameter/weight spaces use `TauCeti.Neuromanifold.MLPSpec`
    (`PaperLib.Analysis.Approximation.LipschitzNetwork`) with Euclidean parameter spaces
    `EuclideanSpace ℝ (reluMLPSpec D d).ParameterIndex` and
    `EuclideanSpace ℝ (reluMLPSpec D d).WeightIndex`, and general update maps use
    finite-dimensional real normed spaces.
  - Scalar ReLU $\sigma(u) = \max(0, u)$ is wired to `Real.relu`
    (`PaperLib.Analysis.Approximation.BarronRidge`), scaled softplus
    $\sigma_\beta(u) = \beta^{-1}\log(1 + e^{\beta u})$ is wired to `Real.scaledSoftplus`
    (`PaperLib.Analysis.SpecialFunctions.Smoothstep`), and rank-one outer products
    $(x, 1)(x, 1)^\top$ use Mathlib's `InnerProductSpace.rankOne`
    (`Mathlib.Analysis.InnerProductSpace.LinearMap`).
  - Gradients, Fréchet derivatives, and Hessians use Mathlib's `gradient`, `HasGradientAt`,
    `fderiv`, and `HasFDerivAt`.
  - Clarke generalized Jacobians $\partial_C F(\theta)$, the regionwise norm supremum, the
    vector-valued Clarke mean value inequality, and the convex-region contraction theorem use
    `VariationalAnalysis.clarkeJacobian`, `VariationalAnalysis.clarkeJacobianNormSup`, and
    `VariationalAnalysis.HasUniformClarkeJacobianBound`
    (`PaperLib.Optimization.VariationalAnalysis.ClarkeMeanValue`).
- **Multi-neuron and arbitrary-depth Remark 1 formalization**: Remark 1 (`relu_arxiv.tex` lines
  258–269) is formalized at three levels:
  1. Width-$m$ two-layer scalar-output ReLU networks along both any hidden neuron's parameter slice
     (`not_isGloballyGradLipschitzWith_multiNeuronReluLoss`) and the full joint $2m$-dimensional
     parameter space `EuclideanSpace ℝ (Fin m × Fin 2)`
     (`multiNeuronReluLossFull`, `not_isGloballyGradLipschitzWith_multiNeuronReluLossFull` in
     `Papers/arxiv_2512_22055/SmoothnessObstruction.lean`).
  2. Arbitrary-depth (`D + 2 ≥ 2`, i.e., `D + 1 ≥ 1` hidden ReLU layers) and arbitrary positive
     width (`d : Fin (D + 3) → ℕ`) **affine** multi-layer ReLU networks (weights and biases) in
     `Papers/arxiv_2512_22055/DeepNetworkObstruction.lean` (`deepReluModel`, `deepReluLoss`).
  3. Arbitrary-depth and arbitrary positive width **bias-free (homogeneous)** multi-layer ReLU
     networks $W_{D+2}\sigma(\dots \sigma(W_1 x))$ in
     `Papers/arxiv_2512_22055/DeepNetworkWeightsObstruction.lean` (`deepReluWeightsModel`,
     `deepReluWeightsLoss`, requiring the necessary nonzero-input condition $x \neq 0$).
- **Statement clarifications (`## Formalization Notes`)**:
  1. In Section 3.4, Proposition 2 requires that the line segment $[\theta, \theta']$ between
     compared parameters lie within the region $\mathcal{D}$ on which Assumption 1 holds (e.g.,
     $\mathcal{D}$ convex, such as a single active or inactive region at positive distance from the
     activation boundary). Both the segmentwise/convex theorems, a strict-contraction
     ($\rho = 1/2 < 1$) ReLU non-vacuity witness (`exists_relu_strict_contraction_witness_prop2`),
     and ReLU gradient-update counterexamples on disconnected regions (for both $\rho = 1$ and
     $\rho = 1/2 < 1$) are formalized in `Papers/arxiv_2512_22055/NonsmoothContraction.lean`.
  2. In Section 3.3, the intermediate Hessian lower bound (3.4) omits the
     $(\sigma_\beta'(s))^2$ summand inside
     $|(\sigma_\beta'(s))^2 + (\sigma_\beta(s)-y)\sigma_\beta''(s)|$, which can cancel when
     $(\sigma_\beta(s)-y)\sigma_\beta''(s) < 0$
     (`exists_softplus_counterexample_eq_hess_lower`). Under the standing bound
     $|\sigma_\beta'(s)| \le 1$, the reverse triangle inequality gives the repaired lower bound
     $(|(\sigma_\beta(s)-y)\sigma_\beta''(s)| - 1)\|(x, 1)\|^2$
     (`hessian_norm_lower_bound_of_abs_deriv_le_one`), establishing Proposition 1 unconditionally.
  See `## Formalization Notes` for details.

---

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sections 2, 3.1 | `Papers/arxiv_2512_22055/Defs.lean` | ReLU setup (`relu` = `Real.relu`, `vecRelu`, `twoLayerReluModel`, `gradientUpdateMap`, `gradientTrajectory`), one-neuron model (3.1), squared loss (3.2), activation regions, and global $L$-smoothness (3.3) |
| Section 3.2 | `Papers/arxiv_2512_22055/SmoothnessObstruction.lean` | Exact half-space gradients, boundary perturbation probes $\theta^\pm(\varepsilon)$, Figure 1, Theorem 1 including non-differentiability and failure of uniform Hessian proxies, local smoothness on fixed regions, and slice + full joint-parameter two-layer multi-neuron obstructions (Remark 1) |
| Section 3.2 (Remark 1, affine MLP) | `Papers/arxiv_2512_22055/DeepNetworkObstruction.lean` | Arbitrary-depth (`D + 2 ≥ 2`) and arbitrary positive-width affine multi-layer ReLU MLP realization (`deepReluModel`, `deepReluLoss`) via `TauCeti.Neuromanifold.MLPSpec`, boundary non-differentiability, $O(\varepsilon)$ probes with $O(1)$ gradient jumps, failure of global $L$-smoothness, and failure of uniformly bounded-Hessian proxies |
| Section 3.2 (Remark 1, bias-free MLP) | `Papers/arxiv_2512_22055/DeepNetworkWeightsObstruction.lean` | Arbitrary-depth and arbitrary positive-width bias-free (homogeneous) multi-layer ReLU MLP realization (`deepReluWeightsModel`, `deepReluWeightsLoss`) via `MLPSpec.realizeWeights`, boundary non-differentiability, $O(\varepsilon)$ probes with $O(1)$ gradient jumps, failure of global $L$-smoothness, and failure of uniformly bounded-Hessian proxies |
| Section 3.3 (theory) | `Papers/arxiv_2512_22055/SurrogateDivergence.lean` | Smooth $C^2$ surrogate models and losses, rank-one Hessian operator via `InnerProductSpace.rankOne`, repaired operator-norm bounds (3.4), second-difference curvature concentration near $0$, and Proposition 1 |
| Section 3.3 (softplus) | `Papers/arxiv_2512_22055/SoftplusSurrogate.lean` | Softplus surrogate family (`softplus` = `Real.scaledSoftplus`), explicit global $L_\beta$-smoothness (`isGloballyGradLipschitzWith_surrogateLoss_softplus`), Proposition 1 joint non-vacuity witness (`exists_softplus_witness_prop1`), divergence (`tendsto_softplus_lipschitz_atTop`), and Equation (3.4) counterexample (`exists_softplus_counterexample_eq_hess_lower`) |
| Section 3.4 | `Papers/arxiv_2512_22055/NonsmoothContraction.lean` | Assumption 1 (Equation (3.5)) and Proposition 2 (Equation (3.6)) recalled from `PaperLib.Optimization.VariationalAnalysis.ClarkeMeanValue`, gradient-trajectory bounds, convex ReLU margin-region verification, strict-contraction ($\rho = 1/2 < 1$) ReLU non-vacuity witness, and ReLU non-convex counterexamples |

---

## Key Formalized Results

### 1. Failure of Global $L$-Smoothness for ReLU Parameterizations (Sections 3.1–3.2)

- **One-neuron model and loss (Equations (3.1)–(3.2))**:
  For $\theta = (w, b) \in \mathbb{R}^2$ (`param2D w b : EuclideanSpace ℝ (Fin 2)`), pre-activation
  $s(\theta) = wx + b = \langle \theta, (x, 1) \rangle$ (`preActivation x θ`), and
  $\sigma(u) = \max(0, u)$ (`relu`), the model $f(x;\theta) = \sigma(wx + b)$ (`oneNeuronModel`)
  and loss $\mathcal{L}(\theta) = \frac{1}{2}(f(x;\theta) - y)^2$ (`reluLoss`) have exact gradients:
  - $\nabla \mathcal{L}(\theta) = (s(\theta) - y)(x, 1)$ for $s(\theta) > 0$
    (`hasGradientAt_reluLoss_of_pos`, `gradient_reluLoss_of_pos`);
  - $\nabla \mathcal{L}(\theta) = (0, 0)$ for $s(\theta) < 0$
    (`hasGradientAt_reluLoss_of_neg`, `gradient_reluLoss_of_neg`).
- **Boundary crossings and Theorem 1 (Figure 1)**:
  For any $\theta_0$ on the activation boundary $s(\theta_0) = 0$ and $\varepsilon > 0$, the probes
  $\theta^\pm(\varepsilon) = \theta_0 \pm \varepsilon(x, 1)$ (`thetaMinus`, `thetaPlus`) satisfy
  $$\frac{\|\nabla \mathcal{L}(\theta^+(\varepsilon)) - \nabla \mathcal{L}(\theta^-(\varepsilon))\|}{\|\theta^+(\varepsilon) - \theta^-(\varepsilon)\|} = \frac{\big|\varepsilon \|(x, 1)\|^2 - y\big|}{2\varepsilon} \xrightarrow{\varepsilon \downarrow 0} +\infty$$
  for any $y \neq 0$ (`grad_diff_quotient_thetaPlus_thetaMinus`, `tendsto_grad_diff_quotient_atTop`),
  ruling out any global Lipschitz constant $L$ for $\theta \mapsto \nabla \mathcal{L}(\theta)$,
  any Fréchet differentiability at boundary points, global $C^2$ regularity, or any globally
  bounded-Hessian proxy
  (`not_isGloballyGradLipschitzWith_reluLoss`, `not_isGloballyGradLipschitzWith_reluLoss_of_ne_zero`,
  `not_exists_isGloballyGradLipschitzWith_reluLoss`, `not_exists_lipschitzWith_gradient_reluLoss`,
  `not_differentiableAt_reluLoss_of_mem_activationBoundary`, `not_contDiff_two_reluLoss`,
  `not_exists_uniform_hessian_bound_reluLoss`).
- **Local smoothness, width-$m$ two-layer, and arbitrary-depth multi-layer extensions (Remark 1)**:
  On each fixed activation region $\{s > 0\}$ and $\{s < 0\}$, $\nabla \mathcal{L}$ is globally
  Lipschitz with constants $\|(x, 1)\|^2 = x^2 + 1$ and $0$ respectively
  (`lipschitzOnWith_gradient_reluLoss_activeRegion`,
  `lipschitzOnWith_gradient_reluLoss_inactiveRegion`). In a width-$m$ two-layer ReLU network
  $f(x;\Theta) = \sum_{j=1}^m v_j \sigma(w_j x + b_j)$, crossing the $i$-th hidden neuron's
  activation boundary rules out global $L$-smoothness both along its parameter slice
  (`not_isGloballyGradLipschitzWith_multiNeuronReluLoss`) and on the full joint parameter space
  $\mathbb{R}^{m \times 2}$ (`not_isGloballyGradLipschitzWith_multiNeuronReluLossFull`).
  More generally, for any hidden-layer count $D + 1 \ge 1$ (total depth $D + 2 \ge 2$) and any
  positive widths `d : Fin (D + 3) → ℕ`:
  - **Affine multi-layer ReLU networks** (`deepReluModel`, `deepReluLoss`): for any input `x` and
    nonzero target `y ≠ 0`, `deepReluLoss d x y` fails to be differentiable at an explicit
    activation-boundary point (`not_differentiableAt_deepReluLoss_boundary`), exhibits explicit
    $O(\varepsilon)$-separated smooth probes with an $O(1)$ gradient jump and diverging difference
    quotient (`exists_deepReluLoss_boundary_probes`), has no finite global gradient Lipschitz
    constant (`not_isGloballyGradLipschitzWith_deepReluLoss`,
    `not_exists_isGloballyGradLipschitzWith_deepReluLoss`), and admits no everywhere-differentiable
    bounded-Hessian proxy (`not_exists_uniform_hessian_bound_deepReluLoss`).
  - **Bias-free (homogeneous) multi-layer ReLU networks** (`deepReluWeightsModel`,
    `deepReluWeightsLoss`): for any nonzero input `x ≠ 0` and nonzero target `y ≠ 0`, the same
    boundary non-differentiability, $O(\varepsilon)$ probe gradient jump, absence of global
    $L$-smoothness, and absence of a bounded-Hessian proxy hold on the weight-only parameter space
    (`not_differentiableAt_deepReluWeightsLoss_boundary`,
    `exists_deepReluWeightsLoss_boundary_probes`,
    `not_isGloballyGradLipschitzWith_deepReluWeightsLoss`,
    `not_exists_isGloballyGradLipschitzWith_deepReluWeightsLoss`,
    `not_exists_uniform_hessian_bound_deepReluWeightsLoss`).

### 2. Divergence of Smooth Surrogate Lipschitz Constants (Section 3.3)

- **Surrogate Hessian operator norm (Equation (3.4))**:
  For any $C^2$ surrogate activation $\sigma_\beta : \mathbb{R} \to \mathbb{R}$ and surrogate loss
  $\mathcal{L}_\beta(\theta) = \frac{1}{2}(\sigma_\beta(wx + b) - y)^2$ (`surrogateLoss`), the
  Fréchet derivative of $\nabla \mathcal{L}_\beta$ is
  $$\nabla^2 \mathcal{L}_\beta(\theta) = \Big((\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)\Big)(x, 1)(x, 1)^\top$$
  (`fderiv_gradient_surrogateLoss`) with exact operator norm
  $\|\nabla^2 \mathcal{L}_\beta(\theta)\| = |(\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)| \, \|(x, 1)\|^2$
  (`norm_fderiv_gradient_surrogateLoss`, `hessian_norm_lower_bound_of_nonneg`,
  `hessian_norm_lower_bound_of_abs_deriv_le_one`,
  `exists_softplus_counterexample_eq_hess_lower`).
- **Proposition 1**:
  For any family $\{\sigma_\beta\}$ of $C^2$ activations converging pointwise to $\sigma$ with
  $\sup_{u \in \mathbb{R}} |\sigma_\beta'(u)| \le 1$ and fixed $x \neq 0$, $y \neq 0$, there exist
  points $u_\beta \to 0$ with $|\sigma_\beta''(u_\beta)| \to \infty$
  (`exists_tendsto_zero_and_second_deriv_atTop`), forcing any global Lipschitz constants $L_\beta$
  of $\nabla \mathcal{L}_\beta$ to satisfy $L_\beta \to \infty$
  (`tendsto_surrogate_lipschitz_atTop_nat`, `tendsto_surrogate_lipschitz_atTop_real`).
  The softplus family $\sigma_\beta(u) = \beta^{-1}\log(1 + e^{\beta u})$ satisfies all hypotheses
  jointly with explicit global smoothness constant
  $(2 + \frac{\log 2}{4} + \frac{|y|\beta}{4})\|(x, 1)\|^2$
  (`isGloballyGradLipschitzWith_surrogateLoss_softplus`, `exists_softplus_witness_prop1`,
  `tendsto_softplus_lipschitz_atTop`).

### 3. Nonsmooth Contraction Criterion via Clarke Generalized Jacobians (Section 3.4)

- **Vector-valued Clarke mean value inequality, Assumption 1, and Proposition 2**:
  For any map $T : E \to F$ between finite-dimensional real normed spaces that is locally Lipschitz
  along $[\theta, \theta']$,
  $$\|T(\theta) - T(\theta')\| \le \left(\sup_{z \in [\theta, \theta']} \sup_{A \in \partial_C T(z)} \|A\|\right) \|\theta - \theta'\|$$
  (`exists_mem_segment_clarkeJacobian_norm_sub_le`, `norm_sub_le_clarkeJacobianNormSup_segment`).
  Under Assumption 1 (`HasUniformClarkeJacobianBound T D ρ`) on a convex region $\mathcal{D}$,
  $\|T(\theta) - T(\theta')\| \le \rho \|\theta - \theta'\|$ for all $\theta, \theta' \in \mathcal{D}$
  (`norm_sub_le_of_convex`) and $\|\theta_t - \theta_t'\| \le \rho^t \|\theta_0 - \theta_0'\|$
  whenever both trajectories remain in $\mathcal{D}$ (`norm_iterate_sub_le_of_convex`,
  `norm_trajectory_sub_le_of_convex`, `tendsto_norm_trajectory_sub_zero_of_convex`).
  Non-vacuity with strict contraction $\rho = 1/2 < 1$ is witnessed on a two-datum ReLU empirical
  risk in $\mathbb{R}^2$ (`exists_relu_strict_contraction_witness_prop2`).
