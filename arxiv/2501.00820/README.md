# Piecewise Linear Approximation and PID Control Optimization for Nonlinear Systems (`arXiv:2501.00820v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Vrabel, *Piecewise Linear Approximation and PID Control Optimization for Nonlinear Systems*
(`ms.tex`, `arXiv:2501.00820v2`, 1,489 compiled lines).

## Formalization Notes

Formalization notes for Robert Vrabel, *Piecewise Linear Approximation and PID Control Optimization for Nonlinear Systems*
(`ms.tex`, `arXiv:2501.00820v2`, 1,489 compiled lines). All
counterexamples and adjusted formulations below are formalized and verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 4 (`ms.tex`, lines 327–334): Lipschitz bound on simplicial interpolation slopes for $n \ge 2$

- **Compiled statement**: For a globally $L$-Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$
  and a simplicial partition $\{C_{h,i}\}$, `ms.tex` lines 327–334 assert that the gradient vector
  $a_{h,i} \in \mathbb{R}^n$ of the affine interpolant $\mathrm{Lin}_{h,i}(y) = a_{h,i} \cdot y + b_{h,i}$
  satisfies $\|a_{h,i}\| \le L$ for every $i = 1, \dots, h$, and hence
  $L_{\mathrm{pwl},h} = \max_i \|a_{h,i}\| \le L$.
- **Note**: In dimension $n = 1$, every nondegenerate $1$-simplex is an interval $[v_0, v_1]$,
  so $|a_{h,i}| = |f(v_1) - f(v_0)| / |v_1 - v_0| \le L$ holds unconditionally
  (`norm_simplexInterpGrad_le_of_one` and `lipschitzOn_pwl_one_of_finite_cover` in
  `Papers/arxiv_2501_00820/SimplexInterpolation.lean`). For every $n \ge 2$, however, the gradient
  norm of an affine interpolant on an $n$-simplex can exceed $L$ by a factor proportional to the
  simplex aspect ratio $\mathrm{AR}(s)$.
- **Counterexample**: `erratum_sec4_simplex_slope_gt_lipschitz`
  (`Papers/arxiv_2501_00820/SimplexInterpolation.lean`) constructs, for every $n \ge 2$, a smooth
  ($C^\infty$) globally $1$-Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$ on the standard
  $n$-simplex (`Affine.Simplex.stdEuclideanSimplex n`) whose affine interpolant gradient satisfies
  $\|a\| > 1$.
- **Formalization**: `norm_simplexInterpGrad_le_aspectRatio` and `norm_simplexInterpGrad_sub_grad_le`
  (`Papers/arxiv_2501_00820/SimplexInterpolation.lean`) establish $\|a\| \le L \cdot \mathrm{AR}(s)$
  and $\|a - \nabla f(c)\| = O(\mathrm{AR}(s) \cdot \mathrm{diam}(s))$ under uniform shape-regularity
  ($\mathrm{AR}(s_h) \le A$), which yields uniform gradient convergence
  (`tendsto_simplexInterpGrad`) and transfer-function convergence
  (`tendsto_pwlTransferFun_simplexInterpGrad` in `Papers/arxiv_2501_00820/TransferFunction.lean`).

### 2. Section 5 (`ms.tex`, lines 341–353): Omitted weighted growth condition $u \in \mathcal{C}_{\tilde L}$

- **Compiled statement**: The theorem statement at `ms.tex` lines 341–353 assumes only
  $u \in C(\mathbb{R} \to \mathbb{R})$ (omitting $u \in \mathcal{C}_{\tilde L}$) while asserting that
  the unique zero-initial-value solution satisfies $|y(t)| \le K e^{2\tilde L |t|}$ for some
  $K \ge 0$. In the proof (`ms.tex` lines 450, 460), the hypothesis $u \in \mathcal{C}_{\tilde L}$ is
  explicitly invoked so that the Picard operator maps $\mathcal{C}_{\tilde L}$ into itself.
- **Note**: Without the exponential growth condition $u \in \mathcal{C}_{\tilde L}$,
  solutions can grow super-exponentially and violate $|y(t)| \le K e^{2\tilde L |t|}$.
- **Counterexample**: `erratum_sec5_omitted_weighted_input_bound`
  (`Papers/arxiv_2501_00820/WeightedSpaceODE.lean`) exhibits $n = 1$, $f(y) = y$ ($L = 1$,
  $\tilde L = 1 > 0$), and $u(t) = (2t + 1) e^{t^2} - 1 \in C^\infty(\mathbb{R})$, whose unique
  zero-initial-value $C^1$ solution $y(t) = e^{t^2} - 1$ satisfies $u \notin \mathcal{C}_{\tilde L}$
  and violates $|y(t)| \le K e^{2\tilde L |t|} = K e^{2|t|}$ for every $K \in \mathbb{R}$.
- **Formalization**: `sec5_nonlinear_ode_existsUnique_bound`
  (`Papers/arxiv_2501_00820/WeightedSpaceODE.lean`) includes the explicit hypothesis
  `IsExpWeightedBound (2 * Ltilde) u` ($u \in \mathcal{C}_{\tilde L}$).

### 3. Section 5 (`ms.tex`, lines 341–353, proof lines 415, 481, 485): Degenerate case $n = 1, L = 0$ ($\tilde L = 0$)

- **Compiled statement**: With $\tilde L = \sqrt{n - 1 + L^2}$, the theorem at `ms.tex`
  lines 341–353 asserts $|y(t)| \le K e^{2\tilde L |t|}$ for all $n \ge 1$ and $L \ge 0$, and the
  proof (`ms.tex` lines 415, 481, 485) divides by $2\tilde L$.
- **Note**: When $n = 1$ and $L = 0$ (e.g., $y'(t) = u(t)$), $\tilde L = 0$, so $2\tilde L = 0$
  and the proof divides by zero; moreover, the exponential bound $|y(t)| \le K e^0 = K$ reduces to
  global boundedness on $\mathbb{R}$, which fails even for constant $u(t) = 1 \in \mathcal{C}_0$.
- **Counterexample**: `erratum_sec5_degenerate_zero_lip`
  (`Papers/arxiv_2501_00820/WeightedSpaceODE.lean`) exhibits $n = 1$, $f \equiv 0$ ($L = 0$,
  $\tilde L = 0$), and $u(t) = 1 \in \mathcal{C}_0$, whose unique zero-initial-value solution
  $y(t) = t$ violates $|y(t)| \le K$ for every $K \ge 0$.
- **Formalization**: `sec5_nonlinear_ode_existsUnique_bound`
  (`Papers/arxiv_2501_00820/WeightedSpaceODE.lean`) requires $0 < \tilde L$ (equivalently $1 < n$ or
  $0 < L$), while `existsUnique_scalar_ode_global` and
  `sec6_pwl_existsUnique_and_uniform_convergence` handle both $0 < \tilde L$ and $\tilde L = 0$ via
  global Picard existence and finite-horizon Grönwall bounds on $[0, T]$.

### 4. Section 8, Example 2 (`ms.tex`, line 1040): Asymptotic sign of $f(y) = 0.5 y + \ln(1 + y^2)$ as $|y| \to \infty$

- **Compiled statement**: `ms.tex` line 1040 states that $f(y) = 0.5 y + \ln(1 + y^2)$ satisfies
  "$f(y) \to \infty$ as $|y| \to \infty$".
- **Note**: While $f(y) \to +\infty$ as $y \to +\infty$ and $|f(y)| \to +\infty$ as
  $|y| \to \infty$, along $y \to -\infty$ the linear term $0.5 y$ dominates $\ln(1 + y^2)$, so
  $f(y) \to -\infty$ rather than $+\infty$.
- **Counterexample**: `tendsto_ex2Nonlin_atBot` and `not_tendsto_ex2Nonlin_cocompact_atTop`
  (`Papers/arxiv_2501_00820/ExampleTwo.lean`) prove `Tendsto ex2Nonlin atBot atBot` and
  `¬ Tendsto ex2Nonlin (cocompact ℝ) atTop`, whereas `tendsto_ex2Nonlin_atTop` and
  `tendsto_abs_ex2Nonlin_cocompact` establish $f(y) \to +\infty$ as $y \to +\infty$ and
  $|f(y)| \to +\infty$ as $|y| \to \infty$.

## Source & Attribution

- **Title**: *Piecewise Linear Approximation and PID Control Optimization for Nonlinear Systems*
- **Author(s)**: Robert Vrabel
- **Copyright**: Copyright © 2025 Robert Vrabel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00820v2 (`arXiv:2501.00820v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all theoretical results in Sections 2–7 (Banach Contraction
  Principle, differential Grönwall inequality, companion first-order ODE reduction, simplicial
  barycentric interpolation and second-order Hessian error bounds, Lipschitz constant analysis and
  aspect-ratio repairs, exponentially weighted Picard existence/uniqueness, uniform convergence of
  piecewise linearized solutions on $[0, T]$, one-sided Laplace transforms and the Initial-Value
  Theorem, open-loop and closed-loop PID transfer functions, and distributional closed-loop ODEs)
  together with the analytical and distributional results of Section 8 (Gaussian Dirac delta and
  doublet approximations, finite-horizon `ITAE + α·ISO` cost functionals, box-constrained PSO
  trajectories on $[0, 10]^3$ for Example 1 and $[0, 100]^3$ for Example 2, Example 1 damped
  harmonic step response and jump analysis, and Example 2 nonlinear plant
  $f(y) = 0.5 y + \ln(1 + y^2)$ with its 6-piece approximation).
  Empirical Python/PSO figure plots in Section 8 are covered via the underlying analytical
  formulas, cost functionals, and witness bounds rather than external numerical software runs.
- **Statement discrepancies**: Four compiled-source statement discrepancies are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2501_00820/Preliminaries.lean`: Banach Contraction Principle, differential Grönwall
  inequality (Theorem 2), and companion first-order reduction (Lemma 4).
- `Papers/arxiv_2501_00820/SimplexInterpolation.lean`: Barycentric coordinates, volume/determinant
  ratios, affine simplicial interpolation, Hessian error bound, $n = 1$ Lipschitz bound, $n \ge 2$
  counterexample (`erratum_sec4_simplex_slope_gt_lipschitz`), and sharp aspect-ratio bounds.
- `Papers/arxiv_2501_00820/WeightedSpaceODE.lean`: Exponentially weighted Banach space
  `ExpWeightedCont`, Picard contraction existence/uniqueness, Section 5 counterexamples
  (`erratum_sec5_omitted_weighted_input_bound`, `erratum_sec5_degenerate_zero_lip`), and Section 6
  quantitative Grönwall uniform convergence on $[0, T]$.
- `Papers/arxiv_2501_00820/LaplaceTransform.lean`: One-sided Laplace transform, derivative rules,
  Initial-Value Theorem (Equation (4)), and half-plane uniform convergence.
- `Papers/arxiv_2501_00820/TransferFunction.lean`: Open-loop piecewise linear and nonlinear transfer
  functions (Equation (7)), uniform convergence along simplicial gradients, and
  closed-loop PID transfer-function algebra.
- `Papers/arxiv_2501_00820/DistributionalPID.lean`: Tempered and classical distributional closed-loop
  PID differential equations (Equations (8) and (9)), jump bridge to
  `ODE.IsDistributionalDampedSecondOrderSol`, and Example 1 distributional witness.
- `Papers/arxiv_2501_00820/SimulationsAndPSO.lean`: Gaussian delta and doublet approximations,
  finite-horizon `ITAE + α·ISO` objective functionals, and box-constrained 30-particle PSO on
  $[0, 10]^3$ (Example 1) and $[0, 100]^3$ (Example 2).
- `Papers/arxiv_2501_00820/ExampleOne.lean`: Example 1 closed-loop transfer function, post-initial
  jump and rise slope (Remarks 4 and 5), closed-form damped harmonic step response, and
  distributional verification.
- `Papers/arxiv_2501_00820/ExampleTwo.lean`: Example 2 nonlinear plant $f(y) = 0.5 y + \ln(1 + y^2)$,
  asymptotic sign counterexample (`tendsto_ex2Nonlin_atBot`), 6-simplex interpolation on $[-3, 3]$,
  and rounded 6-piece approximation `ex2Lin6` with uniform error bound.
