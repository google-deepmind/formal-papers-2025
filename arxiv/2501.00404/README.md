# Formalization of *Efficient Implementation of Third-Order Tensor Methods with Adaptive Regularization for Unconstrained Optimization*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Coralia Cartis, Raphael Hauser, Yang Liu, Karl Welzel, and Wenqi Zhu, *Efficient Implementation of Third-Order Tensor Methods with Adaptive Regularization for Unconstrained Optimization* (`arXiv:2501.00404v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Coralia Cartis, Raphael Hauser, Yang Liu, Karl Welzel, and Wenqi Zhu, *Efficient Implementation of Third-Order Tensor Methods with Adaptive Regularization for Unconstrained Optimization* (`arXiv:2501.00404v3`, DOI: `10.1007/s12532-026-00313-6`).

### 1. Sign in the Interpolation Constraint for $f(\mathbf{x}_k + \mathbf{s}_k) < t_k(\mathbf{s}_k)$

- **Compiled location**: `ARp.tex`, Section 3.1 (line 511, Eq. (17), the $f(\mathbf{x}_k + \mathbf{s}_k) < t_k(\mathbf{s}_k)$ polynomial constraint).
- **Printed statement**: In the extremely successful regime $f(\mathbf{x}_k + \mathbf{s}_k) < t_k(\mathbf{s}_k)$, the polynomial reformulation of the decrease condition
  $$m_{\rightarrow,\sigma}(\alpha) - t_{\rightarrow}(\alpha) \le \beta\bigl(m_k(\mathbf{s}_k) - t_k(\mathbf{s}_k)\bigr)$$
  is printed as
  $$\frac{1}{p+1} t'_{\rightarrow}(\alpha)\alpha - \beta\bigl(m_k(\mathbf{s}_k) - t_k(\mathbf{s}_k)\bigr) \le 0.$$
- **Note**: Substituting the stationarity identity $m_{\rightarrow,\sigma}(\alpha) = t_{\rightarrow}(\alpha) - \frac{1}{p+1} t'_{\rightarrow}(\alpha)\alpha$ (stated on line 507) into $m_{\rightarrow,\sigma}(\alpha) - t_{\rightarrow}(\alpha)$ yields $-\frac{1}{p+1} t'_{\rightarrow}(\alpha)\alpha$, so the constraint is
  $$-\frac{1}{p+1} t'_{\rightarrow}(\alpha)\alpha - \beta\bigl(m_k(\mathbf{s}_k) - t_k(\mathbf{s}_k)\bigr) \le 0.$$
  Because $t'_{\rightarrow}(\alpha) \le 0$ on the feasible set (line 502) and $m_k(\mathbf{s}_k) - t_k(\mathbf{s}_k) = \frac{\sigma_k}{p+1}\|\mathbf{s}_k\|^{p+1} > 0$ whenever $\sigma_k > 0$ and $\mathbf{s}_k \neq \mathbf{0}$, the printed plus-sign inequality is automatically satisfied for every feasible $\alpha > 0$ and imposes no upper bound on $\sigma$.
- **Lean witness & repair** ([`InterpolationUpdate.lean`](Papers/arxiv_2501_00404/InterpolationUpdate.lean)):
  - `interp_fltt_printed_sign_trivial` and `interp_fltt_sign_discrepancy_example` prove that the printed inequality holds vacuously on all feasible $\alpha$ even when the true constraint fails (for example, $t_{\rightarrow}(\alpha) = -\alpha$, $p = 2$, $\Delta = m_k(\mathbf{s}_k) - t_k(\mathbf{s}_k) = 1$, $\beta = 1/100$, $\alpha = 1$).
  - `interp_successful_fltt_constraint_iff`, `interpSuccFeasible`, `interpUpdateStep`, and `interpPlusStep` formalize the derived minus-sign inequality.

### 2. Boundary Case $\sigma = 0$ with Singular Positive Semidefinite Hessian in Theorem 4.6

- **Compiled location**: `ARp.tex`, Theorem 4.6 (line 725), and `appendix.tex`, Appendix B.2 (lines 233–263).
- **Printed statement**: Theorem 4.6 states that for a quadratic polynomial $t : \mathbb{R}^n \to \mathbb{R}$ with $\nabla t(\mathbf{0}) \neq \mathbf{0}$ and $m_\sigma(\mathbf{s}) = t(\mathbf{s}) + \frac{\sigma}{3}\|\mathbf{s}\|^3$, *every* global minimizer of $m_\sigma$ for *any* $\sigma \ge 0$ is a persistent regularized minimizer of $t$.
- **Note**:
  - For every $\sigma > 0$, the statement holds unconditionally (`ar2_global_min_persistent_of_pos`), and at $\sigma = 0$ it also holds whenever the Hessian $\mathbf{H} = \nabla^2 t(\mathbf{0})$ is positive definite (`ar2_global_min_persistent_zero_of_posDef`).
  - At $\sigma = 0$, if $\mathbf{H} \succeq 0$ is singular ($\lambda_{\min}(\mathbf{H}) = 0$) and $\mathbf{g} = \nabla t(\mathbf{0}) \in \mathrm{range}(\mathbf{H})$, the global minimizers of $m_0 = t$ form the entire affine subspace $-\mathbf{H}^+\mathbf{g} + \ker\mathbf{H}$. For every $\sigma > 0$, any stationary point of $m_\sigma$ satisfies $(\mathbf{H} + \sigma\|\mathbf{s}\|\mathbf{I})\mathbf{s} = -\mathbf{g}$ and therefore lies in $\mathrm{range}(\mathbf{H}) = (\ker\mathbf{H})^\perp$. By continuity of any minimizer curve as $\sigma \to 0^+$, only the minimum-norm global minimizer $\mathbf{s}_* = -\mathbf{H}^+\mathbf{g} \in (\ker\mathbf{H})^\perp$ lies on a persistent minimizer curve; every other global minimizer $\mathbf{s}_* = -\mathbf{H}^+\mathbf{g} + \mathbf{v}$ with $\mathbf{v} \in \ker\mathbf{H} \setminus \{\mathbf{0}\}$ is non-persistent. (In `appendix.tex` lines 255 and 260, the pseudoinverse limit also writes $(\mathbf{H} - \lambda_* \mathbf{I})^\dagger$ instead of $(\mathbf{H} + \lambda_* \mathbf{I})^\dagger$ from line 252.)
- **Lean witness & repair** ([`PersistentMinimizersAR2.lean`](Papers/arxiv_2501_00404/PersistentMinimizersAR2.lean)):
  - `ar2_global_min_zero_singular_counterexample` constructs an explicit counterexample in $\mathbb{R}^2$ with $\mathbf{H} = \mathrm{diag}(1, 0)$, $\mathbf{g} = (-1, 0)^\top$, and $\sigma = 0$, where $\mathbf{s}_* = (1, 1)^\top$ is a global minimizer of $m_0$ that is not persistent.
  - `ar2_global_min_persistent_zero_iff` and `ar2_global_min_persistent` state the exact characterization: for $\sigma > 0$ every global minimizer is persistent, while at $\sigma = 0$ a global minimizer $\mathbf{s}_*$ is persistent if and only if $\mathbf{s}_* \in (\ker\mathbf{H})^\perp$ (equivalently $\mathbf{s}_* = -\mathbf{H}^+\mathbf{g}$).

### 3. Shift Offset in the $y \le 0$ Branch of the Slalom Test Function

- **Compiled location**: `appendix.tex`, Appendix A.4 (line 152, the slalom function).
- **Printed statement**:
  $$f_{\mathrm{slalom}}(x, y) = r x + \begin{cases} g\bigl(x + 1 - 2\lfloor (x + 1)/2 \rfloor, y\bigr) + 2\lfloor (x + 1)/2 \rfloor & y \le 0, \\ g\bigl(x - 2\lfloor x/2 \rfloor - 1, y\bigr) + 2\lfloor x/2 \rfloor + 1 & y \ge 0, \end{cases}$$
  accompanied by the statement that $f_{\mathrm{slalom}}$ is continuous everywhere and three times continuously differentiable everywhere except along $y = 0$ (lines 149 and 157).
- **Note**: In the $y \le 0$ branch, $x + 1 - 2\lfloor (x + 1)/2 \rfloor$ ranges over $[0, 2)$ rather than $[-1, 1]$ (where $g(\cdot, y)$ is constructed to transition between $-1$ and $1$; for instance, at $x = 1/2$ the first argument is $3/2 \notin [-1, 1]$). Along $y = 0$, the printed $y \le 0$ branch evaluates at $(0, 0)$ to $g(1, 0) + 0 = 1$, whereas the $y \ge 0$ branch evaluates to $g(-1, 0) + 1 = 0$, producing a jump discontinuity across $y = 0$.
- **Lean witness & repair** ([`SlalomHairpin.lean`](Papers/arxiv_2501_00404/SlalomHairpin.lean)):
  - `slalom_printed_y0_discrepancy` proves that the literal printed definition `fSlalom` has mismatched branch values at $(0, 0)$ (`1` vs `0`) and is not continuous at $(0, 0)$.
  - `fSlalomCorrected` omits the inner $+1$ in the first argument of $g$ for $y \le 0$, yielding $g(x - 2\lfloor (x + 1)/2 \rfloor, y) + 2\lfloor (x + 1)/2 \rfloor$, which keeps the shifted argument in $[-1, 1)$, matches $r x + h_2(x)$ on both sides of $y = 0$ (`slalom_corrected_branches_agree_at_zero`, `fSlalomCorrected_continuous`), and is $C^3$ on $\{y \neq 0\}$ (`fSlalomCorrected_contDiffOn_ne_zero`).

### 4. Definition 4.2 Parameter Domain Alignment ($\sigma > 0$ vs. $\sigma \ge 0$)

- **Compiled location**: `ARp.tex`, Definition 4.2 (Regularized minimizer), Definition 4.3 (Minimizer curve), and Theorem 4.6.
- **Printed statement**: Definition 4.2 defines a regularized minimizer as a local minimizer of $m_{t,\sigma}$ for some $\sigma > 0$, whereas Definition 4.3 takes the parameter domain $I \subset \mathbb{R}_{\ge 0}$ and asserts that the image of every minimizer curve lies in the set of regularized minimizers (and Theorem 4.6 quantifies over $\sigma \ge 0$).
- **Lean witness & repair** ([`PersistentMinimizers.lean`](Papers/arxiv_2501_00404/PersistentMinimizers.lean)):
  - `IsPosRegMinimizer` formalizes the literal $\sigma > 0$ condition of Definition 4.2, while `IsRegMinimizer` formalizes the $\sigma \ge 0$ condition.
  - `def1_pos_strict_vs_nonneg_counterexample` proves that the two notions separate on a minimizer curve defined on $[0, \infty)$: for $t(s) = \frac{1}{2}s^2 - s$ and $p = 2$, the curve $\sigma \mapsto 2 / (1 + \sqrt{1 + 4\sigma})$ passes through $s = 1$ at $\sigma = 0$, where `IsRegMinimizer t 2 1` holds but `¬ IsPosRegMinimizer t 2 1`.
  - The formalization uses `IsRegMinimizer` consistently so that `image_subset_isRegMinimizer` and `exists_maximal_minimizerCurve_of_isRegMinimizer` hold without excluding $\sigma = 0$.

## Source & Attribution

- **Title**: *Efficient Implementation of Third-Order Tensor Methods with Adaptive Regularization for Unconstrained Optimization*
- **Author(s)**: Coralia Cartis, Raphael Hauser, Yang Liu, Karl Welzel, Wenqi Zhu
- **Copyright**: Copyright © 2025 Coralia Cartis, Raphael Hauser, Yang Liu, Karl Welzel, Wenqi Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00404 (`arXiv:2501.00404v3`); DOI: https://doi.org/10.1007/s12532-026-00313-6; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all mathematical definitions, algorithmic update procedures, theorems, corollaries, examples, remarks, and test-function constructions in `arXiv:2501.00404v3` (`main.tex`, `ARp.tex`, and `appendix.tex`), including self-contained spectral proofs of Cartis–Gould–Toint (2022) Theorems 8.2.8 and 8.2.3 used in the AR2 global minimizer persistence theorem. Empirical runtime/evaluation benchmarks and performance-profile plots (Sections 2.1, 3.2, 4.4, 5.1, 6, 7, and Appendix C–F) are experimental numerical studies rather than mathematical theorems; the analytical benchmark objectives defined in Appendix A are formalized in `TestFunctions.lean` and `SlalomHairpin.lean`.
- **Statement Discrepancies**: Three minor formula/boundary discrepancies and one parameter-domain convention alignment in `arXiv:2501.00404v3` (the sign of the first-derivative term in the `f < t` interpolation constraint, the $\sigma = 0$ singular-Hessian case in Theorem 4.6, the periodic shift in the $y \le 0$ branch of the slalom test function, and the Definition 4.2 $\sigma > 0$ vs. $\sigma \ge 0$ alignment) are documented with explicit counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| File | Summary of Formalized Contents | Source Correspondence |
|:--- |:--- |:--- |
| [`Models.lean`](Papers/arxiv_2501_00404/Models.lean) | $p$-th order Taylor model, $(p+1)$-st order regularized model, exact gradients, termination criteria (`TC.a`, `TC.r`, `TC.g`), Taylor $\sigma_0$ Lipschitz bound, overestimate/decrease remarks, and Example 4.1 | `ARp.tex` (Section 1 Taylor/regularized models, `TC.a`/`TC.r`, Section 2 $\sigma_0$ bound, Example 4.1, Remarks); `appendix.tex` (`TC.g`) |
| [`InterpolationUpdate.lean`](Papers/arxiv_2501_00404/InterpolationUpdate.lean) | Ray Taylor and degree-$(p+1)$ interpolating polynomials, $(\alpha, \sigma)$ optimization equivalence, derivative monotonicity, relaxed directional pre-rejection, and Simple, Interp, Interp$^+$, and BGMS update steps | `ARp.tex` (Simple, Interpolation, and Pre-rejection procedures; Remark 4.11 `Interp^+`; ray Taylor model; BGMS update) |
| [`PersistentMinimizers.lean`](Papers/arxiv_2501_00404/PersistentMinimizers.lean) | Regularized minimizers, Zorn maximal minimizer curves, persistent/transient classification, and local characterization of persistent curves (Theorem 4.5) | `ARp.tex` (Defs. 4.2–4.4, Theorem 4.5); `appendix.tex` (Appendix B.1) |
| [`CubicSubproblem.lean`](Papers/arxiv_2501_00404/CubicSubproblem.lean) | Exact spectral characterization of cubic-regularized quadratic global minimizers and secular curve Moore–Penrose pseudoinverse limit (CGT Theorems 8.2.8 & 8.2.3) | `appendix.tex` (Appendix B.2) |
| [`PersistentMinimizersAR2.lean`](Papers/arxiv_2501_00404/PersistentMinimizersAR2.lean) | AR1 unique globally persistent curve, AR2 descent property, and AR2 global minimizer persistence for $\sigma > 0$ and $\sigma = 0$ (Theorem 4.6 + singular counterexample) | `ARp.tex` (Theorem 4.6, AR1/AR2 persistence); `appendix.tex` (Appendix B.2) |
| [`OneDimPersistent.lean`](Papers/arxiv_2501_00404/OneDimPersistent.lean) | Univariate second-order critical polynomial, first/second-order optimality conditions, and interval characterization of persistent minimizers for $t'(0) < 0$ (Theorem 4.7) | `ARp.tex` (Theorem 4.7) |
| [`OneDimExamples.lean`](Papers/arxiv_2501_00404/OneDimExamples.lean) | Bounded $0$-persistent criterion (Corollary 4.8), reflection reduction for $t'(0) > 0$, and explicit fourth-degree polynomial discontinuity witness | `ARp.tex` (Corollary 4.8, Remarks, Figures 6–7); `appendix.tex` (Appendix B.3) |
| [`TestFunctions.lean`](Papers/arxiv_2501_00404/TestFunctions.lean) | Regularized third-order polynomial, multidimensional Rosenbrock, logistic nonlinear least-squares, and 1D $C^3$ Hermite step building blocks | `appendix.tex` (Appendices A.1–A.4) |
| [`SlalomHairpin.lean`](Papers/arxiv_2501_00404/SlalomHairpin.lean) | Two-dimensional piecewise $C^3$ hairpin turn and periodic slalom test functions, plus the $y = 0$ branch-shift discrepancy witness | `ARp.tex` (Example 1.1); `appendix.tex` (Appendix A.4, hairpin and slalom functions) |

## Building

```bash
lake build
```
