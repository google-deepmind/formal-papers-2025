# Formalization of `arXiv:2508.20290v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pengcheng Xie, Zihao Zhou, and Zijian Zhou, *Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network Approximation* ([`arXiv:2508.20290v1`](https://arxiv.org/abs/2508.20290)), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalized source: Pengcheng Xie, Zihao Zhou, and Zijian Zhou, *Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network Approximation*, [`arXiv:2508.20290v1`](https://arxiv.org/abs/2508.20290) (`ex_article.tex`).

All items below describe statement discrepancies in the compiled source preprint (`ex_article.tex`) that require explicit hypotheses or refined formulas to hold mathematically. Every discrepancy is accompanied by a compiling counterexample on genuine mathematical carriers in [`Papers/arxiv_2508_20290/Errata.lean`](Papers/arxiv_2508_20290/Errata.lean) and a amended theorem in [`Papers/arxiv_2508_20290/ValueChangeProps.lean`](Papers/arxiv_2508_20290/ValueChangeProps.lean) or [`Papers/arxiv_2508_20290/IVCDistance.lean`](Papers/arxiv_2508_20290/IVCDistance.lean).

### 1. Right-Hand Scale Derivative Proposition (`ex_article.tex:223-225`)

- **Compiled statement**: *"If $f(x) \in \mathcal{C}^1$, Then $\frac{\partial \texttt{VC}_L(f, x_0)}{\partial L}\big|_{L^+, L=0} = \frac{df(x_0)}{dx}$."*
- **Note**:
  1. **Missing absolute value**: Since $\texttt{VC}_L(f, x_0) \ge 0$ for all $L \ge 0$ and $\texttt{VC}_0(f, x_0) = 0$, the right-hand derivative at $L = 0$ is always nonnegative and equals $\lvert f'(x_0) \rvert$, not $f'(x_0)$ when $f'(x_0) < 0$ (in the proof at `ex_article.tex:242`, $\lvert f'(x_0)(y - x_0) + o(y - x_0) \rvert$ is bounded above by $f'(x_0)$ without absolute value).
  2. **Boundary behavior**: Definition `\label{VC}` (`ex_article.tex:212-215`) intersects $[x_0 - L/2, x_0 + L/2]$ with $\Omega = [a, b]$. At an endpoint $x_0 = a$ or $x_0 = b$ ($a < b$), the intersected interval has length $L/2$ for small $L > 0$, yielding right-hand derivative $\lvert f'(x_0) \rvert / 2$ rather than $\lvert f'(x_0) \rvert$.
- **Counterexample and formalization**:
  - [`counterexample_deriv_neg_slope`](Papers/arxiv_2508_20290/Errata.lean) shows $f(x) = -x$ on $[0, 2]$ at $x_0 = 1$ has $f'(1) = -1$ whereas the right-hand derivative of $L \mapsto \texttt{VC}_L(f, 1)$ at $L = 0$ is $1$.
  - [`counterexample_deriv_boundary`](Papers/arxiv_2508_20290/Errata.lean) shows $f(x) = x$ on $[0, 2]$ at $x_0 = 0$ has $f'(0) = 1$ whereas the right-hand derivative of $L \mapsto \texttt{VC}_L(f, 0)$ at $L = 0$ is $1/2$.
  - [`hasDerivWithinAt_valueChange_Ioi_zero_of_mem_Ioo`](Papers/arxiv_2508_20290/ValueChangeProps.lean), [`hasDerivWithinAt_valueChange_Ioi_zero_of_left_endpoint`](Papers/arxiv_2508_20290/ValueChangeProps.lean), and [`hasDerivWithinAt_valueChange_Ioi_zero_of_right_endpoint`](Papers/arxiv_2508_20290/ValueChangeProps.lean) establish the sharp formulas $\lvert f'(x_0) \rvert$ on $(a, b)$ and $\lvert f'(x_0) \rvert / 2$ at $x_0 \in \{a, b\}$ for any function differentiable at $x_0$.

### 2. Unqualified Scale Domain for $f(x) = x - 1$ (`ex_article.tex:269`)

- **Compiled statement**: *"For instance, in the case of a fundamental one-dimensional linear function $f(x) = x - 1$, the $\texttt{VC}$ value is equal to $L$ for any given interval and $L$ value."*
- **Note**: On a bounded interval $\Omega = [a, b]$, $\texttt{VC}_L(f, x)$ intersects $[x - L/2, x + L/2]$ with $[a, b]$, so $\texttt{VC}_L(f, x) = L$ holds if and only if $[x - L/2, x + L/2] \subseteq [a, b]$ (with $L \ge 0$); in general $\texttt{VC}_L(f, x) = \max(0, \min(b, x + L/2) - \max(a, x - L/2))$.
- **Counterexample and formalization**:
  - [`counterexample_linear_sub_one_large_scale`](Papers/arxiv_2508_20290/Errata.lean) shows that on $[0, 1]$ with $L = 10$ at $x = 1/2$, $\texttt{VC}_{10}(f, 1/2) = 1 \ne 10$.
  - [`valueChange_linear_sub_one_of_subset`](Papers/arxiv_2508_20290/ValueChangeProps.lean) and [`valueChange_linear_sub_one_eq`](Papers/arxiv_2508_20290/ValueChangeProps.lean) formalize both the interior equality and the exact general formula.

### 3. Point-Mass Law vs. Lebesgue Density for $f(x) = x - 1$ (`ex_article.tex:312`)

- **Compiled statement**: *"For example, considering a linear function $f(x) = x - 1$, which satisfies $VC_L = L$, the $\texttt{VC Density}$ function $F_{\texttt{VC}_L(f, \bm{x})}(\texttt{VC}_L = L)$ is $1$, and it is $0$ for all other $\texttt{VC}$ values."*
- **Note**: A function on $[0, \infty)$ taking value $1$ at a single point $t = L$ and $0$ elsewhere integrates to $0$ under Lebesgue measure and therefore cannot satisfy Definition `\label{LCDF}` (`ex_article.tex:295-300`), which requires $\Pr[a \le vc_L \le b] = \int_a^b F(t)\,dt$; instead, a constant random variable $vc_L \equiv L$ has Dirac pushforward law $\delta_L$, which is singular with respect to Lebesgue measure.
- **Formalization**: [`counterexample_linear_vc_dirac_no_pdf`](Papers/arxiv_2508_20290/Errata.lean) proves that on $[0, 2]$ with $L = 1$ under the uniform probability measure on $[1/2, 3/2]$, the pushforward law of $\texttt{VC}_1(f, \cdot)$ is $\delta_1$ and admits no Lebesgue density `HasVCDensity`.

### 4. Symmetric Invariance Without Domain Symmetry (`ex_article.tex:415-420`)

- **Compiled statement**: *"If a function $f(\bm{x})$ is symmetric with respect to $\bm{x} = \bm{d} \in \mathbb{R}^n$, then $\texttt{VC}_L(f, \bm{x}) = \texttt{VC}_L(f, 2\bm{d} - \bm{x})$."*
- **Note**: Definition `\label{VC}` takes the supremum over $\Omega \cap \prod_{i=1}^n [x_i - L/2, x_i + L/2]$. When $\Omega = \prod_{i=1}^n [a_i, b_i]$ is not invariant under $\bm{y} \mapsto 2\bm{d} - \bm{y}$ (i.e., $a_i + b_i \ne 2 d_i$), the sliced domains at $\bm{x}$ and $2\bm{d} - \bm{x}$ need not correspond under reflection.
- **Counterexample and formalization**:
  - [`counterexample_symmetry_asymmetric_box`](Papers/arxiv_2508_20290/Errata.lean) exhibits $f(y) = (y - 1)^2$ on $\Omega = [0, 3]$ with $d = 1$, $L = 2$, and $x = 2$ ($2d - x = 0$), where $\texttt{VC}_2(f, 2) = 4 \ne 1 = \texttt{VC}_2(f, 0)$.
  - [`anisoValueChange_symmetric`](Papers/arxiv_2508_20290/ValueChangeProps.lean) and [`valueChange_symmetric`](Papers/arxiv_2508_20290/ValueChangeProps.lean) prove symmetry under the box-symmetry condition $\forall i, a_i + b_i = 2 d_i$.

### 5. Global vs. Domain-Restricted Equality in $\texttt{Dist}_{\texttt{IVC}}$ Definiteness (`ex_article.tex:724, 740`)

- **Compiled statement**: *"$\texttt{Dist}_{\texttt{IVC}}(f_1, f_2) = 0$ if and only if $f_1 = f_2 + C$, where $C$ is a constant."* (Furthermore, `ex_article.tex:740` drops the constant $+ C$ in the proof and asserts $f_1(\bm{x}) = f_2(\bm{x})$.)
- **Note**: Because $\texttt{Dist}_{\texttt{IVC}}(f_1, f_2)$ integrates $\texttt{VC}_L(f_1 - f_2, \bm{x})$ over $\bm{x} \in \Omega$ and $L \in [L_{\min}, L_{\max}]$, vanishing of $\texttt{Dist}_{\texttt{IVC}}(f_1, f_2)$ (for continuous $f_1, f_2$, $a_i < b_i$, and $0 \le L_{\min} < L_{\max}$) characterizes $f_1(\bm{x}) = f_2(\bm{x}) + C$ for all $\bm{x} \in \Omega$, rather than globally on all of $\mathbb{R}^n$.
- **Counterexample and formalization**:
  - [`counterexample_ivcDist_zero_global_const`](Papers/arxiv_2508_20290/Errata.lean) constructs continuous functions $f_1(y) = 0$ and $f_2(y) = \max(0, y - 1)$ on $\mathbb{R}^1$ with $\texttt{Dist}_{\texttt{IVC}}(f_1, f_2) = 0$ on $\Omega = [0, 1]$ ($[L_{\min}, L_{\max}] = [0, 1]$) that do not differ by a constant on $\mathbb{R}^1$.
  - [`ivcDist_eq_zero_iff_exists_add_const`](Papers/arxiv_2508_20290/IVCDistance.lean) proves the exact equivalence $\texttt{Dist}_{\texttt{IVC}}(f_1, f_2) = 0 \iff \exists C \in \mathbb{R}, \forall \bm{x} \in \Omega, f_1(\bm{x}) = f_2(\bm{x}) + C$.

## Source & Attribution

- **Title**: *Objective Value Change and Shape-Based Accelerated Optimization for the Neural Network Approximation*
- **Author(s)**: Pengcheng Xie, Zihao Zhou, Zijian Zhou
- **Copyright**: Copyright © 2025 Pengcheng Xie, Zihao Zhou, Zijian Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20290 (`arXiv:2508.20290v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This development formalizes all mathematical definitions, propositions, theorems, concrete analytical examples, and pre-processing framework properties in `ex_article.tex` (`arXiv:2508.20290v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms:

- **Definitions (`Defs.lean`)**: Axis-aligned domain boxes `closedBox`, centered scale boxes `localBox`, anisotropic and isotropic Value Change (`anisoValueChange`, `valueChange`), Integral Value Change (`integralVC`), the `IVC` distance (`ivcDist`), and the `VC` probability density predicate and density ratio (`HasVCDensity`, `vcDensityRatio`).
- **Properties & Concrete Examples (`ValueChangeProps.lean`)**: Global oscillation upper bounds, affine invariance (`VC_L(κ f + c, x) = |κ| VC_L(f, x)`), `IsLUB` supremum characterization and uniqueness, box-symmetric spatial invariance, the 1D right-hand scale derivative formula at `L = 0` (`|f'(x₀)|` in the interior `(a, b)` and `|f'(x₀)| / 2` at endpoints `a, b`), exact evaluations for `f(x) = x - 1`, Example 1 (`κ(x + y + z)` on `[-1, 1]^3`), and Example 2 (piecewise linear objectives on `[-2, 2]`).
- **Analytic & Metric Structure of `Dist_IVC` (`IVCDistance.lean`)**: Joint uniform continuity and Lebesgue integrability of `valueChange` and `integralVC` for continuous functions on `closedBox a b`, the four distance properties of `ivcDist` (nonnegativity and finiteness, definiteness modulo additive constants on `closedBox a b`, symmetry, and the triangle inequality), the induced `PseudoMetricSpace` on `BoxContinuous a b` and `MetricSpace` on its quotient modulo constants, and the strict `Dist_IVC` ordering for Example 3.
- **Reduced-Order VC, Algorithm 1 (`VCP-NN` / `VCP-obj`), and Non-Vacuity (`AlgorithmsAndExamples.lean`)**: Equivalence of spatial reduced-order `VC` with zero-temporal-scale anisotropic `VC`, inactive-neuron first-hidden-layer width expansion on feedforward networks `NeuralNetwork.ANN` preserving exact network realization and `Dist_IVC` (`VCP-NN`), surrogate residual-shift identities (`VCP-obj` and the Section 6.1 `g_n` vs. `g_n / 2` comparison), MSE loss correspondence via `NeuralNetwork.dataLoss`, and non-degenerate witnesses on `[-1, 1]^3` and `[0, L]`.
- **Source Discrepancy Counterexamples (`Errata.lean`, `## Formalization Notes`)**: Compiling counterexamples on genuine carriers for the unqualified boundary and domain hypotheses in `ex_article.tex`.

Empirical Adam/SGD/L-BFGS training trajectories, kernel density estimation plots, and numerical fluid-simulation benchmarks in Sections 4 and 6 are experimental illustrations rather than mathematical theorems and are outside the theorem scope.

## Module Map

- [`Papers/arxiv_2508_20290.lean`](Papers/arxiv_2508_20290/) — Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2508_20290/Defs.lean`](Papers/arxiv_2508_20290/Defs.lean) — Core definitions of `closedBox`, `localBox`, `anisoValueChange`, `valueChange`, `integralVC`, `ivcDist`, `HasVCDensity`, and `vcDensityRatio`.
- [`Papers/arxiv_2508_20290/ValueChangeProps.lean`](Papers/arxiv_2508_20290/ValueChangeProps.lean) — Boundedness, affine invariance, uniqueness, symmetric invariance, 1D right-hand scale derivatives, and Examples 1–2.
- [`Papers/arxiv_2508_20290/IVCDistance.lean`](Papers/arxiv_2508_20290/IVCDistance.lean) — Continuity, integrability, the four metric properties of `ivcDist`, quotient `MetricSpace` modulo constants, and Example 3.
- [`Papers/arxiv_2508_20290/AlgorithmsAndExamples.lean`](Papers/arxiv_2508_20290/AlgorithmsAndExamples.lean) — Reduced-order `VC`, `VCP-NN` inactive-neuron expansion, `VCP-obj` surrogate residual shifts, FCNN MSE loss, and non-vacuity witnesses.
- [`Papers/arxiv_2508_20290/Errata.lean`](Papers/arxiv_2508_20290/Errata.lean) — Concrete counterexamples to unqualified statements in `ex_article.tex`.
- `## Formalization Notes` — Detailed summary of source statement discrepancies and their repairs.
