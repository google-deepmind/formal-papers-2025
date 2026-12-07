# A Study on the Specialist Predator with the Allee Effect on the Prey

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tanmay Das and Mahatsab Mandal, *A Study on the Specialist Predator with the Allee Effect on the Prey* (`arXiv:2503.01250v1`).

## Formalization Notes

The notes below record minor mathematical and typographical discrepancies encountered while formalizing Tanmay Das and Mahatsab Mandal, *A Study on the Specialist Predator with the Allee Effect on the Prey* (`arXiv:2503.01250v1`, file `Allee_effect_in_prey_arxiv.tex`).

### 1. Node–Focus Discriminant Threshold Sign at $E_1(1, 0)$ (Section 3.1.1, line 192)

- **Source statement**: In Section 3.1.1 (`Allee_effect_in_prey_arxiv.tex`, line 192), the paper states that $T^2(E_1) = 4 D(E_1)$ holds at
  $$\tilde{a} = -\ln(1 + d - \epsilon).$$
- **Note**: For $J(E_1)$, $T(E_1) = \epsilon - d - 1 + e^{-a}$ and $D(E_1) = (d - \epsilon)(1 - e^{-a})$, so
  $$T^2(E_1) - 4 D(E_1) = \bigl((d - \epsilon) - (1 - e^{-a})\bigr)^2 \ge 0.$$
  Setting this to zero yields $1 - e^{-a} = d - \epsilon$, i.e. $e^{-a} = 1 + \epsilon - d$ and
  $$\tilde{a} = -\ln(1 + \epsilon - d)$$
  (requiring $0 < d - \epsilon < 1$ so that $\tilde{a} > 0$). Moreover, because $T^2(E_1) - 4 D(E_1) \ge 0$ holds identically for all $a > 0$, $J(E_1)$ always has real eigenvalues and never transitions from a stable node to stable spirals on either side of $\tilde{a}$. When $d > \epsilon$, $1 + d - \epsilon > 1$, so $-\ln(1 + d - \epsilon) < 0$ violates $a > 0$ and fails to solve $T^2(E_1) = 4 D(E_1)$.
- **Formalization & counterexample**: Proved the exact discriminant identity, global nonnegativity, real eigenvalues, negativity of the printed threshold for $d > \epsilon$, and amended threshold in `typeIJacobianE1_discriminant_eq`, `typeIJacobianE1_discriminant_nonneg`, `typeIJacobianE1_eigenvalues_real`, `typeIJacobianE1_printed_threshold_neg`, and `typeIJacobianE1_discriminant_zero_iff` (`Papers/arxiv_2503_01250/HollingTypeI.lean`), with a concrete counterexample at $a = \ln 2, \epsilon = 1/2, d = 1$ in `erratum_sec3_discriminant_threshold` (`Papers/arxiv_2503_01250/NumericalBenchmarks.lean`).

### 2. Intermediate Rescaling Factor in Holling Type-II (Section 4, lines 267–268)

- **Source statement**: Substituting $x = \mu N, y = \nu P, t = \beta T$ into the dimensional Holling type-II system (`Allee_effect_in_prey_arxiv.tex`, lines 256–257) is written on lines 267–268 with denominator $1 + \frac{A\bar{h}}{\mu}x$, followed on line 282 by $h = A\bar{h}K$ with $\mu = 1/K$.
- **Note**: Under $x = \mu N$, $1 + \bar{h}N$ rescales to $1 + \frac{\bar{h}}{\mu}x$ (matching $h = \bar{h}K$ when the dimensional functional response is $\frac{ANP}{1 + \bar{h}N}$, or matching $h = A\bar{h}K$ if the dimensional saturation term is written $1 + A\bar{h}N$).
- **Formalization**: `TypeIIParams.ofDim` and `dimTypeII_trajectory_iff` (`Papers/arxiv_2503_01250/Defs.lean`) define $h = \bar{h}K$ so that the dimensional system in lines 256–257 transforms identically into the non-dimensional system in lines 278–279, and `erratum_sec4_typeII_rescaling_counterexample` (`Papers/arxiv_2503_01250/NumericalBenchmarks.lean`) verifies that setting $h = A\bar{h}K$ breaks rescaling when $A \ne 1$.

### 3. Sign Condition on $1 + 2hx^* - h$ in the Divided Hopf Equation (Section 4.1.2, lines 338–354)

- **Source statement**: In Section 4.1.2 (`Allee_effect_in_prey_arxiv.tex`, lines 338–352), the trace-zero condition is divided by $1 + 2hx^* - h$ to obtain
  $$e^{a_0 x^*} - 1 = \frac{(1 - x^*)(1 + h x^*)}{1 + 2hx^* - h} a_0,$$
  and the existence of a positive root $a_0 = a_H$ is equated with $x^* \le \frac{(1 - x^*)(1 + h x^*)}{1 + 2hx^* - h}$, i.e. $\epsilon \ge \epsilon_{\mathrm{critical}}$.
- **Note**: When $h > 1$ and $\epsilon \ge d h\bigl(1 + \frac{2}{h - 1}\bigr) > \epsilon_{\mathrm{critical}}$, one has $1 + 2hx^* - h \le 0$. In that regime, dividing by $1 + 2hx^* - h$ either divides by zero or reverses the inequality, $T(E^*) > 0$ holds for every $a > 0$, and no positive root $a_H$ exists. Moreover, at the boundary equality $\epsilon = \epsilon_{\mathrm{critical}}$ (with $1 + 2hx^* - h > 0$), $a_0 = 0$ is the unique nonnegative root and a strictly positive root $a_H > 0$ exists only for strict inequality $\epsilon > \epsilon_{\mathrm{critical}}$.
- **Formalization & counterexample**: `typeII_trace_zero_iff`, `typeII_hopf_slope_cond_iff_epsCritical`, `typeII_existsUnique_hopfThreshold`, and `typeII_hopfThreshold_dichotomy` (`Papers/arxiv_2503_01250/HollingTypeII.lean`) state the divided equation and Hopf threshold under $0 < 1 + 2hx^* - h$ and $\epsilon > \epsilon_{\mathrm{critical}}$, while `typeII_trace_pos_of_nonpos_denom` and `typeII_hopfDenom_nonpos_iff` cover $1 + 2hx^* - h \le 0$. A concrete counterexample at $a = 1, \epsilon = 7, d = 1, h = 2$ (where $\epsilon > \epsilon_{\mathrm{critical}}$ yet $1 + 2hx^* - h = -1/5 < 0$ and $T(E^*) > 0$) is proved in `erratum_sec4_nonpos_denom_counterexample` (`Papers/arxiv_2503_01250/NumericalBenchmarks.lean`).

### 4. Numerical Value of $a_H$ Reported Beside Figure 4(c) (Section 4.2, line 397)

- **Source statement**: In Section 4.2 (`Allee_effect_in_prey_arxiv.tex`, line 397), while discussing Figure 4(c) ($\epsilon = \epsilon_{\mathrm{critical}} + 0.15$ with $h = 1.6, d = 0.6$), the text states that one finds a nontrivial root $a = a_H = 2.58882981$.
- **Note**: For $h = 1.6, d = 0.6$, the value $a_H \approx 2.58882981$ is the positive Hopf threshold at $\epsilon = 2.2$ (used in Figure 5, line 412, where $a = 2.7, 2.55, 2.0$ bracket $a_H \approx 2.5888$), whereas at $\epsilon = \epsilon_{\mathrm{critical}} + 0.15 \approx 2.112938$ (plotted in Figure 4(c), where the horizontal axis runs over $0 \le a \le 2$), the unique positive root lies in $(1.64, 1.66)$ and $T(E^*) < 0$ at $a = 2.58882981$.
- **Formalization & counterexample**: Both brackets $1.64 < a_H < 1.66$ (at $\epsilon = \epsilon_{\mathrm{critical}} + 0.15$) and $2.588829 < a_H < 2.588830$ (at $\epsilon = 2.2$) are proved in `sec4_fig4c_hopfThreshold_bounds` and `sec4_fig5_hopfThreshold_bounds`, and `erratum_sec4_fig4c_root_counterexample` (`Papers/arxiv_2503_01250/NumericalBenchmarks.lean`) proves $T(E^*) < 0$ at $\epsilon = \epsilon_{\mathrm{critical}} + 0.15, a = 2.58882981$.

## Source & Attribution

- **Title**: *A Study on the Specialist Predator with the Allee Effect on the Prey*
- **Author(s)**: Tanmay Das, Mahatsab Mandal
- **Copyright**: Copyright © 2025 Tanmay Das, Mahatsab Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01250 (`arXiv:2503.01250v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_01250`:

1. **Exponential Allee Effect & Non-Dimensionalization (Sections 2, 3, and 4)**:
   - Formalizes $\alpha(a, x) = 1 - e^{-ax}$ together with its four ecological criteria: $\alpha(a, x) \ge 0$ for $a, x \ge 0$, $\frac{d}{dx}\alpha(a, x) = a e^{-ax} \ge 0$ for $a \ge 0$, $\lim_{x \to \infty} \alpha(a, x) = 1$ for $a > 0$, and $\alpha(a, 0) = 0$.
   - Formalizes the general Gause-type predator-prey vector field and both dimensional and non-dimensional ODE systems for Holling type-I and Holling type-II functional responses under $x = N/K$, $y = (A/\bar{r})P$, $t = \bar{r}T$, including full bidirectional trajectory equivalences (`dimTypeI_trajectory_iff`, `dimTypeII_trajectory_iff`).
2. **Holling Type-I Local Stability & Hopf Threshold (Section 3.1)**:
   - Classifies the boundary equilibria $E_0 = (0, 0)$ and $E_1 = (1, 0)$ (and rules out predator-only equilibria $(0, y_2)$ for $d > 0$) and the unique positive interior equilibrium $E^*(x^*, y^*) = (d/\epsilon, (1 - d/\epsilon)(1 - e^{-ad/\epsilon}))$ existing iff $d < \epsilon$.
   - Establishes Fréchet differentiability and explicit $2 \times 2$ Jacobian matrices $J(E_0)$, $J(E_1)$, and $J(E^*)$:
     - $E_1(1, 0)$ is locally exponentially asymptotically stable for $d > \epsilon$ and linearly unstable (saddle) for $d < \epsilon$, with nonnegative discriminant $(T(E_1))^2 - 4D(E_1) = ((d - \epsilon) - (1 - e^{-a}))^2 \ge 0$.
     - $D(E^*) = \epsilon x^* y^* > 0$ whenever $d < \epsilon$. For $1/2 \le d/\epsilon < 1$, $T(E^*) < 0$ for every $a > 0$, so $E^*$ is unconditionally locally exponentially asymptotically stable.
     - For $0 < d/\epsilon < 1/2$, proves existence and uniqueness of the positive Hopf threshold $a_H > 0$ solving $a_H(1 - d/\epsilon) = e^{a_H d/\epsilon} - 1$, local exponential stability of $E^*$ for $a > a_H$, positive trace $T(E^*) > 0$ for $0 < a < a_H$, purely imaginary eigenvalues $\pm i\sqrt{D(E^*)}$ at $a = a_H$, and strict transversality $\frac{d}{da}T(E^*)\big|_{a = a_H} < 0$.
3. **Holling Type-II Local Stability & Hopf Threshold (Section 4.1)**:
   - Classifies $E_0 = (0, 0)$, $E_1 = (1, 0)$, and $E^*(x^*, y^*) = \bigl(\frac{d}{\epsilon - dh}, (1 - e^{-ax^*})(1 - x^*)(1 + hx^*)\bigr)$ (existing in the positive quadrant iff $\epsilon > \epsilon_0 = d(1 + h)$).
   - Establishes local exponential stability of $E_1(1, 0)$ for $\epsilon < \epsilon_0$ and linear instability for $\epsilon > \epsilon_0$.
   - Proves $\epsilon_0 < \epsilon_{\mathrm{critical}} = dh\bigl(1 + \frac{3}{h - 1 + \sqrt{h^2 + h + 1}}\bigr)$, unconditional local exponential stability of $E^*$ (and absence of positive trace-zero roots) for $\epsilon_0 < \epsilon \le \epsilon_{\mathrm{critical}}$, and—for $\epsilon > \epsilon_{\mathrm{critical}}$ with $1 + 2hx^* - h > 0$—existence and uniqueness of the positive Hopf threshold $a_H > 0$ with stability exchange, purely imaginary eigenvalues $\pm i\sqrt{D(E^*)}$, and strict transversality.
4. **Numerical Case Studies (Sections 3.2 and 4.2)**:
   - Certifies the parameter regimes in Figures 1–5, including tight rational brackets $1.906721 < a_H < 1.906722$ (Section 3.2, $d = 0.4, \epsilon = 1.0$), $1.9629380029 < \epsilon_{\mathrm{critical}} < 1.9629380030$ (Section 4.2, $h = 1.6, d = 0.6$), $1.64 < a_H < 1.66$ (Figure 4(c), $\epsilon = \epsilon_{\mathrm{critical}} + 0.15$), and $2.588829 < a_H < 2.588830$ (Figure 5, $\epsilon = 2.2$).
   - Note on scope: the formalization establishes the analytical equilibria, stability/instability regimes, Hopf threshold conditions, and numerical parameter bounds; numerical phase-portrait trajectory plots (Figures 1–5) are not numerically integrated.

## Module Map

- [`Papers/arxiv_2503_01250/Defs.lean`](Papers/arxiv_2503_01250/Defs.lean): Allee function, dimensional/non-dimensional systems, trajectory equivalences, equilibria, and thresholds $\epsilon_0, \epsilon_{\mathrm{critical}}$.
- [`Papers/arxiv_2503_01250/HollingTypeI.lean`](Papers/arxiv_2503_01250/HollingTypeI.lean): Section 3.1 equilibrium, Jacobian, stability, discriminant, and Hopf threshold proofs.
- [`Papers/arxiv_2503_01250/HollingTypeII.lean`](Papers/arxiv_2503_01250/HollingTypeII.lean): Section 4.1 equilibrium, Jacobian, stability, $\epsilon_{\mathrm{critical}}$, and Hopf threshold proofs.
- [`Papers/arxiv_2503_01250/NumericalBenchmarks.lean`](Papers/arxiv_2503_01250/NumericalBenchmarks.lean): Sections 3.2 and 4.2 numerical parameter verifications and compiling counterexamples for `## Formalization Notes`.
