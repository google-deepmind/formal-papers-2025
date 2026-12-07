# Formalization of *Energy distance and evolution problems: a promising tool for kinetic equations* (`arXiv:2510.09123v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source (`Energy-RM.tex`) of Gennaro Auricchio and Giuseppe Toscani, *"Energy distance and evolution problems: a promising tool for kinetic equations"* (`arXiv:2510.09123v1`), together with their repairs and compiling counterexamples.

---

### 1. Missing Factor of `2` in the Survival Representation of the Gini Index (`Eq. (2.8)`)

- **Source location**: Section 2, Eq. `(2.8)` (`\label{Gini2}`, `Energy-RM.tex:315`).
- **Source statement**: For a non-negative random variable $X$ with cumulative distribution function $F$ and positive finite mean $E(X)$, the paper states
  $$G(X) = 1 - \frac{1}{2 E(X)} \int_0^{+\infty} (1 - F(x))^2 \, dx.$$
- **Note**: From $|x - y| = x + y - 2\min\{x,y\}$ and $\mathbb{P}(\min\{X,X'\} > x) = (1 - F(x))^2$, one has $\mathbb{E}|X - X'| = 2 E(X) - 2 \int_0^{+\infty} (1 - F(x))^2 \, dx$. Dividing by $2 E(X)$ in Eq. `(2.7)` cancels the factor of $2$:
  $$G(X) = 1 - \frac{1}{E(X)} \int_0^{+\infty} (1 - F(x))^2 \, dx.$$
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2510_09123.giniIndex_erratum_counterexample`](Papers/arxiv_2510_09123/CramerDistance.lean) evaluates the uniform probability distribution on $[0,1]$, where $E(X) = 1/2$, $\int_0^{+\infty} (1 - F(x))^2 \, dx = 1/3$, and $G(X) = 1/3$, whereas the printed formula gives $1 - \frac{1/3}{2 \cdot (1/2)} = 2/3 \neq 1/3$.
  - Repair: [`Papers.arxiv_2510_09123.giniIndex_eq_one_sub`](Papers/arxiv_2510_09123/CramerDistance.lean) proves the exact identity $G(X) = 1 - \frac{1}{E(X)} \int_0^{+\infty} (1 - F(x))^2 \, dx$.

---

### 2. Missing Prefactor and Positive-Part Truncation in the Stationary Barenblatt Profile (`Eq. (3.6)`)

- **Source location**: Section 3, Eq. `(3.6)` (`\label{Bar}`, `Energy-RM.tex:401`).
- **Source statement**: For the one-dimensional porous-medium Fokker–Planck equation $\partial_t f = \partial_x(\partial_x(f^p) + x f)$ with $p > 1$, the paper writes the stationary Barenblatt profile as
  $$f_\infty(x) = (C^2 - x^2)^{1/(p-1)}.$$
- **Note**: Differentiating $(C^2 - x^2)^{p/(p-1)}$ gives $-\frac{2p}{p-1} x (C^2 - x^2)^{1/(p-1)}$, so solving $\partial_x(f_\infty^p) + x f_\infty = 0$ on $(-C, C)$ requires multiplying by the prefactor $\left(\frac{p-1}{2p}\right)^{1/(p-1)}$, and defining $f_\infty$ globally on $\mathbb{R}$ as a non-negative density requires truncating at zero outside $[-C, C]$:
  $$f_\infty(x) = \left(\frac{p-1}{2p}\right)^{1/(p-1)} \max(C^2 - x^2, 0)^{1/(p-1)}.$$
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2510_09123.barenblattErratum_counterexample`](Papers/arxiv_2510_09123/FokkerPlanck1D.lean) shows that for $p = 2$ and any $C > 0$, $g(x) = (C^2 - x^2)^{1/(2-1)} = C^2 - x^2$ satisfies $\partial_x(\partial_x(g^2) + x g)(C/2) = -3 C^2 / 4 \neq 0$, has nonzero stationary flux at $x = C/2$, and takes the strictly negative value $g(2C) = -3 C^2 < 0$.
  - Repair: [`Papers.arxiv_2510_09123.barenblattRepairedDensity_stationary`](Papers/arxiv_2510_09123/FokkerPlanck1D.lean) and [`Papers.arxiv_2510_09123.barenblattStationaryPorousFP1D`](Papers/arxiv_2510_09123/FokkerPlanck1D.lean) prove that the rescaled compactly supported profile is a genuine stationary solution.

---

### 3. Factor `-λ/2` Instead of `-λ` in the Opinion-Formation Cramér Dissipation (`Eq. (3.13)`)

- **Source location**: Section 3, Eq. `(3.13)` (`\label{dec-op}`, `Energy-RM.tex:459-461`).
- **Source statement**: For the opinion-formation Fokker–Planck equation $\partial_t f = \frac{\lambda}{2} \partial_{xx}((1 - x^2) f) + \partial_x((x - m) f)$ on $(-1, 1)$ with $\lambda > 0$ and $-1 < m < 1$, the paper writes
  $$\frac{d}{dt} \int_{-1}^1 [F(x,t) - G(x,t)]^2 \, dx = -\frac{\lambda}{2} \int_{-1}^1 (1 - x^2)[f(x,t) - g(x,t)]^2 \, dx - \int_{-1}^1 [F(x,t) - G(x,t)]^2 \, dx.$$
- **Note**: Differentiating the squared difference $\frac{d}{dt}(F - G)^2 = 2(F - G)\partial_t(F - G)$ multiplies the diffusion term $\frac{\lambda}{2}\partial_x((1 - x^2)(f - g))$ by $2$, so integration by parts yields $-\lambda$ rather than $-\lambda/2$:
  $$\frac{d}{dt} \int_{-1}^1 [F(x,t) - G(x,t)]^2 \, dx = -\lambda \int_{-1}^1 (1 - x^2)[f(x,t) - g(x,t)]^2 \, dx - \int_{-1}^1 [F(x,t) - G(x,t)]^2 \, dx.$$
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2510_09123.opinionDecay_coeff_erratum`](Papers/arxiv_2510_09123/FokkerPlanck1DSocioEcon.lean) evaluates genuine solutions $f(x,t) = \frac{1}{2}(1 + e^{-2t} x)$ and $g(x,t) = \frac{1}{2}$ for $\lambda = 1, m = 0$ at $t = 0$, where the exact time derivative is $-1/30$, whereas substituting $-\lambda/2 = -1/2$ gives $-1/40 \neq -1/30$.
  - Repair: [`Papers.arxiv_2510_09123.OpinionFP1D.hasDerivAt_cramerDist`](Papers/arxiv_2510_09123/FokkerPlanck1DOpinion.lean) proves the dissipation identity with coefficient $-\lambda$.

---

### 4. Initial-Value Exponent in the Polynomial Heat-Equation Decay Bound (`Eq. (5.9)`)

- **Source location**: Section 5, Eq. `(5.9)` (`\label{new}`, `Energy-RM.tex:610`).
- **Source statement**: Integrating the differential inequality $\frac{d}{dt} E_\alpha(f(t), g(t)) \le -C \, E_\alpha(f(t), g(t))^{\frac{4-\alpha}{2-\alpha}}$ for $0 < \alpha < 2$, the paper writes
  $$E_\alpha(f(t), g(t)) \le \left( \frac{1}{E_\alpha(f_0, g_0)^{(2-\alpha)/2}} + C \frac{2}{2-\alpha} t \right)^{-\frac{2-\alpha}{2}}.$$
- **Note**: Since $\frac{d}{dt}\left(y(t)^{-\frac{2}{2-\alpha}}\right) = -\frac{2}{2-\alpha} y(t)^{-\frac{4-\alpha}{2-\alpha}} y'(t) \ge C \frac{2}{2-\alpha}$, the initial-value term in the denominator carries the reciprocal exponent $\frac{2}{2-\alpha}$ rather than $\frac{2-\alpha}{2}$:
  $$E_\alpha(f(t), g(t)) \le \left( \frac{1}{E_\alpha(f_0, g_0)^{2/(2-\alpha)}} + C \frac{2}{2-\alpha} t \right)^{-\frac{2-\alpha}{2}}.$$
  At $t = 0$, the printed expression evaluates to $E_\alpha(f_0, g_0)^{((2-\alpha)/2)^2}$, which is strictly smaller than $E_\alpha(f_0, g_0)$ whenever $E_\alpha(f_0, g_0) > 1$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2510_09123.heatEquation_poly_decay_exponent_erratum`](Papers/arxiv_2510_09123/HeatEquationExamples.lean) constructs two explicit heat-kernel solutions on $\mathbb{R}^2$ with $\alpha = 1$ satisfying $E_1(f_0, g_0) \ge 12 > 1$, for which the printed bound at $t = 0$ evaluates to $E_1(f_0, g_0)^{1/4} < E_1(f_0, g_0)$.
  - Repair: [`Papers.arxiv_2510_09123.HeatEquationSol.energyDist_poly_decay`](Papers/arxiv_2510_09123/HeatEquationExamples.lean) and [`Papers.arxiv_2510_09123.HeatEquationSol.energyDist_poly_decay_rate`](Papers/arxiv_2510_09123/HeatEquationExamples.lean) prove the bound with exponent $\frac{2}{2-\alpha}$.

## Source & Attribution

- **Title**: *Energy distance and evolution problems: a promising tool for kinetic equations*
- **Author(s)**: Gennaro Auricchio, Giuseppe Toscani
- **Copyright**: Copyright © 2025 Gennaro Auricchio, Giuseppe Toscani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09123 (`arXiv:2510.09123v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, identities, differential inequalities, stationary profiles, and large-time decay estimates in Sections 2–5 (equations `(2.1)`–`(5.9)`) of `Energy-RM.tex` (`arXiv:2510.09123v1`). Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Four typographical or algebraic discrepancies in the compiled source preprint (equations `(2.8)`, `(3.6)`, `(3.13)`, and `(5.9)`) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and corrected theorems.

## Module Map

All declarations live in `namespace Papers.arxiv_2510_09123` and are re-exported by [`Papers/arxiv_2510_09123.lean`](Papers/arxiv_2510_09123/):

- [`CramerDistance.lean`](Papers/arxiv_2510_09123/CramerDistance.lean) — Section 2 (Eqs. `(2.1)`–`(2.8)`): cumulative distribution mean formula, Cramér distance $d(F,G) = \int_{\mathbb{R}} (F(x) - G(x))^2 \, dx$, metric properties of $\sqrt{d(F,G)}$, Parseval and characteristic-function representations, expectation identity $d(F,G) = \mathbb{E}|X-Y| - \frac{1}{2}\mathbb{E}|X-X'| - \frac{1}{2}\mathbb{E}|Y-Y'|$, and the Gini index.
- [`EnergyDistance.lean`](Papers/arxiv_2510_09123/EnergyDistance.lean) — Section 2 (Eqs. `(2.9)`–`(2.11)`): multidimensional energy distance $E_\alpha(f,g)$ for $0 < \alpha < 2$, Gaussian-subordination Fourier identity $E_\alpha(f,g) = c_{n,\alpha} \int_{\mathbb{R}^n} |\hat{f}(\xi) - \hat{g}(\xi)|^2 |\xi|^{-(n+\alpha)} \, d\xi$, nonnegativity, definiteness, and 1D identity $E_1 = 2 d$.
- [`FokkerPlanck1DCalc.lean`](Papers/arxiv_2510_09123/FokkerPlanck1DCalc.lean) — Section 3: cumulative distribution calculus, dominated time differentiation of squared $L^2$ CDF differences, and integration-by-parts lemmas on $\mathbb{R}$, $(0,\infty)$, and $(-1,1)$.
- [`FokkerPlanck1DLinear.lean`](Papers/arxiv_2510_09123/FokkerPlanck1DLinear.lean) — Section 3.1 (Eqs. `(3.1)`–`(3.4)`): 1D linear Fokker–Planck equation $\partial_t f = \partial_x(\sigma \partial_x f + x f)$, Cramér dissipation identity $\frac{d}{dt} d(F(t), G(t)) = -2\sigma \|f(t) - g(t)\|_{L^2}^2 - d(F(t), G(t))$, exponential decay at rate $e^{-t}$, and Ornstein–Uhlenbeck equilibrium and time-dependent Gaussian solutions.
- [`FokkerPlanck1D.lean`](Papers/arxiv_2510_09123/FokkerPlanck1D.lean) — Section 3.2 (Eqs. `(3.5)`–`(3.7)`): 1D porous-medium Fokker–Planck equation $\partial_t f = \partial_x(\partial_x(f^p) + x f)$ for $p > 1$, Cramér dissipation and $e^{-t}$ decay, repaired Barenblatt equilibrium density, and counterexample to the unrescaled formula in Eq. `(3.6)`.
- [`FokkerPlanck1DWealth.lean`](Papers/arxiv_2510_09123/FokkerPlanck1DWealth.lean) — Section 3.3 (Eqs. `(3.8)`–`(3.10)`): wealth-distribution Fokker–Planck equation on $(0,\infty)$, Cramér dissipation and $e^{-\lambda t}$ decay, and Inverse-Gamma stationary equilibrium with Pareto tail index $\mu = 1 + 2\lambda/\sigma$.
- [`FokkerPlanck1DOpinion.lean`](Papers/arxiv_2510_09123/FokkerPlanck1DOpinion.lean) — Section 3.4 (Eqs. `(3.11)` and `(3.13)`): opinion-formation Fokker–Planck equation on $(-1,1)$, corrected Cramér dissipation identity with diffusion coefficient $-\lambda$, and exponential decay at rate $e^{-t}$.
- [`FokkerPlanck1DSocioEcon.lean`](Papers/arxiv_2510_09123/FokkerPlanck1DSocioEcon.lean) — Section 3.4 (Eqs. `(3.12)`–`(3.13)`): Beta stationary density on $(-1,1)$, concrete polynomial-perturbation solution, and counterexample to the $-\lambda/2$ coefficient in Eq. `(3.13)`.
- [`KernelIBP.lean`](Papers/arxiv_2510_09123/KernelIBP.lean) — Section 4 (Eqs. `(4.5)`–`(4.9)`): derivatives and Laplacian $\Delta_x |x - y|^\alpha = \alpha(n - 2 + \alpha)|x - y|^{\alpha - 2}$ of the Riesz kernel, and regularized slice integration by parts for linear drift and Laplacian operators.
- [`NegOrderEnergy.lean`](Papers/arxiv_2510_09123/NegOrderEnergy.lean) — Section 4 (Eqs. `(4.10)`–`(4.14)`): Stein–Weiss Fourier transform of $|x|^{-(2-\alpha)}$ and negative-order energy distance $E_{-(2-\alpha)}(f,g) \ge 0$ for $n \ge 2$, $0 < \alpha < 2$.
- [`FokkerPlanckND.lean`](Papers/arxiv_2510_09123/FokkerPlanckND.lean) — Section 4 (Eqs. `(4.1)`–`(4.9)`, `(4.15)`): energy distance dissipation along the linear drift equation ($\frac{d}{dt} E_\alpha = -\alpha E_\alpha$), the linear heat equation ($\frac{d}{dt} E_\alpha = -2\alpha(n - 2 + \alpha) E_{-(2-\alpha)}$), and the $n$-dimensional linear Fokker–Planck equation ($\frac{d}{dt} E_\alpha = -2\alpha(n - 2 + \alpha) E_{-(2-\alpha)} - \alpha E_\alpha$), with $e^{-\alpha t}$ convergence to the standard Gaussian equilibrium.
- [`HeatEquationDecay.lean`](Papers/arxiv_2510_09123/HeatEquationDecay.lean) — Section 5 (Eqs. `(5.1)`–`(5.6)`): Fourier distance $d_1(f,g) = \sup_\xi |\hat{f}(\xi) - \hat{g}(\xi)|/|\xi|$, low/high frequency splitting, optimal-$R$ interpolation $E_\alpha \le D_{n,\alpha} d_1^{4/(4-\alpha)} E_{-(2-\alpha)}^{(2-\alpha)/(4-\alpha)}$, monotonicity of $d_1(f(t), g(t))$ along the heat equation, and polynomial ODE comparison lemmas.
- [`HeatEquationExamples.lean`](Papers/arxiv_2510_09123/HeatEquationExamples.lean) — Section 5 (Eqs. `(5.7)`–`(5.9)`): differential inequality $\frac{d}{dt} E_\alpha(f(t), g(t)) \le -C E_\alpha(f(t), g(t))^{(4-\alpha)/(2-\alpha)}$, corrected polynomial decay bound $O(t^{-(2-\alpha)/2})$, explicit shifted heat-kernel solutions, and counterexample to the initial-value exponent in Eq. `(5.9)`.
