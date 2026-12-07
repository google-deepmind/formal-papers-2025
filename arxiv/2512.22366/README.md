# Time Reparametrization, Not Fractional Calculus: A Reassessment of the Conformable Derivative

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Time Reparametrization, Not Fractional Calculus: A Reassessment of the Conformable Derivative* (`arXiv:2512.22366v1`) by Aziz El Ghazouani, Fouad Ibrahim Abdou Amir, Khoulane Mohamed, and M'hamed Elomari.

All declarations and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `PaperLib/Analysis/FractionalCalculus/WeightedConformable.lean` | Reusable Foundation | General $\psi$-weighted conformable derivative, right-hand limit at $t = 0$, piecewise extension on $[0, \infty)$, iterated weighted conformable derivatives, time-reparametrization equivalence $D_\psi^n f(t) = (f \circ \varphi^{-1})^{(n)}(\varphi(t))$, calculus rules, Khalil specialization $\psi(t) = t^{1-\alpha}$, and boundary sharpness witness for $\sqrt{t}$ at $\alpha = 1/2$. |
| `Papers/arxiv_2512_22366/Defs.lean` | Sections 3 & 4.4 | `TimeReparam` diffeomorphism structure, Khalil ($\psi_\alpha(t) = t^{1-\alpha}$), exponential ($\psi_\alpha(t) = e^{(\alpha-1)t}$), and Gamma-scaled ($\psi_\alpha(t) = t^{1-\alpha}/\Gamma(\alpha+1)$) instances, conformable/classical ODE predicates, and `lorenzField`. |
| `Papers/arxiv_2512_22366/Equivalence.lean` | Section 3 | Definition 1 limit characterizations, Example 1 integral and operational formulas, Theorem 1 change-of-variable equivalence on $(0, \infty)$ and right-hand limit at $a = 0$, boundary counterexample for $\sqrt{x}$ at $\alpha = 1/2$, Corollary 1, Remark 1, and boundary comparisons for $\sqrt{x - x_0}$ and $x^2 \mathbf{1}_\mathbb{Q}(x)$. |
| `Papers/arxiv_2512_22366/OperatorEquivalence.lean` | Section 3 | Example 2 ($x^\alpha \sin(x^{1-\alpha})$ at $x = 0$), Theorem 2 general homeomorphism operator conjugation $D_1 f(a) = D_2(f \circ \varphi^{-1})(\varphi(a))$, domain bijections, chain/Leibniz rule transfers, and conjugation-order counterexamples. |
| `Papers/arxiv_2512_22366/LinearODE.lean` | Section 4.1 | Proposition 1 $n$-th order linear conformable ODE reduction (with corrected coefficient exponent $0$), counterexample to the $\psi_\alpha^{k-n}$ factor, and Example 3 ($D_\psi^{2\alpha} y - 3 D_\psi^\alpha y + 2 y = 0$) with complete $C^2$ uniqueness characterization. |
| `Papers/arxiv_2512_22366/BurgersEquation.lean` | Section 4.2 | Example 4 conformable viscous Burgers equation $D_\psi^\alpha u + u \partial_x u = \nu \partial_x^2 u$, Cole–Hopf transformation, Wood travel-wave verification, Cauchy heat-potential initial-value recovery, and counterexamples for the inner integral bound. |
| `Papers/arxiv_2512_22366/HeatEquation.lean` | Section 4.2 | Example 5 conformable heat equation $D_\psi^\alpha u = \partial_x^2 u$, classical heat-equation equivalence, Cauchy heat-potential solution, and Khalil heat-kernel convolution representation at $\tau = t^\alpha / \alpha$. |
| `Papers/arxiv_2512_22366/DampedWaveBesselKernel.lean` | Section 4.3 | Classical 1D damped wave equation $\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ and PDE/initial-velocity verification of the modified Bessel $I_0$ solution formula for zero initial displacement. |
| `Papers/arxiv_2512_22366/SemigroupAndWave.lean` | Section 4.3 | Theorem 3 $C_0$-semigroup time reparametrization (pointwise conformable generator $A T_{\phi_\alpha(t)} u$ and right-hand generator $\psi_\alpha(0^+)^{-1} A$), abstract damped wave semigroup reduction, 1D conformable damped wave equivalence, and counterexample for nonzero initial displacement. |
| `Papers/arxiv_2512_22366/DynamicalSystems.lean` | Sections 4.4, 5.1 & 5.2 | Proposition 2 autonomous dynamical systems, Example 6 conformable Lorenz system and period rescaling, Remark 2 & Proposition 3 invariance of equilibria, Jacobian eigenvalues, Lyapunov scaling, periodic orbits, and sensitivity, Proposition 4 concavity and crossover analysis, and Proposition 5 chaotic velocity rescaling. |
| `Papers/arxiv_2512_22366/CaputoComparison.lean` | Section 5.3 | Caputo fractional Lorenz system `IsCaputoLorenzSol`, half-order Caputo evaluation $({}^C D_{0^+}^{1/2}\mathrm{id})(t) = 2\sqrt{t}/\Gamma(1/2)$, non-local memory separation on $C^2$ functions, and impossibility of representing ${}^C D_{0^+}^{1/2}$ as a local weighted derivative $\psi(t) f'(t)$. |
| `Papers/arxiv_2512_22366.lean` | Root Export | Public re-export of all paper modules. |

## Mathematical Scope

- Every definition, example, proposition, theorem, and corollary in Sections 3, 4, and 5 of `arXiv:2512.22366v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation plots (Figures 1–6) and the Adams–Bashforth–Moulton predictor-corrector discretization scheme in Section 5.3 are represented through exact analytical trajectory rescaling (`proposition5_chaotic_rescaling`), continuous Caputo fractional differential equations (`IsCaputoLorenzSol`), and strict non-locality separation (`caputoDeriv_nonlocal_memory_separation`, `no_time_reparam_for_caputo`).
- Minor mathematical slips in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical slips and typographical inaccuracies identified in `Critical.tex` (`arXiv:2512.22366v1`) during formalization, together with compiling counterexamples and amended statements.

1. **Boundary Point $a = 0$ in Theorem 1 (`Critical.tex`, Section 3, lines 132–137)**:
   - **Preprint statement**: States for all $a \in [0, \infty)$ that $f$ is $\psi_\alpha$-differentiable at $a$ iff $g(\tau) = f(\phi_\alpha^{-1}(\tau))$ is differentiable at $\tau_a = \phi_\alpha(a)$, with $D_\psi^\alpha f(a) = g'(\tau_a) = \psi_\alpha(a) f'(a)$.
   - **Note**: At $a = 0$, $\phi_\alpha$ is singular ($\psi_\alpha(0) = 0$ for $\psi_\alpha(t) = t^{1-\alpha}$ with $0 < \alpha < 1$, and $\phi_\alpha^{-1}(\tau) = (\alpha \tau)^{1/\alpha}$ is only defined and smooth on $[0, \infty)$). For $f(x) = \sqrt{x}$ and $\alpha = 1/2$, the right-hand weighted conformable derivative at $0$ equals $1/2$, whereas $\psi_{1/2}(0) f'(0) = 0 \ne 1/2$ and $f \circ \phi_{1/2}^{-1}$ is not two-sided differentiable at $0$.
   - **Formalization**: `theorem1_iff_differentiable` and `theorem1_deriv_chain` (`Equivalence.lean`) prove the full equivalence for $a > 0$; `theorem1_at_zero_right` proves the right-hand limit equivalence at $a = 0$; `theorem1_at_zero_counterexample` (`Equivalence.lean`) and `not_weightedConformableDerivAtZero_eq_zero_mul_deriv_sqrt` (`WeightedConformable.lean`) formalize the counterexample.

2. **Conjugation Composition Order in Theorem 2 (`Critical.tex`, Section 3, lines 232 and 247)**:
   - **Preprint statement**: Line 232 writes $D_1 f(a) = D_2 f(\varphi(a))$ for a homeomorphism $\varphi$, and line 247 writes $\mathcal{D}(D_1) = \{f \circ \varphi^{-1} \mid f \in \mathcal{D}(D_2)\}$, whereas the proof (line 243) uses $g \circ \varphi$ and $\tilde{a} = \varphi^{-1}(g(\varphi(a)))$.
   - **Note**: Under the coordinate change $\tau = \varphi(a)$, the transformed function is $g = f \circ \varphi^{-1}$, so the conjugated operator relation is $D_1 f(a) = D_2 (f \circ \varphi^{-1})(\varphi(a))$ with domain $\{g \circ \varphi \mid g \in \mathcal{D}(D_2)\}$. For $\varphi(x) = 2x$ and $D_2 = \frac{d}{dx}$, $D_1(\mathrm{id})(0) = 1/2 \ne 1 = D_2(\mathrm{id})(\varphi(0))$; for the piecewise-linear homeomorphism $\psi(x) = x + \max(0, x)$, $\mathrm{id} \in \mathcal{D}_0$ yet $\mathrm{id} \circ \psi^{-1} \notin \mathcal{D}_{\psi, 0}$.
   - **Formalization**: `theorem2_pointwise_correspondence`, `theorem2_domain_bijection`, and `theorem2_equivalence` (`OperatorEquivalence.lean`) formalize the exact conjugated relation; `theorem2_conjugation_order_counterexample` (`OperatorEquivalence.lean`) formalizes both counterexamples.

3. **Weight Exponent in Proposition 1 (`Critical.tex`, Section 4.1, lines 267–290)**:
   - **Preprint statement**: Claims that $D_\psi^{n\alpha} y(t) = \sum_{k=0}^{n-1} a_k(t) D_\psi^{k\alpha} y(t)$ transforms under $\tau = \phi_\alpha(t)$, $y(t) = x(\phi_\alpha(t))$ to $\frac{d^n x}{d\tau^n} = \sum_{k=0}^{n-1} \widetilde{a}_k(\tau) \frac{d^k x}{d\tau^k}$ with $\widetilde{a}_k(\tau) = a_k(\phi_\alpha^{-1}(\tau)) \psi_\alpha(\phi_\alpha^{-1}(\tau))^{k-n}$.
   - **Note**: By Theorem 1, $D_\psi^{p\alpha}(x \circ \phi_\alpha)(t) = x^{(p)}(\phi_\alpha(t))$ with no factor of $\psi_\alpha(t)^p$ (contrary to line 275), so the true transformed coefficient is $\widetilde{a}_k(\tau) = a_k(\phi_\alpha^{-1}(\tau))$ (exponent $0$, not $k - n$), matching the preprint's own Example 3 (Eq. (6), lines 295–313).
   - **Formalization**: `iteratedWeightedConformableDeriv_comp_φ` and `proposition1_linear_ode_iff` (`LinearODE.lean`) prove the exact equivalence; `proposition1_erratum_counterexample` refutes the $\psi_\alpha^{k-n}$ formula for $n = 1$, $\alpha = 1/2$, $a_0(t) = 2$, and $y(t) = e^{4\sqrt{t}}$.

4. **Integration Dummy Variable in Example 4 (`Critical.tex`, Section 4.2, Eq. (7) and line 340)**:
   - **Preprint statement**: Following Eq. (7), writes the Cole–Hopf heat potential as $\theta(x, \tau) = \int_{-\infty}^\infty \exp\bigl(-\frac{1}{2\nu}\int_0^x f(y)\,dy - \frac{(x-y)^2}{4\nu\tau}\bigr)\,dy$.
   - **Note**: Inside the outer integral with respect to $y$, the inner initial-data primitive must be integrated up to the dummy variable $y$, i.e., $\int_0^y f(z)\,dz$, so that $\theta(x, 0) = \exp\bigl(-\frac{1}{2\nu}\int_0^x f(z)\,dz\bigr)$ satisfies $-2\nu \partial_x \theta(x, 0)/\theta(x, 0) = f(x)$. With $\int_0^x f(y)\,dy$ independent of $y$, $\theta_{\mathrm{lit}}(x, \tau) = \sqrt{4\pi\nu\tau}\,\exp\bigl(-\frac{1}{2\nu}\int_0^x f(z)\,dz\bigr)$ yields $-2\nu\partial_x\theta_{\mathrm{lit}}/\theta_{\mathrm{lit}} = f(x)$ identically in $\tau$, which fails the viscous Burgers equation whenever $f f' \ne \nu f''$ (e.g., $f(x) = x$, $\nu = 1$).
   - **Formalization**: `coleHopfInitialPotential`, `coleHopfCauchyPotential_eq_integral`, and `conformableBurgers_coleHopfCauchy_solution` (`BurgersEquation.lean`) formalize the repaired integral and initial-value recovery; `example4_erratum_counterexample` (`BurgersEquation.lean`) formalizes the counterexample to the literal formula.

5. **Reciprocal Generator Factor in Theorem 3 (`Critical.tex`, Section 4.3, lines 391 and 401)**:
   - **Preprint statement**: Computes $\lim_{h \to 0} \phi_\alpha(h)/h = \psi_\alpha(0^+)^{-1}$ in line 401, then concludes $B u = \psi_\alpha(0^+) A u$ in lines 391 and 401.
   - **Note**: Since $\phi_\alpha'(0^+) = \psi_\alpha(0^+)^{-1}$, the classical time-derivative generator of $T^\alpha_t = T_{\phi_\alpha(t)}$ is $B = \psi_\alpha(0^+)^{-1} A$, whereas the conformable generator $D_\psi^\alpha (T^\alpha_\cdot u)(t)$ equals $A T^\alpha_t u$.
   - **Formalization**: `theorem3_pointwise_conformable_generator` and `theorem3_generator_at_zero_right` (`SemigroupAndWave.lean`) prove both exact relations; `theorem3_erratum_counterexample` refutes $B = \psi_\alpha(0^+) A$ for $\psi_\alpha(t) \equiv 2$ and the shifted semigroup `(StronglyContinuousSemigroup.id ℝ).expShift (-1)` ($T_\tau = e^{\tau} I$, generator $A = +1$).

6. **Damped Wave Order Typo and Missing $I_1$ Displacement Term (`Critical.tex`, Section 4.3, lines 414 and 443–444)**:
   - **Preprint statement**: Line 414 writes $D_t^\alpha u + \beta D_t^\alpha u = c^2 \partial_x^2 u$ (a typographical slip for $D_t^{2\alpha} u + \beta D_t^\alpha u = c^2 \partial_x^2 u$, cf. line 425), and lines 443–444 omit the $\partial_\tau R$ Riemann-function term involving $I_1$ when the initial displacement $f$ is nonzero.
   - **Note**: For $f(x) \equiv 1$, $g(x) \equiv 0$, $\beta = 2$, $c = 1$, the exact solution is $v(\tau, x) \equiv 1$, whereas the formula in lines 443–444 without the $I_1$ integral evaluates at $\tau = 1/2$ to $e^{-1/2}\bigl(1 + \frac{1}{2}\int_{-1/2}^{1/2} I_0(\sqrt{1/4 - y^2})\,dy\bigr) \le \frac{13}{8} e^{-1/2} < 1$.
   - **Formalization**: `dampedWaveZeroDispSol_isClassicalDampedWave1D` (`DampedWaveBesselKernel.lean`) and `dampedWaveZeroDispSol_khalil_isConformableDampedWave1D` (`SemigroupAndWave.lean`) prove the Bessel $I_0$ solution formula for $f = 0$; `dampedWaveFormula_nonzero_f_counterexample` (`SemigroupAndWave.lean`) proves the strict inequality for $f \equiv 1, g \equiv 0$.

7. **Time-Comparison Threshold in Section 5.1 (`Critical.tex`, line 593)**:
   - **Preprint statement**: Claims that $\tau(t) = t^\alpha / \alpha \le t$ holds for all $t > 1$ when $0 < \alpha < 1$.
   - **Note**: Since $\alpha^{-1/(1-\alpha)} > 1$ for $0 < \alpha < 1$, one has $\tau(t) > t$ on $(1, \alpha^{-1/(1-\alpha)})$ and $\tau(t) \le t$ only for $t \ge \alpha^{-1/(1-\alpha)}$. For $\alpha = 1/2$ and $t = 2 > 1$, $\tau(2) = 2\sqrt{2} > 2$.
   - **Formalization**: `khalilTimeScale_le_self_iff` (`DynamicalSystems.lean`) proves the exact threshold $t \ge \alpha^{-1/(1-\alpha)}$; `proposition4_crossover_counterexample` proves $2 < \tau(2)$ at $\alpha = 1/2$.

## Source & Attribution

- **Title**: *Time Reparametrization, Not Fractional Calculus: A Reassessment of the Conformable Derivative*
- **Author(s)**: Aziz El Ghazouani, Fouad Ibrahim Abdou Amir, Khoulane Mohamed, M'hamed Elomari
- **Copyright**: Copyright © 2025 Aziz El Ghazouani, Fouad Ibrahim Abdou Amir, Khoulane Mohamed, M'hamed Elomari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22366 (`arXiv:2512.22366v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
