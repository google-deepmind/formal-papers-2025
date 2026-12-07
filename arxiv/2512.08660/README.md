# Formalization of *Flow-Based Modelling of Population Dynamics with Consecutive Continuous Mutations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Flow-Based Modelling of Population Dynamics with Consecutive Continuous Mutations*
- **Author(s)**: Alexander Bratus, Tatiana Yakushkina, Vladimir Posvyanski
- **Copyright**: Copyright © 2025 Alexander Bratus, Tatiana Yakushkina, Vladimir Posvyanski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08660 (`arXiv:2512.08660v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, analytical formulas, and theorems in `arXiv:2512.08660v1` (`Bratus2025.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Model Formulation (`Papers/arxiv_2512_08660/Model.lean`)**:
   - Cumulative mutation velocity $V(t) = \int_0^t v(\tau)\,d\tau$, strict monotonicity on $[0, \infty)$ for positive continuous $v$, and inverse $V^{-1}(s)$ with fundamental calculus identities (`hasDerivAt_cumulativeVelocity`, `hasDerivAt_inverseCumulativeVelocity`).
   - Characteristic regions $D_1 = \{(x,t) : x \ge V(t),\ t \ge 0\}$ and $D_2 = \{(x,t) : 0 \le x < V(t),\ t \ge 0\}$, interface $x = V(t)$, and their open interiors.
   - First-order advection operator $\partial_t u + v(t)\partial_x u$, parabolic advection-diffusion operator with reverse mutation intensity $\mu$, local logistic source $r(x,t)(q(x) - u)u$, nonlocal competition source $r(x,t)(q(x) - \gamma \int_0^x u(\xi,t)\,d\xi - u)u$, right-boundary Neumann condition, and truncated-domain $L^2$ discrepancy functional $\Delta$.
   - Differentiation of characteristic integrals along $x - V(t) + V(\tau)$ on $\mathbb{R} \times \mathbb{R}$ and on $[0, \infty) \times [0, \infty)$ (`hasDerivAt_characteristicIntegral_x_nonneg`, `hasDerivAt_characteristicIntegral_t_nonneg`).

2. **Analytical Solution for Constant Carrying Capacity (`Papers/arxiv_2512_08660/ConstantCapacity.lean`)**:
   - **Theorem 1** (`theorem_1_constant_capacity`): verifies initial and boundary conditions, PDE satisfaction on $D_1^\circ$ (`solD₁Const_solves_pde`) and $D_2^\circ$ (`solD₂Const_solves_pde`), characteristic transport equations for $Z$ and $\mu$ (`characteristicMu_eq_sub_characteristicZ`), interface continuity across $x = V(t)$ (`solD₁Const_eq_solD₂Const_on_interface`), and specializations to the Section 4 monotone and non-monotone parameter regimes (`theorem_1_section4_specialization_param`, `theorem_1_section4_specialization`, `theorem_1_section4_decay_specialization`, `theorem_1_section4_nonmonotone_specialization`).

3. **Explicit Closed-Form Evaluations (`Papers/arxiv_2512_08660/ClosedFormCases.lean`, `ClosedFormRational.lean`, `ClosedFormExponential.lean`)**:
   - **Subsection 3.1 (`ClosedFormRational.lean`)**: explicit $Z(x,t)$ and $\mu(x,t)$, characteristic integral equalities, and PDE verifications for monotone rational growth $r(x) = \frac{\delta x}{1+x}$ and non-monotone rational growth $r(x) = \frac{\delta_1 x}{1+\delta_2 x^2}$ under constant mutation velocity $v(t) \equiv v_0 > 0$.
   - **Subsection 3.2 (`ClosedFormExponential.lean`)**: explicit $Z(x,t)$ and $\mu(x,t)$, characteristic integral equalities, and PDE verifications for exponentially decaying mutation velocity $v(t) = v_0 e^{-\alpha t}$ and exponentially growing mutation velocity $v(t) = v_0 e^{\alpha t}$ ($\alpha \mapsto -\alpha$), including exact values and removable-singularity limits along $1 + x = \frac{v_0}{\alpha} e^{\alpha t}$ (`characteristicZ_expGrowth_at_locus`, `tendsto_expGrowthZ_at_locus`, `characteristicMu_expGrowth_at_locus`, `tendsto_expGrowthMu_at_locus`).

4. **Non-Constant Limiting Density $q(x)$ (`Papers/arxiv_2512_08660/VariableCapacity.lean`, `VariableCapacityExamples.lean`)**:
   - **Theorem 2** (`theorem_2_variable_capacity`): verifies initial/boundary conditions, logistic advection-reaction PDE satisfaction on $D_1^\circ$ (`solD₁Var_solves_pde`) and $D_2^\circ$ (`solD₂Var_solves_pde`), interface continuity (`solD₁Var_eq_solD₂Var_on_interface`), and Bernoulli ODE reductions along characteristics (`bernoulli_reduction_D₁`, `bernoulli_reduction_D₂`).
   - **Section 5 Examples & Non-Vacuity (`VariableCapacityExamples.lean`)**: global non-degeneracy across $D_1^\circ$ and $D_2^\circ$ for the Section 5 parameter sets (`section5_nondegeneracy_D₁`, `section5_nondegeneracy_D₂_inflow₁`, `section5_nondegeneracy_D₂_inflow₂`), and an unconditional smooth non-constant-$q$ witness satisfying all hypotheses and conclusions of Theorem 2 (`theorem_2_variable_capacity_nonvacuous`).

Section 6 of the preprint discusses numerical discretizations and contour plots for the parabolic regime $\mu > 0$ with nonlocal competition, containing no analytical theorems beyond the boundary-truncation definitions formalized in `Model.lean`.

## Formalization Notes

All items below refer to line numbers in the compiled LaTeX source `Bratus2025.tex` (`arXiv:2512.08660v1`). Each minor typographical discrepancy in the preprint is resolved in the main formalization theorems and accompanied by an explicit Lean counterexample.

1. **Growth-rate numerator in Subsection 3.1 (`Bratus2025.tex:230`, `arXiv:2512.08660v1`)**:
   - **Preprint statement**: Under the heading *Monotone growth*, `Bratus2025.tex:230` prints $r(x) = \frac{\delta}{1+x}$ ($\delta > 0$, $v(t) \equiv v_0 > 0$), followed at `Bratus2025.tex:234-236` by
     $$Z(x,t) = \delta t - \frac{\delta}{v_0}\ln\!\left(\frac{1+x}{1+x-v_0 t}\right), \qquad \mu(x,t) = \frac{\delta x}{v_0} - \frac{\delta}{v_0}\ln(1+x).$$
   - **Mathematical resolution**: Direct differentiation yields $\partial_t Z + v_0 \partial_x Z = \frac{\delta x}{1+x}$ and $v_0 \partial_x \mu = \frac{\delta x}{1+x}$, matching the monotone growth function printed in Subsection 3.2 (`Bratus2025.tex:258`) and Section 4 (`Bratus2025.tex:299`). For $r(x) = \frac{\delta}{1+x}$, the integral is $\frac{\delta}{v_0}\ln\!\left(\frac{1+x}{1+x-v_0 t}\right)$ without the $\delta t$ term (`monotoneRationalTypoZ_eq_integral`).
   - **Lean verification**: `Papers.arxiv_2512_08660.monotoneRationalZ_solves_pde` and `Papers.arxiv_2512_08660.monotoneRationalMu_solves_pde` (`ClosedFormRational.lean`) establish exact PDE satisfaction for $r(x) = \frac{\delta x}{1+x}$, and `Papers.arxiv_2512_08660.errata_monotoneRationalGrowth_disproof` exhibits the discrepancy at interior points $(2,1) \in D_1^\circ$ and $(1/2, 1) \in D_2^\circ$ with $\delta = v_0 = 1$.

2. **Sign of logarithmic terms in Subsection 3.1 (`Bratus2025.tex:245-248`, `arXiv:2512.08660v1`)**:
   - **Preprint statement**: For $r(x) = \frac{\delta_1 x}{1+\delta_2 x^2}$ ($\delta_1, \delta_2 > 0$, $v(t) \equiv v_0 > 0$), `Bratus2025.tex:245-248` prints
     $$Z_{\mathrm{print}}(x,t) = \frac{\delta_1}{2 v_0 \delta_2}\ln\!\left(\frac{1+\delta_2(x-v_0 t)^2}{1+\delta_2 x^2}\right), \qquad \mu_{\mathrm{print}}(x,t) = -\frac{\delta_1}{2 v_0 \delta_2}\ln(1+\delta_2 x^2).$$
   - **Mathematical resolution**: Differentiating $Z_{\mathrm{print}}$ and $\mu_{\mathrm{print}}$ gives $-\frac{\delta_1 x}{1+\delta_2 x^2} = -r(x)$. Reversing the overall sign yields the exact solution for $+r(x)$:
     $$Z(x,t) = \frac{\delta_1}{2 v_0 \delta_2}\ln\!\left(\frac{1+\delta_2 x^2}{1+\delta_2(x-v_0 t)^2}\right), \qquad \mu(x,t) = \frac{\delta_1}{2 v_0 \delta_2}\ln(1+\delta_2 x^2).$$
   - **Lean verification**: `Papers.arxiv_2512_08660.nonmonotoneRationalZ_solves_pde` and `Papers.arxiv_2512_08660.nonmonotoneRationalMu_solves_pde` verify the sign-corrected formulas, and `Papers.arxiv_2512_08660.errata_nonmonotoneSign_disproof` (`ClosedFormRational.lean`) proves that $Z_{\mathrm{print}}$ and $\mu_{\mathrm{print}}$ solve the transport equation with $-r(x)$ rather than $+r(x)$, failing at $(2,1) \in D_1^\circ$ and $(1/2, 1) \in D_2^\circ$ for $(\delta_1, \delta_2, v_0) = (1, 1, 1)$.

3. **Boundary condition notation for $\mu$ on $D_2$ in Theorem 1 (`Bratus2025.tex:221`, `arXiv:2512.08660v1`)**:
   - **Preprint statement**: In the proof of Theorem 1 (`Bratus2025.tex:221`), the paper writes $\mu(x,0) = 0$ alongside the transport equation on $D_2 = \{(x,t) : 0 \le x < V(t),\ t \ge 0\}$.
   - **Mathematical resolution**: Since $V(0) = 0$, the region $D_2$ meets the boundary of the quadrant $[0,\infty) \times [0,\infty)$ along $x = 0$ ($t > 0$), where $\mu(0,t) = q\int_{V^{-1}(V(t))}^t r(\dots)\,d\tau = 0$.
   - **Lean verification**: `Papers.arxiv_2512_08660.characteristicMu_boundary_zero` (`ConstantCapacity.lean`) proves $\mu(0,t) = 0$ for all $t > 0$.

4. **Coefficient numerators in Theorem 2 (`Bratus2025.tex:425,445`, `arXiv:2512.08660v1`)**:
   - **Preprint statement**: In Theorem 2, `Bratus2025.tex:425` writes the numerator factor $q(x) - g(y_2)$ in the Riccati source term for $Z_2$, and `Bratus2025.tex:445` writes $q(y_1 + V(t)) - \varphi(y_1)$ in the Bernoulli equation for $w_1 = \exp(Z_1)$.
   - **Mathematical resolution**: Substituting $u_2(x,t) = \frac{q(y_2) g(y_2)}{g(y_2) + (q(y_2) - g(y_2)) e^{-Z_2(x,t)}}$ into $\partial_t u_2 + v(t)\partial_x u_2 = r(x,t)(q(x) - u_2)u_2$ requires the factor $q(x) - q(y_2)$ (matching $q(x) - q(y_1)$ in `Bratus2025.tex:407`), and along $x = y_1 + V(t)$ the quadratic coefficient in $w_1' = A w_1 + B w_1^2$ has numerator $q(y_1 + V(t)) - q(y_1)$.
   - **Lean verification**: `Papers.arxiv_2512_08660.solD₂Var_solves_pde` and `Papers.arxiv_2512_08660.bernoulli_reduction_D₁` (`VariableCapacity.lean`) prove the exact logistic PDE and Bernoulli ODE reductions with $q(x) - q(y_2)$ and $q(y_1 + V(t)) - q(y_1)$, while `Papers.arxiv_2512_08660.errata_eq425_numerator_disproof` and `Papers.arxiv_2512_08660.errata_eq445_numerator_disproof` (`VariableCapacityExamples.lean`) exhibit smooth non-constant-$q$ counterexamples proving that the printed numerators fail to satisfy the logistic PDE and Bernoulli ODE respectively.

5. **Spatial regularity of $r$ and denominator non-vanishing in Theorem 1 (`Bratus2025.tex:164-189`, `arXiv:2512.08660v1`)**:
   - **Preprint statement**: Theorem 1 (`Bratus2025.tex:164-189`) states only that $r(x,t) \ge 0$ is continuous on $[0,\infty) \times [0,\infty)$ and $q \in \mathbb{R}$ is constant (with smooth $\varphi, g$ and $\varphi(0)=g(0)$, $\varphi'(0)=g'(0)$), without stating continuous differentiability of $r$ in $x$, $q \neq 0$, or non-vanishing of the Bernoulli-logistic denominators $\varphi(y_1) + (q - \varphi(y_1))e^{-Z}$ and $g(y_2) + (q - g(y_2))e^{-\mu}$.
   - **Mathematical resolution**: Classical differentiation of $Z(x,t) = q\int_0^t r(x - V(t) + V(\tau), \tau)\,d\tau$ under the integral sign requires a continuous partial derivative $r_x$ on $[0,\infty) \times [0,\infty)$ (for instance, for continuous piecewise-linear $r(x,t) = 1 + |x - t - 1|$ with $v \equiv 1$ and $q = 1$, $Z$ and $u_1$ fail to be differentiable at $(2,1) \in D_1^\circ$), and avoiding finite-time blowup in $u_1, u_2$ requires $q \neq 0$ and non-vanishing denominators (automatically satisfied under biological bounds $0 \le \varphi, g \le q$ with $q > 0$, as proved in `solD₁Const_denom_pos` and `solD₂Const_denom_pos`).
   - **Lean verification**: `Papers.arxiv_2512_08660.theorem_1_constant_capacity` (`ConstantCapacity.lean`) proves Theorem 1 under continuous $r_x$ on $[0,\infty) \times [0,\infty)$, $q \neq 0$, and non-vanishing denominators, while `Papers.arxiv_2512_08660.errata_theorem1_continuous_r_disproof` and `Papers.arxiv_2512_08660.errata_theorem1_denominator_vanishing` (`ConstantCapacity.lean`) give explicit counterexamples showing non-differentiability/PDE failure under mere continuity of $r$ and denominator vanishing when $\varphi < 0 < q$.
