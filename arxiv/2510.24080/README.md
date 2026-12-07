# Integrable Nonlinear Oscillators with Polynomial Invariants (`arXiv:2510.24080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of Johannes Hagel, *Integrable nonlinear oscillators with polynomial invariants: construction, Poincaré geometry, and an analytic stability boundary* (`arXiv:2510.24080v1`).

## Scope & Overview

This formalization covers all mathematical definitions, derivations, algebraic identities, invariant conservation laws, stroboscopic Poincaré curves, critical thresholds, and analytic stability boundary theorems in `arXiv:2510.24080v1` (`Hagel_arXiv_integrable_full_v6.tex`):

1. **Courant–Snyder transformation, Hamiltonian non-conservation, and quadratic invariants (`Integrability.lean`, Sections 1–2.2, eqs. (2.1)–(2.34))**:
   - Equivalence of the linear Hill equation (`PaperLib.Analysis.ODE.IsHillLinearSolOn`) and the Ermakov auxiliary equation (`PaperLib.Analysis.ODE.IsErmakovSolOn`) under the Courant–Snyder transformation, together with the nonlinear normal-form equation (Section 1).
   - Time-dependent Hamiltonian formulation (2.1)–(2.2) and explicit proof that $H(z, p, t)$ is not conserved along solutions when $\dot{g}(t) \neq 0$.
   - General quadratic-in-momentum invariant ansatz (2.3), orbital derivative condition $\mathrm{d}I/\mathrm{d}t = 0$, equivalent 4-equation PDE system (2.4)–(2.7), and exact coefficient reduction (2.8)–(2.10).
   - Equivalence of the remaining compatibility equation (2.7) to the ODE system (2.11)–(2.13) for $m = 2$ and (2.14)–(2.17) for $m > 2$, specialization to constant frequency $\omega$ (eqs. (2.18)–(2.28)), the trigonometric 3-parameter envelope/coupling families (2.29)–(2.33), and conservation of the general polynomial invariant (2.34).
2. **Stroboscopic Poincaré geometry and critical thresholds (`PoincareCurve.lean`, Sections 2.3–3, eqs. (2.35)–(3.5))**:
   - Explicit quadratic-case invariant `hagelInvariant` (2.35), Ermakov identity $\alpha_2(\omega^2\alpha_2 + \tfrac{1}{2}\ddot{\alpha}_2) - \tfrac{1}{4}\dot{\alpha}_2^2 = \omega^2(A^2 - R^2)$ with $R = \sqrt{B^2 + C^2}$, and completion-of-squares decomposition (2.36).
   - Stroboscopic Poincaré sections at $t_k = k\pi/\omega$ (for $C = 0$) and phase-shifted sections at $t_k(\varphi) = (\varphi/2 + k\pi)/\omega$ (for general $B = R\cos\varphi, C = R\sin\varphi$), two-branch algebraic resolution (3.1)–(3.2), and cubic discriminant characterization of the critical integral $I_{0,\mathrm{crit}} = \tfrac{1}{3}\omega^6(A^2 - R^2)^3$, critical amplitude $z_{\mathrm{crit}}(\omega) = \tfrac{1}{2}\omega^2(A-R)(A+R)^{3/2}$, and saddle barrier $z_{\mathrm{sad}}(\omega) = -2 z_{\mathrm{crit}}(\omega)$ (eqs. (3.3)–(3.5)).
   - Compactness of the subcritical connected energy well $[z_{\mathrm{left}}, z_{\mathrm{right}}] \subset (z_{\mathrm{sad}}, z_{\mathrm{crit}})$ and rigorous rational bounds for the numerical parameters of Sections 2.3 and 3 ($A = 1.3, B = 0.9, C = 0$, $\omega \in \{1.23, 1.4\}$, $z_0 \in \{0.35, 1.2, 1.4\}$).
3. **Courant–Snyder autonomous reduction and subcritical compact trapping (`StabilityBoundary.lean`, Section 3)**:
   - Global smooth bijectivity and bilateral linear growth bounds of the Courant–Snyder phase map $\tau = \varphi(t) = \int_{t_0}^t \alpha_2(s)^{-1}\,\mathrm{d}s$ and its inverse $t = \psi(\tau)$ when $R < A$.
   - Bidirectional trajectory equivalence between the non-autonomous oscillator $z'' + \omega^2 z + g(t)z^2 = 0$ and the autonomous planar Hamiltonian system $u' = v,\; v' = -Ku - u^2$ with $K = \omega^2(A^2 - R^2)$ and conserved energy $v^2 + Ku^2 + \tfrac{2}{3}u^3 = I_0$.
   - Local and global initial-value uniqueness and subcritical compact trapping via `PaperLib.Analysis.ODE.CompactExit`.
4. **Physical-time boundedness, homoclinic separatrix, supercritical blow-up, and benchmarks (`StabilityAnalysis.lean`, Section 3, Theorem 1 & eqs. (3.4)–(3.5))**:
   - Global existence, uniqueness, and uniform boundedness in physical time $t \in \mathbb{R}$ throughout the subcritical energy well ($I_0 < I_{0,\mathrm{crit}}$ and $z_{\mathrm{sad}}(\omega) < z_0 < z_{\mathrm{crit}}(\omega)$ at phase-aligned initial time).
   - Sharp boundary global boundedness at both critical endpoints: the constant hyperbolic saddle equilibrium at $z_0 = z_{\mathrm{sad}}(\omega)$ and the explicit $\operatorname{sech}^2$ homoclinic separatrix $u(\tau) = -K + \tfrac{3}{2}K\operatorname{sech}^2(\sqrt{K}\tau/2)$ at $z_0 = z_{\mathrm{crit}}(\omega)$.
   - Nonexistence of global forward solutions and finite-time blow-up ($z(t) \to -\infty$ as $t \to T_{\mathrm{phys}}^-$) in the supercritical regime ($I_0 > I_{0,\mathrm{crit}}$) and outside the saddle barrier ($z_0 < z_{\mathrm{sad}}(\omega)$).
   - Verification of the Section 3 benchmark trajectories at $\omega = 1.4$ ($z_0 = 1.2$ globally bounded; $z_0 = 1.4$ escaping in finite time) and counterexamples clarifying the domain hypotheses of Theorem 1 (see `## Formalization Notes`). (Figure 3's numerical grid sweep over $\omega \in \{0.8, 1.0, 1.2, 1.4, 1.6, 1.8\}$ is an empirical illustration of the exact analytic boundary curve (3.4)–(3.5) proved in `PoincareCurve.lean` and `StabilityAnalysis.lean`.)

## Module Map

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2510_24080.lean`](Papers/arxiv_2510_24080/) | Top-level umbrella re-exporting all four modules |
| [`Papers/arxiv_2510_24080/Integrability.lean`](Papers/arxiv_2510_24080/Integrability.lean) | Courant–Snyder equivalence, Hamiltonian non-conservation, invariant PDE system, trigonometric 3-parameter families, and general invariant conservation |
| [`Papers/arxiv_2510_24080/PoincareCurve.lean`](Papers/arxiv_2510_24080/PoincareCurve.lean) | Quadratic invariant, Ermakov identity, stroboscopic curves, critical discriminant thresholds, compact subcritical wells, and parameter bounds |
| [`Papers/arxiv_2510_24080/StabilityBoundary.lean`](Papers/arxiv_2510_24080/StabilityBoundary.lean) | Phase-time diffeomorphism, autonomous planar reduction, solution uniqueness, and subcritical compact trapping |
| [`Papers/arxiv_2510_24080/StabilityAnalysis.lean`](Papers/arxiv_2510_24080/StabilityAnalysis.lean) | Physical-time subcritical boundedness, saddle and homoclinic boundary orbits, supercritical blow-up, benchmarks, and Theorem 1 counterexamples |
| `## Formalization Notes` | Formalization notes documented in `arXiv:2510.24080v1` with Lean counterexamples and adjusted formulations |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`Hagel_arXiv_integrable_full_v6.tex`) of Johannes Hagel, *Integrable nonlinear oscillators with polynomial invariants: construction, Poincaré geometry, and an analytic stability boundary* (`arXiv:2510.24080v1`), together with their Lean 4 counterexamples and adjusted formulations in `Papers.arxiv_2510_24080`.

### 1. Sign of the Exponent in the Intermediate Display of Eq. (3.3) (`arXiv:2510.24080v1`, Section 3, eq. (3.3))

- **Compiled statement**: Eq. (3.3) states
  $$I_{0,\mathrm{crit}} = \tfrac{4}{27}\,[\omega^2(A-R)]^3 \Bigl(\tfrac{2}{3}(A+R)^{-3/2}\Bigr)^2 = \tfrac{1}{3}\,\omega^6(A^2-R^2)^3.$$
- **Mathematical issue**: For the depressed cubic $c_2 z^2 + c_3 z^3$ with $c_2 = \omega^2(A-R)$ and $c_3 = \tfrac{2}{3}(A+R)^{-3/2}$, the repeated-root critical level is $\tfrac{4}{27} c_2^3 c_3^{-2}$, where the factor $c_3$ carries exponent $-2$ rather than $+2$. With exponent $+2$, the middle expression evaluates to $\tfrac{16}{243}\omega^6(A-R)^3(A+R)^{-3}$, which differs from the final expression $\tfrac{1}{3}\omega^6(A^2-R^2)^3$ for all $\omega > 0$ and $0 \le R < A$. The final right-hand side $\tfrac{1}{3}\omega^6(A^2-R^2)^3$ is exact.
- **Lean witness & repair (`Papers/arxiv_2510_24080/PoincareCurve.lean`)**:
  - Counterexample witness: `middle_expr_3_3_ne_criticalIntegral` proves $\tfrac{4}{27}[\omega^2(A-R)]^3\bigl(\tfrac{2}{3}(A+R)^{-3/2}\bigr)^2 \neq I_{0,\mathrm{crit}}$ at $(\omega, A, R) = (1, 1.3, 0.9)$.
  - Adjusted formulation: `criticalIntegral_eq_corrected_middle` proves $\tfrac{4}{27}[\omega^2(A-R)]^3\bigl(\tfrac{2}{3}(A+R)^{-3/2}\bigr)^{-2} = \tfrac{1}{3}\omega^6(A^2-R^2)^3 = I_{0,\mathrm{crit}}$.

### 2. Lower Saddle Barrier on the Negative Branch (`arXiv:2510.24080v1`, Section 3, Theorem 1)

- **Compiled statement**: Theorem 1 states: *"For initial conditions $p(0)=0$, $z(0)=z_0$ the motion is bounded as long as $z_0<z_{\mathrm{crit}}(\omega)$. Above this threshold the stroboscopic curve opens and the trajectory leaves the bounded domain."*
- **Mathematical issue**: The subcritical potential well $I_0(z_0) = \omega^2(A-R)z_0^2 + \tfrac{2}{3}(A+R)^{-3/2}z_0^3 < I_{0,\mathrm{crit}}$ is bounded on the left by the hyperbolic saddle point
  $$z_{\mathrm{sad}}(\omega) = -\omega^2(A-R)(A+R)^{3/2} = -2\,z_{\mathrm{crit}}(\omega) < 0.$$
  For $z_0 < z_{\mathrm{sad}}(\omega)$, the inequality $z_0 < z_{\mathrm{crit}}(\omega)$ (and even $I_0(z_0) < I_{0,\mathrm{crit}}$) still holds, yet the initial point lies outside the bounded potential well to the left of the saddle barrier, and the solution escapes to $-\infty$ in finite time.
- **Lean witness & repair (`Papers/arxiv_2510_24080/StabilityAnalysis.lean`)**:
  - Counterexample witness: `counterexample_negative_z0_escapes` proves that for $A = 1.3, B = 0.9, C = 0, \omega = 1.4$, and $z_0 = -3, p(0) = 0$, we have $z_0 < z_{\mathrm{crit}}(1.4)$, yet no global forward solution exists and $z(t) \to -\infty$ in finite time.
  - Adjusted formulation: `subcritical_global_bounded_zero_C` establishes global existence, uniqueness, and uniform boundedness on $\mathbb{R}$ throughout the full open potential well $z_{\mathrm{sad}}(\omega) < z_0 < z_{\mathrm{crit}}(\omega)$ (and `global_bounded_at_saddleAmplitude`, `global_bounded_at_criticalAmplitude` establish boundedness on both endpoints), while `below_saddle_escape_zero_C` proves finite-time blow-up for $z_0 < z_{\mathrm{sad}}(\omega)$.

### 3. Phase Alignment of Initial Time when $C \neq 0$ (`arXiv:2510.24080v1`, Section 3, Theorem 1)

- **Compiled statement**: After writing $\alpha_2(t) = A + R\cos(2\omega t - \varphi)$ with $R = \sqrt{B^2 + C^2}$, Theorem 1 states the threshold $z_0 < z_{\mathrm{crit}}(\omega)$ for initial conditions at $t = 0$ ($z(0) = z_0, p(0) = 0$).
- **Mathematical issue**: The stroboscopic curve (3.1)–(3.2) holds at the phase-aligned stroboscopic times $t_k(\varphi) = (\varphi/2 + k\pi)/\omega$, where $\alpha_2(t_k(\varphi)) = A + R$ and $\dot{\alpha}_2(t_k(\varphi)) = 0$. When $C \neq 0$, at $t = 0$ one has $\alpha_2(0) = A < A + R$ and $\dot{\alpha}_2(0) = 2\omega C \neq 0$, so the invariant $I(z_0, 0, 0)$ can exceed $I_{0,\mathrm{crit}}$ even when $0 < z_0 < z_{\mathrm{crit}}(\omega)$.
- **Lean witness & repair (`Papers/arxiv_2510_24080/StabilityAnalysis.lean`)**:
  - Counterexample witness: `counterexample_nonzero_C_escapes` proves that for $A = 1.3, B = 0, C = 0.9, \omega = 1.4$, and $z_0 = 1, p(0) = 0$, we have $0 < z_0 < z_{\mathrm{crit}}(1.4)$, yet $I(1, 0, 0) > I_{0,\mathrm{crit}}$ and $z(t) \to -\infty$ in finite time.
  - Adjusted formulation: `subcritical_global_bounded_shiftedZero` and `supercritical_escape_shiftedZero` formulate Theorem 1 at the phase-aligned initial time $t_0(\varphi) = \varphi/(2\omega)$, and `existsUnique_global_bounded_of_subcritical`, `supercritical_escape_and_blowup` give the exact invariant-energy stability boundary for arbitrary $(t_0, z_0, p_0)$.

## Source & Attribution

- **Title**: *Integrable nonlinear oscillators with polynomial invariants: construction, Poincaré geometry, and an analytic stability boundary*
- **Author / Creator**: Johannes Hagel
- **Copyright Notice**: Copyright © 2025 Johannes Hagel
- **Source Identifier & URL**: `arXiv:2510.24080v1` (<https://arxiv.org/abs/2510.24080>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adaptation of the mathematical definitions, statements, and proofs from `arXiv:2510.24080v1`.
- **Non-Endorsement**: No endorsement of this formalization by Johannes Hagel or any affiliated institution is implied.
