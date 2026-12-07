# Going with the Flow: Solving for Symmetry-Driven PDE Dynamics with Physics-Informed Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical PDE symmetry-reduction theory, variational template closures, differential-algebraic equation (DAE) index reduction, coupled PDE-DAE Physics-Informed Neural Network (PINN) collocation framework, and canonical PDE case studies from `arXiv:2509.15963v1`.

## Formalization Notes

The notes below record sign, parenthesization, and exponent-denominator discrepancies observed in compiled equations of `AA_main_Arxiv.tex` (`arXiv:2509.15963v1`, submitted 2025-09-19), along with their corresponding counterexamples on smooth exact PDE solutions and amended statements in `namespace Papers.arxiv_2509_15963`.

---

### 1. Convective/Scaling Term Signs in the Index-Reduced Constraint (`Section 3`, lines 352–357)

- **Source location (`arXiv:2509.15963v1`)**: `AA_main_Arxiv.tex`, Section 3 (*Index-reduction*), unnumbered display on lines 352–357.
- **Note**: Substituting $\partial_\tau w$ from Eq. `\label{eq:PDE_transformed_final}` (lines 231–234),
  $$\sigma \left( \frac{\partial_\tau B}{B}\, w - \frac{\partial_\tau A}{A}\, y\, \partial_y w - \frac{\partial_\tau c}{A}\, \partial_y w + \partial_\tau w \right) = \mathcal{L}_y(w)$$
  (where $\sigma = \mathrm{sgn}(t - t^*) \in \{-1, +1\}$, so $\sigma^2 = 1$), into $L_{\mathrm{cons}}(\partial_\tau w) = 0$ isolates
  $$\partial_\tau w = \sigma \mathcal{L}_y(w) - \frac{\partial_\tau B}{B}\, w + \frac{\partial_\tau A}{A}\, y\, \partial_y w + \frac{\partial_\tau c}{A}\, \partial_y w.$$
  In lines 353–356, the last two terms inside $L_{\mathrm{cons}}(\dots)$ retain minus signs ($-\frac{\partial_\tau A}{A}\, y\, \partial_y w - \frac{\partial_\tau c}{A}\, \partial_y w$) instead of flipping to plus signs when moved across the equality (compare Section 5.4, Eq. `\label{eq:burgersMN}`, line 1102, where the analogous isolation carries $+$ signs).
- **Lean counterexample & amended statement (`SymmetryReduction.lean`)**:
  - Counterexample: `erratum_index_reduction_sign_counterexample` evaluates both expressions on the 1D heat equation $\partial_t u = \partial_{xx}^2 u$ ($a = -2, b = 1, \sigma = 1$) with its exact fundamental Gaussian solution ($A(\tau) = e^\tau$, $B(\tau) = (2\pi)^{-1/2} e^{-\tau}$, $c(\tau) = 0$, $\tau(t) = \frac{1}{2}\ln(2t)$, $w(y, \tau) = e^{-y^2/2}$) and the Section 3(iii) amplitude template constraint $L_{\mathrm{cons}}(f) = \int_{-1}^1 f(y) e^{-y^2/2}\, \mathrm{d}y$ at $t = 1/2$ ($\tau = 0$). All symmetry-reduction and constraint hypotheses hold and both the unexpanded and expanded index-1 equations hold (via `index_reduction_integral_of_dynamicAnsatz`), while the literal minus-sign expression equals $\int_{-1}^1 2 y^2 e^{-y^2}\, \mathrm{d}y > 0$.
  - Amended theorems: `index_reduction_substituted`, `index_reduction_of_dynamicAnsatz`, `index_reduction_pinning_of_dynamicAnsatz`, and `index_reduction_integral_of_dynamicAnsatz`.

---

### 2. Co-Moving Advection Sign in the Nagumo Case Study (`Section 5.1`, Eq. `\label{eq:nagumo_MN}`, line 503)

- **Source location (`arXiv:2509.15963v1`)**: `AA_main_Arxiv.tex`, Section 5.1, Eq. `\label{eq:nagumo_MN}` (lines 502–504; compare Eq. `\label{eq:nagumotheory}` on line 489, Eq. `\label{eq:solcomoving}` on line 496, and lines 559–561).
- **Note**: Under the co-moving ansatz $u(x, t) = w(x - c(t), t)$, the chain rule gives $\partial_t u = \partial_t w - \frac{\mathrm{d}c}{\mathrm{d}t}\, \partial_y w$ at $y = x - c(t)$, so substituting into $\partial_t u = \partial_{xx}^2 u + u(1 - u)(u - a)$ yields $+\frac{\mathrm{d}c}{\mathrm{d}t}\, \partial_y w$ on the right-hand side:
  $$\partial_t w = \partial_{yy}^2 w + w(1 - w)(w - a) + \frac{\mathrm{d}c}{\mathrm{d}t}\, \partial_y w.$$
  Eq. `\label{eq:nagumo_MN}` prints $-\frac{\mathrm{d}c}{\mathrm{d}t}\, \partial_y w$, which corresponds to the opposite coordinate convention $u(x, t) = w(x + c(t), t)$ (under which the front speed is $+\sqrt{2}(1/2 - a) \approx +0.692965$ for $a = 0.01$ as reported on lines 559–561, rather than $\frac{\mathrm{d}c}{\mathrm{d}t} = -\sqrt{2}(1/2 - a)$ in Eq. `\label{eq:nagumotheory}`).
- **Lean counterexample & amended statements (`NagumoDiffusion.lean`)**:
  - Counterexample: `erratum_nagumo_comoving_sign_counterexample` shows that for $a = 1/100$ (`0.01`), the paper's analytical front $w(y, t) = (1 + e^{-y/\sqrt{2}})^{-1}$ with $c(t) = -\sqrt{2}(1/2 - a) t$ solves Eq. `\label{eq:nagumo}` via $u(x, t) = w(x - c(t), t)$ and satisfies the template constraint `\label{eq:tempnagumo}` on $[-30, 30]$, whereas at $(y, t) = (0, 0)$ the literal right-hand side of Eq. `\label{eq:nagumo_MN}` is nonzero while $\partial_t w(0, 0) = 0$.
  - Amended theorems: `nagumo_comoving_iff` (for $u(x, t) = w(x - c(t), t)$) and `nagumo_comoving_plus_shift_iff` (for $u(x, t) = w(x + c(t), t)$).

---

### 3. Template Functional Parenthesization and Amplitude Scaling Exponent Sign in 1D/2D Diffusion (`Section 5.2`, Eq. `\label{eq:origtemplate}` line 636, line 701, and line 841)

- **Source location (`arXiv:2509.15963v1`)**: `AA_main_Arxiv.tex`, Section 5.2.1, Eq. `\label{eq:origtemplate}` (line 636) and line 701; Section 5.2.2, line 841.
- **Discrepancies**:
  1. In Eq. `\label{eq:origtemplate}` (line 636), the square exponent is printed inside the outer parentheses as $\int_{y_{\min}}^{y_{\max}} \left(w - B T\left(\frac{\zeta}{A}\right)^2\right) \mathrm{d}\zeta$ rather than squaring the $L^2$ residual $\int_{y_{\min}}^{y_{\max}} \left(w(\zeta) - B T\left(\frac{\zeta}{A}\right)\right)^2 \mathrm{d}\zeta$ (as in Section 3, Eq. `\label{eq:loss_template}`) needed to obtain the two orthogonality conditions in Eq. `\label{eq:template_diffusion}` (line 646) at $A = B = 1$.
  2. In Section 5.2.1 (line 701) and Section 5.2.2 (line 841), with $G \equiv \partial_\tau B / B$ and $C \equiv \partial_\tau A / A$ (lines 631, 805), substituting $e^{C_{\mathrm{steady}} \tau} = \frac{\sqrt{2 C_{\mathrm{steady}}}}{A_0} (t + t_0)^{1/2}$ (lines 694–695) into $B = B_0 e^{G_{\mathrm{steady}} \tau}$ (line 691) yields
     $$B(\tau(t)) \propto (t + t_0)^{+G_{\mathrm{steady}} / (2 C_{\mathrm{steady}})}$$
     (which evaluates to $-1/2$ in 1D when $G_{\mathrm{steady}} / C_{\mathrm{steady}} = -1$, and to $-1$ in 2D when $G_{\mathrm{steady}} / C_{\mathrm{steady}} = -2$). Lines 701 and 841 write an extra minus sign $(t + t_0)^{-G_{\mathrm{steady}} / (2 C_{\mathrm{steady}})}$, which would evaluate to $+1/2$ and $+1$ respectively.
- **Lean counterexamples & amended statements (`NagumoDiffusion.lean`)**:
  - Counterexamples: `erratum_diffusion1D_template_functional_counterexample` (on $[-8, 8]$ with $w = T = e^{-y^2}$) and `erratum_diffusion_amplitude_exponent_sign_counterexample` / `erratum_diffusion2D_amplitude_exponent_sign_counterexample` (on the exact 1D and 2D Gaussian heat kernels at $t = 4$).
  - Amended theorems: `diffusion1D_template_critical_iff` and `diffusion_steady_rates_scaling`.

---

### 4. Rescaled PME Signs and Steady-State Exponent Denominator (`Section 5.3`, Eq. `\label{eq:pmeMN}` line 917, and lines 980–983)

- **Source location (`arXiv:2509.15963v1`)**: `AA_main_Arxiv.tex`, Section 5.3, Eq. `\label{eq:pmeMN}` (line 917) and lines 980–983.
- **Discrepancies**:
  1. Substituting $u(r, t) = B(\tau(t))\, w(r / A(\tau(t)), \tau(t))$ (line 911) and $\partial_t \tau = B A^{-2}$ (line 917) into $\partial_t u = \partial_{rr}^2(u^2) + \frac{1}{r}\partial_r(u^2)$ gives by the chain rule and `\label{eq:scalingpme}`:
     $$\partial_\tau w + \frac{\partial_\tau B}{B}\, w - \frac{\partial_\tau A}{A}\, \rho\, \partial_\rho w = \partial_{\rho\rho}^2(w^2) + \frac{1}{\rho}\partial_\rho(w^2).$$
     Eq. `\label{eq:pmeMN}` prints $-\frac{\partial_\tau B}{B}\, w + \frac{\partial_\tau A}{A}\, \rho\, \partial_\rho w$, which holds when the focusing hole-shrinking rates are parameterized with opposite sign ($A(\tau) = A_0 e^{-C\tau}, B(\tau) = B_0 e^{-G\tau}$, i.e., $\partial_\tau A / A = -C$ and $\partial_\tau B / B = -G$).
  2. Integrating $\partial_t \tau = B A^{-2}$ at constant logarithmic rates $C_{\mathrm{steady}}, G_{\mathrm{steady}}$ yields $B A^{-2} \propto e^{\pm(G_{\mathrm{steady}} - 2 C_{\mathrm{steady}})\tau}$, so the temporal scaling exponents of $A$ and $B$ have denominator $2 C_{\mathrm{steady}} - G_{\mathrm{steady}}$:
     $$\alpha = \frac{C_{\mathrm{steady}}}{2 C_{\mathrm{steady}} - G_{\mathrm{steady}}} = \frac{1}{2 - G_{\mathrm{steady}}/C_{\mathrm{steady}}}, \qquad \beta = \frac{G_{\mathrm{steady}}}{2 C_{\mathrm{steady}} - G_{\mathrm{steady}}} = \frac{G_{\mathrm{steady}}/C_{\mathrm{steady}}}{2 - G_{\mathrm{steady}}/C_{\mathrm{steady}}}.$$
     At the PINN-predicted ratio $G_{\mathrm{steady}} / C_{\mathrm{steady}} = 0.831677$ (line 893), these formulas reproduce the paper's reported numerical values $\alpha \approx 0.85593$ and $\beta \approx 0.711856$ (lines 981, 983), whereas the printed denominator $2 G_{\mathrm{steady}} - C_{\mathrm{steady}}$ on lines 980 and 983 would give $1 / (2 \times 0.831677 - 1) \approx 1.50749$.
- **Lean counterexample & amended statements (`PorousMediumBurgers.lean`)**:
  - Counterexample: `erratum_pme_sign_and_exponent_counterexample` tests both formulas on the smooth radial Barenblatt paraboloid solution $u(r, t) = t^{-1/2} - \frac{r^2}{16 t}$ ($r > 0, t > 0$), where $A(\tau) = e^{\tau/4}$, $B(\tau) = e^{-\tau/2}$ ($C_{\mathrm{steady}} = 1/4, G_{\mathrm{steady}} = -1/2$), $\tau(t) = \ln t$, and $w(\rho, \tau) = 1 - \rho^2/16$; numerical ratio verification is given in `pme_numerical_ratio_check`.
  - Amended theorems: `pmeAxisym_rescaled_iff`, `pmeAxisym_focusing_rescaled_iff`, `pme_steady_rates_scaling`, and `pme_focusing_steady_rates_scaling`.

## Source & Attribution

- **Title**: *Going with the Flow: Solving for Symmetry-Driven PDE dynamics with Physics-informed Neural Networks*
- **Author(s)**: Michail E. Kavousanakis, Gianluca Fabiani, Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis G. Kevrekidis
- **Copyright**: Copyright © 2025 Michail Kavousanakis, Gianluca Fabiani, Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis Kevrekidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15963 (`arXiv:2509.15963v1`, submitted 2025-09-19); arXiv `math.AP` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All formalized definitions, lemmas, and theorems live in `namespace Papers.arxiv_2509_15963` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external pillar assumptions:

- **Formalized analytical content (Sections 2–5)**:
  1. General $d$-dimensional autonomous evolution PDEs, time-translation invariance, anisotropic self-similar ansätze and stationary profile equations, and 1D scale-translation equivariant operators under dynamic modulation $u(x, t) = B(\tau(t))\, w((x - c(\tau(t))) / A(\tau(t)), \tau(t))$ with time rescaling $\partial_t \tau = \sigma A^a B^{b - 1}$.
  2. Algebraic closure strategies (pointwise pinning, mass conservation under $A B = 1$ scaling, and variational $L^2$ template-mismatch differentiation with respect to $(A, B, c)$ and along $B = 1 / A$) together with index-2 to index-1 DAE differentiation.
  3. Coupled PDE-DAE PINN collocation loss functionals ($\mathcal{E}_{\mathrm{pde}}, \mathcal{E}_{\mathrm{alg}}, \mathcal{E}_{\mathrm{bc}}, \mathcal{E}_{\mathrm{ic}}, \mathcal{E}_{\mathrm{total}}$), warm-up preconditioning (Remark 4.1), exact zero-loss characterizations, global optimality of classical solutions, and $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `Real.tanh`-activated feedforward neural networks (`NeuralNetwork.ANNChain`).
  4. Analytical PDE transformations, closure equations, feedforward network architectures, initial/template profiles, steady-state similarity exponent derivations, and exact closed-form benchmark solutions across all four case studies:
     - **Case Study 1 (Section 5.1 — Nagumo PDE)**: translation equivariance, exact traveling front $w(x) = (1 + e^{-x / \sqrt{2}})^{-1}$ with speed $c'(t) = -\sqrt{2}(1/2 - a)$, co-moving frame reduction, and piecewise-ramp initial/template profile on $[-30, 30]$.
     - **Case Study 2 (Section 5.2 — 1D & 2D Diffusion)**: scale-shift equivariance ($a = -2, b = 1$), 1D and 2D dynamically rescaled diffusion equations, 1D and 2D variational template-mismatch critical-point equivalences, steady-state rate integration $e^{C_{\mathrm{steady}} \tau} = \frac{\sqrt{2 C_{\mathrm{steady}}}}{A_0} (t + t_0)^{1/2}$, and stationary 1D/2D Gaussian self-similar profiles ($G / C = -1$ in 1D, $G / C = -2$ in 2D).
     - **Case Study 3 (Section 5.3 — Axisymmetric 2D Porous Medium Equation)**: Cartesian-to-radial Laplacian equivalence $\Delta(u^2) = \partial_{rr}^2(u^2) + \frac{1}{r}\partial_r(u^2)$ on $\mathbb{R}^2 \setminus \{0\}$, $B^2 A^{-2}$ scaling, dynamically rescaled and focusing-frame PME equations, step-template orthogonality and pinning closures, temporal scaling exponents $\alpha = \frac{C_{\mathrm{steady}}}{2 C_{\mathrm{steady}} - G_{\mathrm{steady}}}$ and $\beta = \frac{G_{\mathrm{steady}}}{2 C_{\mathrm{steady}} - G_{\mathrm{steady}}}$ ($2\alpha - \beta = 1$) verified at $G_{\mathrm{steady}} / C_{\mathrm{steady}} = 0.831677$, and an exact radial Barenblatt paraboloid solution.
     - **Case Study 4 (Section 5.4 — Viscous Burgers Equation)**: two-parameter scaling and unique $A B = 1$ invariance ($A^{-3}$ scaling), dynamically rescaled Burgers PDE, coupled $B = 1 / A$ variational template conditions, the classical Cole–Hopf transformation (`coleHopf_solves_burgers`), and Whitham's analytical `erfc` self-similar single-hump solution (`whithamBurgersSol`) with strict denominator positivity, classical Burgers PDE satisfaction, total spatial mass $\int_{\mathbb{R}} u(x, t)\, \mathrm{d}x = A^*$, stationary rescaled profile satisfaction, and joint zero-collocation-loss benchmark verification.
- **Empirical computation boundary**: the `MATLAB` `dlnetwork` L-BFGS numerical optimization runs, collocation training loss curves, and plotted snapshots in Section 5 (Figures 1–5) are empirical numerical illustrations and are not formalized as convergence theorems over floating-point training trajectories.

## Section-to-Module Mapping

| Paper Section (`AA_main_Arxiv.tex`) | Module | Representative Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2509_15963/SymmetryReduction.lean` | `IsEvolutionPDESolution`, `selfSimilarAnsatz_pde_iff`, `IsScaleShiftEquivariant`, `dynamicAnsatz`, `transformed_pde_iff`, `transformed_pde_final_iff`, `deriv_tau_transformed_pde_iff` |
| Section 3 | `Papers/arxiv_2509_15963/SymmetryReduction.lean` | `pinningConstraint`, `massConstraint`, `integral_scaleShiftProfile`, `templateMismatch_critical_iff`, `hasDerivAt_templateMismatch_invScale`, `index_reduction_substituted`, `index_reduction_pinning_of_dynamicAnsatz`, `index_reduction_integral_of_dynamicAnsatz`, `erratum_index_reduction_sign_counterexample` |
| Section 4 & Remark 4.1 | `Papers/arxiv_2509_15963/DaeCollocation.lean` | `daeTotalLoss`, `daeTotalLoss_eq_zero_iff`, `isMinOn_daeTotalLoss_of_exact`, `warmupLoss`, `contDiff_realizeTanhField1D`, `contDiff_realizeTanhField2D`, `contDiff_realizeTanhParams` |
| Section 5.1 (Nagumo PDE) | `Papers/arxiv_2509_15963/NagumoDiffusion.lean` | `nagumoOp`, `nagumoFrontProfile`, `nagumoWaveSpeed`, `nagumoTravelingWave_isEvolutionPDESolution`, `nagumo_comoving_iff`, `nagumoRampIC`, `nagumoFieldArch`, `nagumoSpeedArch` |
| Section 5.2 (1D & 2D Diffusion) | `Papers/arxiv_2509_15963/NagumoDiffusion.lean` | `diffusion1D_rescaled_iff`, `diffusion_steady_rates_scaling`, `diffusion1D_stationary_gaussian_iff`, `diffusion2D_rescaled_iff`, `templateMismatch2D_critical_iff`, `diffusion2D_stationary_gaussian_iff` |
| Section 5.3 (2D Axisymmetric PME) | `Papers/arxiv_2509_15963/PorousMediumBurgers.lean` | `pmeAxisymOp_eq_cartesian_laplacian`, `pmeAxisym_rescaled_iff`, `pmeAxisym_focusing_rescaled_iff`, `pme_steady_rates_scaling`, `pme_numerical_ratio_check`, `pmeBarenblattSol_solves_pme2d` |
| Section 5.4 (Viscous Burgers) | `Papers/arxiv_2509_15963/PorousMediumBurgers.lean` | `burgers_scale_prefactors_eq_iff`, `burgers_rescaled_iff`, `burgersTemplateMismatch_critical_iff`, `coleHopf_solves_burgers`, `whithamBurgersSol_solves_burgers`, `integral_whithamBurgersSol`, `whithamRescaledProfile_section54_benchmark_nonvacuous` |
| Umbrella | `Papers/arxiv_2509_15963.lean` | Re-exports all four modules above |
