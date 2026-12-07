# Control Strategies for Magnetized Plasma: A Polar Coordinates Framework

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Propositions 1 and 2 (`prop:istctrl_1`, `prop:istctrl_2`): Sign of the Instantaneous Feedback Control Ratio

- **Source location (`arXiv:2511.10214v2`)**:
  - Section 3.1, Proposition 1, equations `eq:Bk_strategy1_h` and `eq:Bk_strategy1` (`book_chapter_plasmi.tex`, lines 318 and 334).
  - Section 3.2, Proposition 2, equations `eq:Bk_strategy2_h` and `eq:Bk_strategy2` (`book_chapter_plasmi.tex`, lines 381 and 396).
- **Statement in source**:
  For the rescaled one-step quadratic objectives $\mathcal{J}_k^{N,h}(B_k)$ (`eq:discr_J_strategy1`) and $\mathcal{J}^{h,N}(B_m)$ (`eq:J_discr_strategy2`) under the predictive dynamics `eq:explicit_dinamics`, the feedback controls are written with a positive sign inside the box projection:
  $$B_k = \mathbb{P}_{[-M,M]}\!\left(\frac{\mathcal{R}_{v,k}^{N,n} + \mathcal{R}_{r,k}^{N,n}}{\gamma + \mathcal{S}_{v,k}^{N,n} + \mathcal{S}_{r,k}^{N,n}}\right), \qquad B_m = \mathbb{P}_{[-M,M]}\!\left(\frac{\mathcal{R}_{r,m}^{N,n} + \mathcal{R}_{v,m}^{N,n}}{\gamma + \mathcal{S}_{r,m}^{N,n} + \mathcal{S}_{v,m}^{N,n}}\right),$$
  and similarly in the $h \to 0$ limits `eq:Bk_strategy1` and `eq:Bk_strategy2`.
- **Explanation of discrepancy**:
  Substituting $v_{r_i}^{n+1} = a_i + h v_{\theta_i}^n u$ and $r_i^{n+1} = r_i^n + h a_i + h^2 v_{\theta_i}^n u$ into the rescaled quadratic objectives yields
  $$\mathcal{J}_k^{N,h}(u) = \frac{1}{2} h^2 (\gamma + \mathcal{S}_{v,k} + \mathcal{S}_{r,k}) u^2 + h^2 (\mathcal{R}_{v,k} + \mathcal{R}_{r,k}) u + D,$$
  whose linear coefficient is $+h^2(\mathcal{R}_{v,k} + \mathcal{R}_{r,k})$ (and analogously $+h^2(\mathcal{R}_{r,m} + \mathcal{R}_{v,m})$ in Strategy Two). Setting the derivative with respect to $u$ to zero gives the unconstrained minimizer $u^* = -(\mathcal{R}_{v,k} + \mathcal{R}_{r,k}) / (\gamma + \mathcal{S}_{v,k} + \mathcal{S}_{r,k})$ with a minus sign, so the unique minimizer on $[-M, M]$ is $\mathbb{P}_{[-M,M]}(u^*)$.
- **Lean counterexamples**:
  In `Papers/arxiv_2511_10214/Errata.lean` (`Papers.arxiv_2511_10214.erratum_prop1_sign_counterexample` and `erratum_prop2_sign_counterexample`), taking a single particle with $r = 1 > 0$, $\theta = 0$, $v_r = 1$, $v_\theta = 1$, $E_r = 0$, $h = 1$, $\alpha_v = 1$, $\beta_v = \alpha_r = \beta_r = 0$, $\gamma = 1$, $\hat{v}_r = 0$, and $M = 10$ gives the unique minimizer $B^* = -1$ with cost $\mathcal{J}(-1) = 1$, whereas the formula without the minus sign evaluates to $+1$ with strictly larger cost $\mathcal{J}(+1) = 5 > 1$.
- **Amended statements**:
  `Papers.arxiv_2511_10214.strategyOne_isMinOn`, `strategyOne_unique_minimizer`, `strategyOne_tendsto_continuous` (`StrategyOne.lean`) and `strategyTwo_isMinOn`, `strategyTwo_unique_minimizer`, `strategyTwo_tendsto_continuous` (`StrategyTwo.lean`) formalize the signed feedback laws with $-\mathcal{R}/\mathcal{D}$.

### 2. Proposition 1 (`prop:istctrl_1`, `eq:terms_in_B`): Cell-Mean vs. Particle-Averaged Coefficients

- **Source location (`arXiv:2511.10214v2`)**:
  - Section 3.1, Proposition 1, equation `eq:terms_in_B` (`book_chapter_plasmi.tex`, lines 321–330).
- **Statement in source**:
  In the cell-level coefficients $\mathcal{R}_{v,k}^{N,n}, \mathcal{R}_{r,k}^{N,n}, \mathcal{S}_{v,k}^{N,n}, \mathcal{S}_{r,k}^{N,n}$ of `eq:terms_in_B`, the mean centrifugal drift is written $(\bar{v}_{\theta,k}^n)^2 / \bar{r}_k^n$ and the denominator curvature terms are written $\mathcal{S}_{v,k}^{N,n} = h(\alpha_v + \beta_v)(\bar{v}_{\theta,k}^n)^2$ and $\mathcal{S}_{r,k}^{N,n} = h^2(\alpha_r + \beta_r)(\bar{v}_{\theta,k}^n)^2$.
- **Explanation of discrepancy**:
  Expanding the cell-mean and cell-variance terms of $\mathcal{J}_k^{N,h}(u)$ (`eq:discr_J_strategy1`) with $v_{r_i}^{n+1} = a_i + h v_{\theta_i}^n u$ and $a_i = v_{r_i}^n + h (v_{\theta_i}^n)^2 / r_i^n + h E_{r_i}^n$ yields:
  - the cell mean of the drifts $\bar{a}_k = \frac{1}{N_k}\sum_{i \in C_k} a_i$, which uses $\frac{1}{N_k}\sum_{i \in C_k} (v_{\theta_i}^n)^2 / r_i^n$ rather than $(\bar{v}_{\theta,k}^n)^2 / \bar{r}_k^n$; and
  - in the Hessian coefficients $\mathcal{S}_{v,k}$ and $\mathcal{S}_{r,k}$, the $\alpha_v, \alpha_r$ terms multiply $(\bar{v}_{\theta,k}^n)^2$ while the $\beta_v, \beta_r$ variance terms multiply the second moment $\frac{1}{N_k}\sum_{i \in C_k} (v_{\theta_i}^n)^2$.
  When all particles in $C_k$ share the same radius $r_0$ and angular velocity $v_{\theta,0}$ (in particular for single-particle cells), both expressions coincide (`strategyOne_uniform_cell_eq`), whereas for multi-particle cells with varying $v_{\theta_i}^n$ the cell-mean approximation omits the angular-velocity variance $\frac{1}{N_k}\sum (v_{\theta_i}^n - \bar{v}_{\theta,k}^n)^2$.
- **Lean counterexample**:
  In `Papers/arxiv_2511_10214/Errata.lean` (`Papers.arxiv_2511_10214.erratum_prop1_cell_variance_counterexample`), taking two particles in $C_k$ with $r_0 = r_1 = 1 > 0$, $v_{r,0} = 1, v_{r,1} = -1$, $v_{\theta,0} = 1, v_{\theta,1} = -1$, $E_r = 0$, $h = 1$, $\beta_v = 2$, $\alpha_v = \alpha_r = \beta_r = 0$, $\gamma = 1$, and $M = 10$ gives $\bar{v}_{\theta,k}^n = 0$, so `strategyOneDenVPaper` vanishes and yields $B = -2$ with cost $4$, whereas the exact minimizer $B^* = -2/3$ achieves the strict global minimum cost $4/3$.
- **Amended statements**:
  `strategyOneControlExact`, `strategyOne_isMinOn`, and `strategyOne_unique_minimizer` (`StrategyOne.lean`) use the exact particle-averaged coefficients (`strategyOneNumVExact`, `strategyOneNumRExact`, `strategyOneDenVExact`, `strategyOneDenRExact`), and `strategyOne_uniform_cell_eq` establishes exact equality with `eq:terms_in_B` whenever $(r_i^n, v_{\theta_i}^n)$ is uniform across $C_k$.

### 3. One-Step Predictive Dynamics (`eq:explicit_dinamics`): Time-Step Factor on Magnetic Force Terms

- **Source location (`arXiv:2511.10214v2`)**:
  - Section 3.1, equation `eq:explicit_dinamics` (`book_chapter_plasmi.tex`, lines 286–287), compared with `eq:char_curves_polar` (`book_chapter_plasmi.tex`, lines 228–229) and `eq:scaling`, `eq:terms_in_B`, `eq:scaling_new`, `eq:terms_in_B_strategy2` (`book_chapter_plasmi.tex`, lines 314, 327–328, 377, 389–390).
- **Statement in source**:
  In `eq:explicit_dinamics`, the velocity updates are written
  $$v_{r_m}^{n+1} = v_{r_m}^n + h \frac{(v_{\theta_m}^n)^2}{r_m^n} + v_{\theta_m}^n B_k + h E_{r_m}^n, \qquad v_{\theta_m}^{n+1} = v_{\theta_m}^n + h \frac{v_{\theta_m}^n v_r^n}{r_m^n} - v_{r_m}^n B_k + h E_{\theta_m}^n,$$
  omitting the time-step factor $h$ in front of $v_{\theta_m}^n B_k$ and $-v_{r_m}^n B_k$ (and using a positive Coriolis sign; see Note 4).
- **Explanation of discrepancy**:
  In the characteristic ODE system `eq:char_curves_polar`, $\dot{v}_r = E_r + v_\theta(B + v_\theta/r)$ and $\dot{v}_\theta = E_\theta - v_r(B + v_\theta/r)$, so a forward Euler step of size $h$ multiplies the magnetic Lorentz force by $h$ ($h v_{\theta_m}^n B_k$ and $-h v_{r_m}^n B_k$). With this factor of $h$ included, applying the parameter scaling $\alpha_r \to \alpha_r/h$, $\beta_r \to \beta_r/h$, $\gamma \to \gamma h$ (`eq:scaling` / `eq:scaling_new`) gives every quadratic and linear term in $\mathcal{J}_k^{N,h}$ and $\mathcal{J}^{h,N}$ a common factor of $h^2$, yielding $\gamma + \mathcal{S}_v + \mathcal{S}_r$ with $\mathcal{S}_v = h(\alpha_v + \beta_v)v_\theta^2$ and $\mathcal{S}_r = h^2(\alpha_r + \beta_r)v_\theta^2$ and recovering the $h \to 0^+$ limits `eq:Bk_strategy1` and `eq:Bk_strategy2`. By contrast, minimizing the `eq:scaling_new`-rescaled cost along the literal unscaled-step dynamics `explicitPredictiveStepPaper` yields the altered denominator $h\gamma + (\alpha_v+\beta_v)v_\theta^2 + h(\alpha_r+\beta_r)v_\theta^2$ (`strategyTwoControlPaperDyn`).
- **Lean counterexample**:
  `Papers.arxiv_2511_10214.erratum_explicit_dynamics_step_factor` (`Errata.lean`) verifies at $h = 1/2$, $r = 1$, $v_r = 0$, $v_\theta = 1$, $\alpha_v = 1$, $\gamma = 2$, $\hat{v}_r = 1$, $M = 10$ that the consistent Euler minimizer `strategyTwoControl = 1/5` strictly beats the unscaled-step minimizer `strategyTwoControlPaperDyn = 1/4` on `strategyTwoParticleCostScaled` ($1/20 < 13/256$), while `1/4` uniquely minimizes the unscaled-step objective `strategyTwoParticleCostScaledPaperDyn` ($1/32 < 13/400$).

### 4. Polar Vlasov Equation (`eq:vlasov_poisson`) and Predictive Step (`eq:explicit_dinamics`): Sign of the Angular Coriolis Term

- **Source location (`arXiv:2511.10214v2`)**:
  - Section 2, equation `eq:vlasov_poisson` (`book_chapter_plasmi.tex`, lines 172–176), and Section 3.1, equation `eq:explicit_dinamics` (`book_chapter_plasmi.tex`, line 287), compared with Section 2.1, equations `eq:char_curves_polar` (`book_chapter_plasmi.tex`, lines 228–229) and `eq:PIC_scheme` (`book_chapter_plasmi.tex`, line 241).
- **Statement in source**:
  In `eq:vlasov_poisson`, the inertial velocity-drift vector is written $+\frac{v_\theta}{r}\begin{bmatrix} v_\theta \\ v_r \end{bmatrix}$, and `eq:explicit_dinamics` writes $+h\frac{v_{\theta_m}^n v_r^n}{r_m^n}$ in $v_{\theta_m}^{n+1}$, whereas the characteristic equations `eq:char_curves_polar` write $\dot{v}_r = E_r + v_\theta(B + v_\theta/r)$ and $\dot{v}_\theta = E_\theta - v_r(B + v_\theta/r)$ (and `eq:PIC_scheme` writes $-h v_{r_m}^{n+1} \frac{v_{\theta_m}^n}{r_m^n}$).
- **Explanation of discrepancy**:
  Differentiating $v_x = v_r \cos\theta - v_\theta \sin\theta$ and $v_y = v_r \sin\theta + v_\theta \cos\theta$ (`eq:polar_coords_velocity`) with $\dot{\theta} = v_\theta / r$ produces the centrifugal acceleration $+v_\theta^2 / r$ in the radial equation and the Coriolis acceleration $-v_r v_\theta / r$ in the angular equation, matching `eq:char_curves_polar` rather than $+v_\theta v_r / r$. Accordingly, `explicitPredictiveStep` (`PolarDynamics.lean`) uses `- h * (p.vθ * p.vr / p.r)` in `vθ1`, matching the forward Euler discretization of `polarCharacteristicRHS` (`explicitPredictiveStep_vel_eq_euler`).
- **Lean counterexample**:
  In `Papers/arxiv_2511_10214/Errata.lean` (`Papers.arxiv_2511_10214.erratum_vlasov_coriolis_sign_counterexample`), at $r = 1 > 0$, $\theta = 0$, $v_r = 1 \neq 0$, $v_\theta = 1 \neq 0$, and $E_r = E_\theta = B = 0$, the characteristic acceleration `polarCharacteristicRHS 0 0 0 ⟨1, 0, 1, 1⟩` equals $(1, -1)$ (matching zero Cartesian acceleration via `polarVel_lorentz_eq`), whereas $(v_\theta^2/r, v_\theta v_r/r) = (1, 1) \neq (1, -1)$.

### 5. Minor Typographical Symbol Slips

- In `eq:explicit_dinamics` (`book_chapter_plasmi.tex`, line 287), $v_r^n$ omits the particle subscript $m$ of $v_{r_m}^n$.
- In `eq:discr_J_strategy1` (`book_chapter_plasmi.tex`, line 299), the target radial coordinate is written $\hat{y}_k$ in place of $\hat{r}_k$ (defined in line 295 as $\hat{\psi}_{\mathrm{r},k} = \hat{r}_k$ and used in Proposition 1, line 325).
- In `eq:Bk_strategy1` (`book_chapter_plasmi.tex`, line 340), $\bar{r}_{r,k}(t)$ has a duplicated subscript $r$ for $\bar{r}_k(t)$.
- In `eq:terms_in_B_strategy2` (`book_chapter_plasmi.tex`, line 387), $h v_{\_m}^n$ omits the subscript $r$ of $h v_{r_m}^n$.
- In `eq:Bk_strategy2` (`book_chapter_plasmi.tex`, line 396), the continuous-time particle control is denoted $B_k(t)$ on the left-hand side while the right-hand side is indexed by particle $m$.

## Source & Attribution

- **Title**: *Control strategies for magnetized plasma: a polar coordinates framework*
- **Author(s)**: Federica Ferrarese
- **Copyright**: Copyright © 2025 Federica Ferrarese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10214 (`arXiv:2511.10214v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, coordinate transformations, Particle-In-Cell (PIC) discretizations, instantaneous optimal control derivations (Propositions 1 and 2), continuous-time limits ($h \to 0^+$), interpolation operators, and diagnostic energy functionals of `arXiv:2511.10214v2` (`book_chapter_plasmi.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`PolarDynamics.lean`, `BoxQuadraticOpt.lean`)**:
  - Polar-to-Cartesian position and velocity frame transformations (`eq:polar_coords`, `eq:polar_coords_velocity`), orthogonality/isometry of the polar velocity basis, inverse radial/angular velocity recovery, and the kinematic time-derivative chain rule.
  - Polar Vlasov characteristic ODE system (`eq:char_curves_polar`) and exact algebraic equivalence with the planar Cartesian Lorentz force $\mathbf{E} + \mathbf{v} \times \mathbf{B}$ for $\mathbf{B} = (0, 0, B)$.
  - First-order semi-implicit PIC time-stepping scheme (`eq:PIC_scheme`), existence and uniqueness of the coupled implicit velocity update, and empirical particle moments (`eq:mean_quantities`, `eq:m_sigma`).
- **Section 3.1 (`StrategyOne.lean`, `BoxQuadraticOpt.lean`, `PolarDynamics.lean`)**:
  - One-step explicit predictive velocity and radial drift (`eq:explicit_dinamics`) with exact affine dependence on the cell-constant control $B_k \in [-M, M]$.
  - Box projection $\mathbb{P}_{[-M, M]}$ and global optimality/uniqueness for strictly convex 1D quadratics on $[-M, M]$.
  - Proposition 1 (`prop:istctrl_1`): exact quadratic expansion of the rescaled one-step cell cost $\mathcal{J}_k^{N,h}(B_k)$ (`eq:discr_J_strategy1`, `eq:scaling`), global minimality and uniqueness of the box-projected feedback law (`eq:Bk_strategy1_h`), equivalence with the paper's cell-mean coefficients (`eq:terms_in_B`) on cells with uniform radius and angular velocity, and convergence as $h \to 0^+$ to the continuous-time feedback law (`eq:Bk_strategy1`).
- **Section 3.2 (`StrategyTwo.lean`)**:
  - Proposition 2 (`prop:istctrl_2`): exact quadratic decomposition of the rescaled particle-level one-step objective $\mathcal{J}^{h,N}(B_1, \dots, B_N)$ (`eq:J_discr_strategy2`, `eq:scaling_new`), single-particle and ensemble global minimality and uniqueness of the feedback control (`eq:Bk_strategy2_h`, `eq:terms_in_B_strategy2`), and convergence as $h \to 0^+$ (`eq:Bk_strategy2`).
  - Piecewise-constant spatial cell interpolation $\mathbf{B} = \mathcal{I}(\mathbf{B}_N, \mathbf{r}_c)$ (`eq:Bk_strategy2_interp`) and preservation of the admissible box constraint $[-M, M]$ under normalized nonnegative weights and cell averaging.
- **Section 4 (`PolarDynamics.lean`, `BoxQuadraticOpt.lean`, `StrategyTwo.lean`)**:
  - Diocotron instability initial spatial and phase-space densities (`eq:rho0`, `eq:diocotron`), nonnegativity, $2\pi$-periodicity in $\theta$, macroscopic boundary thermal energy (`eq:energy`, `eq:mass_boundary`), central electric energy (`eq:electric_energy`), and a joint non-vacuity check on the Section 4 benchmark parameters. (Figures 1–8 and Table 1 report empirical particle simulation runs and CPU timings.)

## Section-to-Module Mapping

| Paper Section | File | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`eq:polar_coords`, `eq:polar_coords_velocity`) | `Papers/arxiv_2511_10214/PolarDynamics.lean` | `polarPos`, `polarPos_eq_polarCoord_symm`, `polarPos_sq_norm`, `polarVel`, `polarVel_sq_norm`, `polarVel_inv_radial`, `polarVel_inv_angular`, `hasDerivAt_polarPos` |
| Section 2.1 (`eq:char_curves_polar`, `eq:PIC_scheme`) | `Papers/arxiv_2511_10214/PolarDynamics.lean` | `PolarParticle`, `polarCharacteristicRHS`, `polarVel_lorentz_eq`, `semiImplicitPICStep`, `semiImplicitPICStep_satisfies_scheme`, `semiImplicitPICStep_unique` |
| Section 2 & 3 (`ℙ_{[-M,M]}`, `eq:mean_quantities`, `eq:m_sigma`) | `Papers/arxiv_2511_10214/BoxQuadraticOpt.lean` | `boxProj`, `boxProj_eq_max_min`, `boxProj_tendsto`, `isMinOn_quadratic_boxProj`, `unique_minimizer_quadratic_boxProj`, `cellMean`, `cellVariance` |
| Section 3.1 (`eq:explicit_dinamics`) | `Papers/arxiv_2511_10214/PolarDynamics.lean` | `explicitPredictiveStep`, `explicitPredictiveStep_vel_eq_euler`, `explicitVrDrift`, `explicitVrStep_affine`, `explicitRStep_affine` |
| Section 3.1 (`prop:istctrl_1`, `eq:Bk_strategy1_h`, `eq:terms_in_B`, `eq:Bk_strategy1`) | `Papers/arxiv_2511_10214/StrategyOne.lean` | `strategyOneCostScaled`, `strategyOneControlExact`, `strategyOneCostScaled_eq_quadratic`, `strategyOne_isMinOn`, `strategyOne_unique_minimizer`, `strategyOne_uniform_cell_eq`, `strategyOneControlCont`, `strategyOne_tendsto_continuous` |
| Section 3.2 (`prop:istctrl_2`, `eq:Bk_strategy2_h`, `eq:terms_in_B_strategy2`, `eq:Bk_strategy2`, `eq:Bk_strategy2_interp`) | `Papers/arxiv_2511_10214/StrategyTwo.lean` | `strategyTwoParticleCostScaled`, `strategyTwoTotalCostScaled`, `strategyTwoControl`, `strategyTwo_isMinOn`, `strategyTwo_unique_minimizer`, `strategyTwoControlCont`, `strategyTwo_tendsto_continuous`, `piecewiseCellInterp`, `piecewiseCellInterp_mem_Icc`, `cellMeanInterp`, `cellMeanInterp_mem_Icc` |
| Section 4 (`eq:diocotron`, `eq:rho0`, `eq:energy`, `eq:mass_boundary`, `eq:electric_energy`) | `Papers/arxiv_2511_10214/PolarDynamics.lean`, `BoxQuadraticOpt.lean`, `StrategyTwo.lean` | `diocotronInitialSpatialDensity`, `diocotronInitialDensity`, `boundaryDensity`, `boundaryMeanVel`, `boundaryThermalEnergy`, `centralElectricEnergy`, `benchmark_diocotron_joint_nonvacuity` |
| Source discrepancies (Propositions 1–2, `eq:explicit_dinamics` & `eq:vlasov_poisson`) | `Papers/arxiv_2511_10214/Errata.lean` | `erratum_prop1_sign_counterexample`, `erratum_prop1_cell_variance_counterexample`, `erratum_prop2_sign_counterexample`, `erratum_vlasov_coriolis_sign_counterexample`, `explicitPredictiveStepPaper`, `strategyTwoParticleCostScaledPaperDyn`, `strategyTwoControlPaperDyn`, `erratum_explicit_dynamics_step_factor` |
