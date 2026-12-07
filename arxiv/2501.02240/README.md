# Crossover from Ballistic Transport to Normal Diffusion: A Kinetic View

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhe Xue, Weiran Sun, Zhennan Zhou, and Min Tang, *Crossover from ballistic
transport to normal diffusion: a kinetic view* (`arXiv:2501.02240v1`,
`main.tex`).

## Source & Attribution

- **Title**: *Crossover from ballistic transport to normal diffusion: a kinetic view*
- **Author(s)**: Zhe Xue, Weiran Sun, Zhennan Zhou, Min Tang
- **Copyright**: Copyright © 2025 Zhe Xue, Weiran Sun, Zhennan Zhou, Min Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02240 (`arXiv:2501.02240v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s, no extra axioms, and no megatheorems.
- **Scope**: Formalizes all compiled mathematical models, identities, asymptotic derivations,
  weak space-time physical convergence of nonnegative macroscopic densities, explicit limiting
  propagators, and Theorems 3.1(a)–(b) and Remark 3.1 in `arXiv:2501.02240v1`.
  As in the paper, Theorem 3.1 establishes the asymptotic passage $\epsilon \to 0^+$ assuming
  a family of kinetic PDE solutions satisfying `KineticSolution` and the analytical regularity,
  domination, and Fubini integrability conditions `KineticTransformRegularity` (shown inhabited at
  $f = 0$, while `diracHeatProfile` in [`NonvacuityWitness.lean`](Papers/arxiv_2501_02240/NonvacuityWitness.lean) proves
  joint satisfiability of `KineticTransformRegularity` and all regularity, differentiability,
  decay, positivity, and Dirac initial-datum conditions of `KineticSolution` at the non-zero
  normalized Gaussian `gaussianDensity d`; global well-posedness of the rescaled kinetic PDE
  (Section 3.3) is not claimed or proved in the source paper). For nonnegative PDF solutions
  ($f_\epsilon \ge 0$), Theorems 3.1(a)–(b) deduce both Laplace–Fourier convergence and weak
  space-time convergence of `macroDensity (f_\epsilon)` against every compactly supported continuous
  test function. All properties of the limiting ballistic measure `ballisticMeasure`, self-similar
  profile `rhoBallistic`, diffusion solution `rhoDiffusion`, and Gaussian witnesses
  (`nonvacuity_gaussian_witness`) are proved unconditionally under standard Lean axioms. Empirical
  stochastic-simulation plots and tables (Figures 1–10 and Tables 1–2) are outside formal scope,
  except for the parameter compatibility relations in Remark 3.1 (`remark_simulation_regimes`)
  and the closed-form 1D ballistic density curve plotted in Figure 10 (`rhoBallistic_one_eq_scaled_intervalIntegral`).
- **Statement repairs**: Three literal statement discrepancies in `arXiv:2501.02240v1` ($C(\gamma, d)$
  for $d \ge 2$ in Sections 4.3.1–4.3.2, the shift $F(x/t - y)$ vs $F((x - y)/t)$ in
  Theorem 3.1(a), and the missing initial second-moment offset $M_2(\rho_{\mathrm{in}})$
  in the Theorem 3.1(a) ballistic MSD identity) are disproved on genuine carriers in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean) and repaired in the formalized
  statements; see [Formalization Notes](#formalization-notes).

## Module Map

Root barrel: [`Papers/arxiv-2501.02240.lean`](Papers/arxiv_2501_02240/).

| Module | Summary |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2501_02240/Defs.lean) | Two-state switching rates, drift `driftFn`, tumbling rate `tumblingRate`, exponential-clock stopping time and hazard rate, unit sphere velocity measure `velocityMeasure` and moments, nondimensional PDE chain rule `nondim_pde_scaling_eq`, scaling relations, and `KineticSolution`. |
| [`SpectralRoots.lean`](Papers/arxiv_2501_02240/SpectralRoots.lean) | Laplace–Fourier frequency `freqParam`, characteristic roots `lambdaRoot`/`nuRoot`, conjugate symmetries, half-plane bounds, and renewal contraction bound. |
| [`LaplaceFourierODE.lean`](Papers/arxiv_2501_02240/LaplaceFourierODE.lean) | Renewal denominator `renewalDenom`, transfer kernel `tildeHatKernel`, explicit split-ODE profiles `tildeHatFPlus`/`tildeHatFMinus`, `tildeHatRhoEps`, interface flux jump, decay, and uniqueness `split_ode_solution_unique`. |
| [`FourierLaplace.lean`](Papers/arxiv_2501_02240/FourierLaplace.lean) | Macroscopic density `macroDensity`, `physFourier`, `timeLaplace`, joint transforms `dualTransformF`/`dualTransformRho`, parametric differentiation, integration by parts, and `KineticTransformRegularity`. |
| [`KineticFluxJump.lean`](Papers/arxiv_2501_02240/KineticFluxJump.lean) | Small-interval initial-data extraction via `tentCutoff`, tumbling-source Fubini swap, spatial-Fourier kinetic PDE identity, and interface flux-jump limit for `dualTransformF`. |
| [`KineticBridge.lean`](Papers/arxiv_2501_02240/KineticBridge.lean) | Rigorous identification `dualTransformF_eq_tildeHatF` and `dualTransformRho_eq_tildeHatRhoEps`, weighted `L^1` conservation `macroDensity_laplace_l1_eq`, weak space-time convergence `tendsto_spaceTime_integral_of_dualTransformRho_tendsto`, and `f = 0` sanity checks. |
| [`DiffusionKernel.lean`](Papers/arxiv_2501_02240/DiffusionKernel.lean) | Dimension-exact diffusion constant `diffusionCoeff`, Cauchy heat potential solution `rhoDiffusion`, scaled square-root expansions, and renewal numerator asymptotics for `\gamma \le 0`, `\mu = 1`. |
| [`DiffusionAsymptotics.lean`](Papers/arxiv_2501_02240/DiffusionAsymptotics.lean) | Convergence `tildeHatRhoEps` as `\epsilon \to 0^+` (`\gamma = 0` and `\gamma < 0`, `\mu = 1`), heat PDE `rhoDiffusion_hasDerivAt_heat`, uniform `L^1` contraction, Fourier continuity, and Lerch–Fourier uniqueness `eq_rhoDiffusion_of_laplace_fourier_eq`. |
| [`BallisticKernel.lean`](Papers/arxiv_2501_02240/BallisticKernel.lean) | Self-similar ballistic kernel `ballisticH`, origin/reality/positivity properties, real-radical formula (Section 4.2.1), and complex Laplace transform and moment of `TauCeti.Probability.levyMeasure 0 (1 / 2)`. |
| [`BallisticApprox.lean`](Papers/arxiv_2501_02240/BallisticApprox.lean) | Finite Lévy-weighted spherical barycenter probability measures `ballisticApproxMeasure d n` on `Metric.closedBall 0 1` and resolvent convergence. |
| [`BallisticMeasure.lean`](Papers/arxiv_2501_02240/BallisticMeasure.lean) | Existence and uniqueness of `ballisticMeasure d` (`\mu_F`) via Prokhorov compactness, resolvent identity (Section 4.2), antipodal symmetry, zero mean, second moment `1 / 2`, and 1D identification with `ProbabilityTheory.equilibriumArcsineMeasure`. |
| [`BallisticProfile.lean`](Papers/arxiv_2501_02240/BallisticProfile.lean) | Macroscopic ballistic profile `rhoBallistic`, continuity, initial convergence, `L^1` contraction and integrability, Fourier continuity, Laplace–Fourier transforms, Lerch–Fourier uniqueness, and universal MSD formula `M_2(\rho_{\mathrm{in}}) + \frac{1}{2} t^2 \int \rho_{\mathrm{in}}`. |
| [`BallisticAsymptotics.lean`](Papers/arxiv_2501_02240/BallisticAsymptotics.lean) | Convergence of `tildeHatKernel` and `tildeHatRhoEps` as `\epsilon \to 0^+` in the ballistic regime `\gamma > 1/2`, `\mu = 0`. |
| [`BallisticOneDim.lean`](Papers/arxiv_2501_02240/BallisticOneDim.lean) | Explicit 1D arcsine propagator (Theorem 3.1(a) / Section 4.2.2), 1D kernel `ballisticH1D`, and Sokhotski–Weierstrass boundary limits (Section 4.2.2) inside and outside the light cone. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean) | Normalized Gaussian density `gaussianDensity` and compiling counterexamples to all three literal discrepancies in `arXiv:2501.02240v1`. |
| [`NonvacuityWitness.lean`](Papers/arxiv_2501_02240/NonvacuityWitness.lean) | Non-degenerate positive profile `diracHeatProfile d` verifying all regularity, differentiability, decay, weak Dirac initial-datum, and `KineticTransformRegularity` fields at `gaussianDensity d`. |
| [`MainTheorem.lean`](Papers/arxiv_2501_02240/MainTheorem.lean) | Unified Theorem 3.1(a) (`main_theorem_ballistic`), Theorem 3.1(b) (`main_theorem_diffusion`), Remark 3.1 (`remark_simulation_regimes`), and `nonvacuity_gaussian_witness`. |

## Formalization Notes

Formalization target: Zhe Xue, Weiran Sun, Zhennan Zhou, Min Tang, *Crossover from ballistic
transport to normal diffusion: a kinetic view* (`arXiv:2501.02240v1`,
`main.tex`).

During the formalization of `arXiv:2501.02240v1`, three concrete discrepancies were found between
literal formulas in the compiled preprint and the mathematical identities established from its
standing hypotheses. Each discrepancy is refuted by a compiling counterexample on genuine
`EuclideanSpace` / Lebesgue / `ballisticMeasure` carriers satisfying every standing assumption in
[`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean) and resolved sharply in the
formalized theorems.

### 1. Dimension dependence of the diffusion coefficient (Section 4.3.1 and Section 4.3.2, lines 1370 and 1594)

- **Compiled claim**: In Section 4.3.1 ($\gamma = 0$, line 1370) and Section 4.3.2 ($\gamma < 0$, line 1594),
  the preprint states for every dimension $d \ge 2$:
  - $\gamma = 0$: $C = \frac{15 + 7\sqrt{5}}{10} \int_{\mathbb{V}} (e_\xi \cdot v)^2 \, dv = \frac{15 + 7\sqrt{5}}{30}$,
  - $\gamma < 0$: $C = 2 \int_{\mathbb{V}} (e_\xi \cdot v)^2 \, dv = \frac{2}{3}$.
- **Discrepancy**: Because $\mathbb{V} = S^{d-1}$ carries normalized uniform probability measure
  $\int_{\mathbb{V}} dv = 1$, isotropy gives $\int_{\mathbb{V}} (e_\xi \cdot v)^2 \, dv = 1/d$
  (`integral_inner_sq_velocityMeasure` in [`Defs.lean`](Papers/arxiv_2501_02240/Defs.lean)), which equals $1/3$ only at
  $d = 3$ (and $1$ at $d = 1$). For general $d \ge 1$, the exact diffusion coefficient is
  $$C(\gamma, d) = \begin{cases} \dfrac{15 + 7\sqrt{5}}{10\,d}, & \gamma = 0, \\ \dfrac{2}{d}, & \gamma < 0. \end{cases}$$
- **Formal refutation and repair**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean),
  `erratum_diffusionCoeff_gamma_zero_dim_two` proves
  `diffusionCoeff 0 2 = (15 + 7 * Real.sqrt 5) / 20 ≠ (15 + 7 * Real.sqrt 5) / 30`,
  `erratum_diffusionCoeff_gamma_neg_dim_two` proves `diffusionCoeff (-1) 2 = 1 ≠ 2 / 3`, and
  `erratum_tildeHatRhoEps_limit_dim_two` exhibits the corresponding discrepancy in the
  $\epsilon \to 0^+$ limit of `tildeHatRhoEps` on `gaussianDensity 2` at $s = 1$, $\xi = e_0$.
  Theorem 3.1(b) (`main_theorem_diffusion` in [`MainTheorem.lean`](Papers/arxiv_2501_02240/MainTheorem.lean)) uses the
  dimension-exact `diffusionCoeff gamma d`.

### 2. Argument shift in the ballistic self-similar convolution (Theorem 3.1(a), self-similar ballistic equation, lines 691 and 1114–1115)

- **Compiled claim**: In Theorem 3.1(a) (line 691) and in Section 4.2.1
  (lines 1114–1115), the preprint writes the convolution
  $$\rho(x, t) = 2 \rho_{\mathrm{in}} * \frac{1}{t^d} F\!\left(\frac{x}{t}\right) = \frac{2}{t^d} \int_{\mathbb{R}^d} \rho_{\mathrm{in}}(y)\, F\!\left(\frac{x}{t} - y\right) dy.$$
- **Discrepancy**: Standard spatial convolution $(\rho_{\mathrm{in}} * K_t)(x)$ with the
  rescaled kernel $K_t(z) = 2 t^{-d} F(z/t)$ is
  $$\rho(t, x) = \frac{2}{t^d} \int_{\mathbb{R}^d} \rho_{\mathrm{in}}(y)\, F\!\left(\frac{x - y}{t}\right) dy = \int_{\mathbb{R}^d} \rho_{\mathrm{in}}(x - t z)\, d\mu_F(z),$$
  matching the Laplace–Fourier product in Section 4.2.1 (`laplace_fourier_rhoBallistic` in
  [`BallisticProfile.lean`](Papers/arxiv_2501_02240/BallisticProfile.lean)) and the explicit $d = 1$ arcsine formula
  in Theorem 3.1(a) / Section 4.2.2 immediately afterwards. Writing $F(x/t - y)$ instead of $F((x - y)/t)$
  places the ballistic support around $y \approx x/t$ rather than $x - t z$; in particular it fails
  to converge to $\rho_{\mathrm{in}}(x)$ as $t \to 0^+$ whenever $x$ is outside the support of
  $y \mapsto \rho_{\mathrm{in}}(t^{-1} x - y)$.
- **Formal refutation and repair**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean),
  `erratum_thmselfsimilar_shift_dim_one` uses the continuous compactly supported tent density
  $\rho_{\mathrm{in}}(y) = \max(0, 1 - |y_0 - 5|)$ at $x_0 = 5 e_0$ (where
  $\rho_{\mathrm{in}}(x_0) = 1$) to prove `0 < rhoBallistic rhoIn 2 x₀`, whereas
  $t^{-1} \int \rho_{\mathrm{in}}(t^{-1} x_0 - z)\, d\mu_F(z) = 0$ both at $t = 2$ and for every
  $t \in (0, 5/7)$. Theorem 3.1(a) (`main_theorem_ballistic` and `rhoBallistic`) uses the
  physically and analytically consistent kernel `rhoIn (x - t • y)`.

### 3. Initial second-moment offset in the ballistic MSD identity (Theorem 3.1(a) and Section 4.2.1, lines 695 and 1118–1125)

- **Compiled claim**: In Theorem 3.1(a) (line 695) and Section 4.2.1 (lines
  1118–1125), the preprint states that $\mathrm{MSD}(t) = \int_{\mathbb{R}^d} |x|^2 \rho(t, x)\,dx$
  satisfies $\mathrm{MSD}(t) = C_0 t^2$, deriving this by substituting $F(x/t - y)$ and setting
  $z = x/t$ without shifting $y$.
- **Discrepancy**: For the true solution $\rho(t, x) = \int \rho_{\mathrm{in}}(x - t y)\, d\mu_F(y)$,
  expanding $|x|^2 = |(x - t y) + t y|^2$ and using zero mean
  ($\int y \, d\mu_F(y) = 0$, `integral_id_ballisticMeasure`) and second moment
  $\int \|y\|^2 \, d\mu_F(y) = \frac{1}{2}$ (`integral_norm_sq_ballisticMeasure`) yields for all
  $t \in \mathbb{R}$:
  $$\int_{\mathbb{R}^d} \|x\|^2 \rho(t, x)\, dx = \int_{\mathbb{R}^d} \|z\|^2 \rho_{\mathrm{in}}(z)\, dz + \frac{1}{2} t^2 \int_{\mathbb{R}^d} \rho_{\mathrm{in}}(z)\, dz.$$
  Pure $C_0 t^2$ proportionality holds only when $M_2(\rho_{\mathrm{in}}) = 0$ (e.g., $\rho_{\mathrm{in}} = \delta_0$).
- **Formal refutation and repair**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2501_02240/ErrataCounterexamples.lean),
  `erratum_msd_pure_t_sq_gaussian` proves on the normalized $d = 1$ Gaussian
  `gaussianDensity 1` ($\int \rho_{\mathrm{in}} = 1$, $M_2(\rho_{\mathrm{in}}) = 1/2$) that
  $\mathrm{MSD}(t) = \frac{1}{2} + \frac{1}{2} t^2$ for all $t \in \mathbb{R}$ and proves
  `¬ ∃ C₀ : ℝ, ∀ t > 0, ∫ x, ‖x‖ ^ 2 * rhoBallistic (gaussianDensity 1) t x = C₀ * t ^ 2`.
  The corrected universal formula is proved in `integral_norm_sq_mul_rhoBallistic`
  ([`BallisticProfile.lean`](Papers/arxiv_2501_02240/BallisticProfile.lean)) and exported in `main_theorem_ballistic`
  ([`MainTheorem.lean`](Papers/arxiv_2501_02240/MainTheorem.lean)).
