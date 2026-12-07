# Spherically Symmetric Collapsing Solution in the Form of Shadow Wave (`arXiv:2508.12492v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marko Nedeljkov and Sanja Ružičić, *"Spherically symmetric collapsing solution in the form of shadow wave"* (`arXiv:2508.12492v1`, compiled source `Gravitational_collapse_HE_v2.tex`).

## Formalization Notes

The notes below record verified formalization notes found while formalizing Marko Nedeljkov and Sanja Ružičić, *"Spherically symmetric collapsing solution in the form of shadow wave"* (`arXiv:2508.12492v1`, compiled source `Gravitational_collapse_HE_v2.tex`). Each entry cites the exact compiled location, supplies a machine-checked counterexample on the paper's genuine PDE/ODE carriers, and points to the sharp amended Lean theorem.

---

### 1. Stress Tensor Coefficient Mismatch between the 3D and Radial Systems (Section 1, lines 179 vs. 196)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 1, lines 172–198)**:
  After Eq. (1.3) (line 179), the 3D stress tensor is written as
  $$\tilde{T} = \frac{1}{2} \rho t (\nabla \mathbf{u} + \nabla \mathbf{u}^t) - p(\rho) I,$$
  whereas the spherically symmetric radial system Eq. (1.4) (line 196) uses the viscous right-hand side
  $$2t \Big(\partial_r \rho \, \partial_r u + \rho \, \partial_r \big(\partial_r u + \tfrac{2}{r} u\big)\Big).$$
- **Issue**:
  A direct spherical divergence calculation (`RadialNavierStokes.radialViscousStressDiv`, proved against the exact Fréchet Jacobian of $u(\|x\|)\,\frac{x}{\|x\|}$) shows that $\operatorname{div}\!\big(\frac{1}{2} \rho t (\nabla \mathbf{u} + \nabla \mathbf{u}^t)\big)$ produces a radial coefficient of $1 \cdot t$ (not $2t$), whereas the $2t$ radial coefficient in Eq. (1.4) corresponds to $S = \rho t (\nabla \mathbf{u} + \nabla \mathbf{u}^t)$ (without the $\frac{1}{2}$ factor).
- **Lean counterexample**:
  `Papers.arxiv_2508_12492.threeDNSP_half_factor_mismatch` (`ShadowWaveBenchmarks.lean`) evaluates the 3D momentum residual on the smooth radial fields $\rho(r,t) = 1$, $u(r,t) = r^2$ at $x = (1,0,0), t = 1, A = 0$, proving residual $7/3$ under `cVisc = 1` versus $-5/3$ under `cVisc = 2` (difference $4 \neq 0$).
- **Formalization**:
  `RadialNavierStokes.viscousStressEntry`, `IsRadialNSPSolOn`, and the shadow wave theorems are parameterized cleanly by `cVisc : ℝ` (`cVisc = 2` for `radSys_A`, `cVisc = 1` for Eq. (1.3), `cVisc = 0` for `eulerPoisson_A`).

---

### 2. Omitted Core Radial Divergence in the $\nu = 1$ Mass Law (Section 2, lines 330–332, 489–492, and 542–545)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 2, Theorems 2.1 and 2.2, lines 328–332, 489–492, and 542–545)**:
  When $\nu = 1$ in $u_\varepsilon(t) = \beta(t) \varepsilon^\nu$, the paper asserts that the core mass coefficient $\alpha(t)$ must satisfy
  $$\frac{t}{3}\alpha'(t) + \alpha(t)(1 - \beta(t)) + \lim_{\varepsilon \to 0} \varepsilon^2 \rho_1(\varepsilon t, t) u_1(\varepsilon t, t) = 0,$$
  and in particular $\frac{t}{3}\alpha'(t) + \alpha(t)(1 - \beta(t)) = 0$ under Eqs. (2.13)–(2.14) (Theorem 2.1) or under vanishing outer limit in Theorem 2.2.
- **Issue**:
  Integrating the core convective term $\rho_\varepsilon \mathbf{u}_\varepsilon \cdot \nabla \varphi$ inside $I$ uses the 3D vector field $\mathbf{u}_\varepsilon(x, t) = u_\varepsilon(t)\frac{x}{\|x\|}$. Because $\operatorname{div}\!\big(\frac{x}{\|x\|}\big) = \frac{2}{\|x\|}$ inside the ball $\|x\| < \varepsilon t$, the interior divergence integral equals $+4\pi t^2 \varepsilon^{\nu-1}\alpha(t)\beta(t)\varphi(0, t) + O(\varepsilon)$, which exactly cancels the spherical boundary flux $-4\pi t^2 \varepsilon^{\nu-1}\alpha(t)\beta(t)\varphi(0, t)$ in $I_3$. Consequently, $\beta(t)$ drops out of the leading mass balance for every $\nu \ge 1$, and the true necessary and sufficient asymptotic mass ODE at $\nu = 1$ (as well as $\nu > 1$) is $\frac{t}{3}\alpha'(t) + \alpha(t) + \lim_{\varepsilon \to 0^+}\varepsilon^2 \rho_1 u_1 = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2508_12492.disproof_thm_sdw_and_sdw0_mass` (`ShadowWaveBenchmarks.lean`) exhibits the exact classical solution $(\rho_1, u_1) = (\text{homologousRho}, \text{homologousU})$ solving both `radSys_A A` (`cVisc = 2`) and `eulerPoisson_A A` (`cVisc = 0`) for $A \in \{0,1\}$ and satisfying Eqs. (2.13), (2.14), and (2.15). Setting $\nu = 1$, $\alpha(t) = t^{-6} > 0$, and $\beta(t) = -1$ solves $\frac{t}{3}\alpha'(t) + \alpha(t)(1 - \beta(t)) = 0$ identically for all $t > 0$, yet against the concrete test function `testFnMass` $\in \mathcal{D}(\mathbb{R}^3 \times (0, \infty))$ the weak mass residual converges to $-4\pi \int_{1/2}^4 t^{-4}\varphi_{\mathrm{mass}}(0,t)\,dt < 0$, giving a counterexample to `IsApproxWeakSol`.
- **Formalization**:
  `ShadowWaveAsymptotics.weakMassResidual_asymptotic` and `ShadowWaveTheorems.{thm_sdw_repaired_weak_bounds, thm_sdw_repaired, thm_sdw_radSys, thm_sdw0_general, thm_sdw0_repaired}` use the exact core mass ODE $\frac{t}{3}\alpha'(t) + \alpha(t) + L(t) = 0$ (or $\frac{t}{3}\alpha'(t) + \alpha(t) = 0$) uniformly for all $\nu \ge 1$.

---

### 3. Non-Vanishing $\nu = 1$ Core Viscous Stress, Omitted Isothermal Boundary Pressure, and Unneeded Condition (2.10) (Section 2, lines 375, 381, 423–424, 441, and 486–500)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 2, Eq. (2.7) and Theorem 2.1)**:
  1. At lines 381 and 423–424, the paper states that the core viscous stress tensor $S_\varepsilon(t)$ and its interior divergence vanish identically because $\rho_\varepsilon(t)$ and $u_\varepsilon(t)$ are independent of $x$, so Theorem 2.1 claims $J_i = O(\varepsilon)$ for all $\nu \ge 1$.
  2. In Eq. (2.7) (lines 375 and 441), the isothermal pressure boundary flux $+A\rho_1$ on $\|x\| = \varepsilon t$ is dropped from the momentum residual expansion.
  3. At lines 449–460, the derivation retains an apparent $O(1)$ exterior momentum term unless $u_1^2(\varepsilon t,t) - t\,\partial_r u_1(\varepsilon t,t) \to 0$ (Eq. (2.10)).
- **Issues**:
  1. Although the radial speed $u_\varepsilon(t)$ does not depend on $x$, the 3D velocity vector $\mathbf{u}_\varepsilon(x, t) = u_\varepsilon(t)\frac{x}{\|x\|}$ has non-zero angular gradient on concentric spheres: $\nabla \mathbf{u}_\varepsilon + (\nabla \mathbf{u}_\varepsilon)^t = \frac{2 u_\varepsilon(t)}{\|x\|}(I - \omega \otimes \omega)$. Hence $S_\varepsilon$ is locally integrable of order $O(\|x\|^{-1})$ on $\|x\| < \varepsilon t$ and its distributional pairing against $\nabla \varphi$ produces an exact leading contribution $(4\pi/3)\,\mathrm{cVisc}\,\varepsilon^{\nu-1}\int_a^b t^3 \alpha(t)\beta(t)\,\partial_{x_i}\varphi(0,t)\,dt$. At $\nu = 1$ with $\mathrm{cVisc} \neq 0$ and $\beta \neq 0$, this term is $O(1)$ rather than $O(\varepsilon)$ (in particular, it does not converge to $0$ even distributionally, let alone at rate $O(\varepsilon)$).
  2. Including the exact boundary pressure $A\rho_1$ and expanding $\varphi(\varepsilon t\,\theta, t) = \varphi(0, t) + \varepsilon t\,\theta \cdot \nabla_x\varphi(0,t) + O(\varepsilon^2)$ reveals that $\int_{S^2} \theta_i\,d\sigma = 0$ kills the zeroth-order spherical average of every exterior momentum flux in $J_i$, giving an extra factor of $\varepsilon$. Thus all exterior momentum terms (including $+A\rho_1$) are already $O(\varepsilon)$ under Eq. (2.6) ($\rho_1 = O(\varepsilon^{-2}), u_1 = O(1)$) and Eq. (2.9) ($\rho_1 \partial_r u_1 = O(\varepsilon^{-2})$) without requiring Eq. (2.10) or Eqs. (2.13)–(2.14).
- **Lean counterexample**:
  `Papers.arxiv_2508_12492.disproof_thm_sdw_momentum_nu_one` (`ShadowWaveBenchmarks.lean`) proves that for every $\mathrm{cVisc} \neq 0$ (including both $\mathrm{cVisc} = 2$ and $\mathrm{cVisc} = 1$) and every $A \in \mathbb{R}$, the exact homologous solution with $\alpha(t) = t^{-3}$, $\beta(t) = -1$, and $\nu = 1$ satisfies all PDE, mass, and Eqs. (2.13)–(2.14) hypotheses (with mass residual $O(\varepsilon)$), yet against the smooth odd test function `testFnMom` the momentum residual `sdwCanonicalMomResidual` converges to $-(4\pi/3)\,\mathrm{cVisc}\int_{1/2}^4 \varphi_{\mathrm{mass}}(0,t)\,dt \neq 0$, violating `IsApproxWeakSol`.
- **Repairs**:
  - `ShadowWaveCore.integral_ball_coreViscStress_dot_sdw` and `ShadowWaveMomentum.sdwCanonicalMomResidual_asymptotic_of_radNSP` establish the exact asymptotic expansion including the $(4\pi/3)\,\mathrm{cVisc}\,\varepsilon^{\nu-1}$ core viscous integral and $+A\rho_1$ boundary pressure.
  - `ShadowWaveTheorems.thm_sdw_repaired` and `thm_sdw_radSys` require the core viscous compatibility condition $2 \le \nu \;\lor\; (\forall t > 0,\; \beta(t) = 0) \;\lor\; \mathrm{cVisc} = 0$ for `IsApproxWeakSol` ($O(\varepsilon)$ convergence), while `thm_sdw_distributional_of_assum56` establishes $O(\varepsilon)$ mass and $o(1)$ distributional momentum convergence across the full intermediate range $\nu > 1$ (with Eq. (2.10) completely eliminated in `thm_sdw_momentum_weak_bounds`).

---

### 4. Convergence Rate Gap in Inviscid Condition (2.15) (Section 2, Theorem 2.2, lines 546–550)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 2, Theorem 2.2, lines 518–550)**:
  Under `cVisc = 0` and Eq. (2.15) ($\rho_1(\varepsilon t,t) u_1(\varepsilon t,t)^2 = O(\varepsilon^{-1})$), together with the standing shadow wave condition $\rho_1(\varepsilon t, t) = O(\varepsilon^{-2})$ (from lines 291 and 318), the theorem asserts approximate weak solution convergence $I = O(\varepsilon)$ and $J_i = O(\varepsilon)$.
- **Issue**:
  Cauchy–Schwarz / scalar interpolation between $\rho_1 = O(\varepsilon^{-2})$ and $\rho_1 u_1^2 = O(\varepsilon^{-1})$ yields $\rho_1 u_1 = O(\varepsilon^{-3/2})$, so the exterior mass boundary flux $\varepsilon^2 \rho_1 u_1$ is $O(\varepsilon^{1/2})$, which vanishes as $\varepsilon \to 0^+$ (giving distributional convergence $I(\varepsilon, \varphi) \to 0$) but is strictly coarser than the $O(\varepsilon)$ rate defining `IsApproxWeakSol`. Obtaining $I(\varepsilon, \varphi) = O(\varepsilon)$ requires the sharper bound $\rho_1 u_1 = O(\varepsilon^{-1})$ (or $\varepsilon^2 \rho_1 u_1 - L(t) = O(\varepsilon)$).
- **Lean sharpness check**:
  `Papers.arxiv_2508_12492.disproof_sdw0_half_power_not_bigO_id` (`ShadowWaveBenchmarks.lean`) formally proves $\neg\,(\varepsilon \mapsto \varepsilon^{1/2}) = O_{\mathcal{N}_>(0)}(\mathrm{id})$.
- **Repairs**:
  - `ShadowWaveTheorems.thm_sdw0_distributional` proves exact distributional convergence $I(\varepsilon, \varphi) \to 0$ and $J_i(\varepsilon, \varphi) = O(\varepsilon)$ under the paper's exact assumptions Eq. (2.15) ($\rho_1 u_1^2 = O(\varepsilon^{-1})$) and $\rho_1 = O(\varepsilon^{-2})$ (with repaired mass ODE $\frac{t}{3}\alpha'(t) + \alpha(t) = 0$).
  - `ShadowWaveTheorems.thm_sdw0_repaired` and `thm_sdw0_general` establish full $O(\varepsilon)$ `IsApproxWeakSol` residuals for both mass and momentum when $\rho_1 u_1 = O(\varepsilon^{-1})$ (or $\varepsilon^2 \rho_1 u_1 - L(t) = O(\varepsilon)$).

---

### 5. Missing Barrier or Initial-Density Hypothesis in Global Self-Similar Monotonicity (Section 3.2, Theorem 3.2, lines 886–893)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 3.2, Theorem 3.2, lines 886–893)**:
  Let $(R, W)$ solve the self-similar ODE system (3.1) with collapse initial conditions
  $$W(\varepsilon) = \tilde{v} - 1, \quad W'(\varepsilon) = \frac{\tilde{v}_1 - \tilde{v}}{\varepsilon}, \quad R(\varepsilon) = \frac{d_1}{\varepsilon},$$
  where $\tilde{v}, \tilde{v}_1 < 0$, $d_1 > 0$, and $\tilde{v}_1 - \tilde{v} < 0$. Then $W(y) < -1/3$ and $R'(y) < 0$ for every $y \ge \varepsilon$.
- **Issue**:
  Theorem 3.2 omits an initial-density bound or global barrier condition. In Proposition 3.3, persistence of $H(y) = W'(y)y + 3W(y) + 1 < 0$ requires $-2W(y) - R(y) > 0$. Without restricting $R(\varepsilon) = d_1 / \varepsilon$ relative to $|W(\varepsilon)|$, a large initial density $d_1$ renders $H'(y_p) = \frac{1}{2}W(y_p)y_p(-2W(y_p) - R(y_p)) > 0$, pushing $H$ and $R'$ positive and driving $W(y)$ past $-1/3$.
  *(Minor typographical slips in the proof of Proposition 3.3 at line 866—omitting the factor $y_p$ in $H(y_p) = W'(y_p)y_p + 3W(y_p) + 1$—and in line 897—writing $-W - R$ instead of $-2W - R$—as well as the boundary strict-vs-weak sign typos at lines 790 and 839 of Lemma 3.1 and Lemma 3.2 were quietly handled using the true mean-value / extremum arguments in `SelfSimilarBounds`.)*
- **Lean counterexample**:
  `Papers.arxiv_2508_12492.disproof_thm_main_anl` (`CollapseCounterexample.lean`) constructs an explicit piecewise Picard–Lindelöf solution of `IsSelfSimilarODEOn A` for both $A = 0$ and $A = 1$ starting at $\varepsilon = 1$, $\tilde{v} = -0.01$, $\tilde{v}_1 = -0.02$, $d_1 = 10^6$ (all standing hypotheses satisfied), which crosses $W(y_{\mathrm{final}}) > -1/3$ and attains $R'(y_{\mathrm{final}}) > 0$ at $y_{\mathrm{final}} > 1$.
- **Repairs**:
  - `SelfSimilarBounds.thm_main_anl_repaired` proves global $W(y) < -1/3$ and $R'(y) < 0$ under the barrier hypothesis $\forall y > \varepsilon,\; 0 < -2W(y) - R(y)$.
  - `SelfSimilarBounds.thm_main_anl_of_small_d1` proves $W(y) < -1/3$, $R'(y) < 0$, $R(y) > 0$, and $R(y) \le R(\varepsilon)$ unconditionally whenever $d_1 \le \frac{2}{3}\varepsilon$ (propagating the barrier automatically), and `SelfSimilarExistence.exists_global_selfSimilar_collapse_ode` constructs genuine global solutions on $[\varepsilon, \infty)$ under $0 < d_1 \le \frac{2}{3}\varepsilon$ for all $A \in [0, 1]$.

---

### 6. Omitted Pressure Factor $A$ in the $W(b) = -1$ ODE Identity (Section 3.2, line 1082)

- **Compiled claim (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`, Section 3.2, Proposition 3.4 proof, line 1082)**:
  At a point $b$ where $W(b) = -1$, the proof writes
  $$-b^2 W''(b) = \frac{1}{2}b^2(W'(b)b - R(b)) + (W'(b)b + 1)^2 - 1 - \frac{H(b)}{2} > 0.$$
- **Issue**:
  Substituting $W(b) = -1$ into the second ODE (3.1) gives $-\frac{A}{2} H(b)$ rather than $-\frac{H(b)}{2}$, omitting the pressure parameter $A \in \{0, 1\}$. When $A = 0$ (pressureless collapse), the last term vanishes identically rather than equaling $-H(b)/2$.
- **Lean counterexample**:
  `Papers.arxiv_2508_12492.disproof_ode_at_W_eq_neg_one_missing_A` (`ShadowWaveBenchmarks.lean`) checks $(R, W, W', W'') = (0, -1, 0, 0)$ at $A = 0, b = 1$, where the exact ODE `ssODEMomRes 0 1` holds ($0 = 0$) and the amended identity holds ($0 = 0$), whereas the unmodified expression without $A$ evaluates to $0 \neq 1$.
- **Formalization**:
  `SelfSimilarBounds.ode_at_W_eq_neg_one` proves the exact identity with $-\frac{A}{2} H(b)$ for arbitrary $A : \mathbb{R}$. *(Note: the conclusion $W(y) < -1$ on $(\varepsilon, y_d]$ in Proposition 3.4 still holds unconditionally via elementary convexity / mean-value monotonicity in `prop_W_lt_neg_one_before_yd` and `prop_W_lt_neg_one_before_yd_of_convex` without needing `-H(b)/2`.)*

## Source & Attribution

- **Title**: *Spherically symmetric collapsing solution in the form of shadow wave*
- **Author(s)**: Marko Nedeljkov, Sanja Ružičić
- **Copyright**: Copyright © 2025 Marko Nedeljkov, Sanja Ružičić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12492 (`arXiv:2508.12492v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in the formalization resides strictly inside `namespace Papers.arxiv_2508_12492`, exported via [`Papers/arxiv_2508_12492.lean`](Papers/arxiv_2508_12492/).
- **Mathematical fidelity & formalization notes**: All compiled mathematical definitions, lemmas, propositions, theorems, and examples from Sections 1–3 of `Gravitational_collapse_HE_v2.tex` are formalized faithfully on genuine 3D Euclidean, test-function, radial PDE, and Picard–Lindelöf ODE carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six formalization notes in `arXiv:2508.12492v1` are documented in `## Formalization Notes`, proved false on genuine PDE/ODE counterexamples, and paired with sharp amended theorems.
- **Excluded non-theorem items**: The compiled numerical Runge–Kutta illustration (Figure 1, external file `ex3.eps` absent from the arXiv tarball) and qualitative commentary about possible post-inflection dynamics for $y > y_d$ or polytropic extensions (`p(\rho) = \kappa \rho^\gamma`) are non-theorem numerical/heuristic remarks; the exact initial values and derivatives of Example 3.1 (`W(\varepsilon) = -5`, `W'(\varepsilon) = -100`, `R(\varepsilon) = 500` at $\varepsilon = 0.01, A = 0$) and the post-inflection outflow slope bound $W'(y) < -(3W+1)/y < 2/y$ are formally proved.

## Canonical Upstream Carriers Reused

- Radial compressible fluid differential operators and unit vector fields: [`PaperLib.Analysis.CompressibleEuler.RadialEquations`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CompressibleEuler/RadialEquations.lean) (`CompressibleEuler.radialUnitDir`, `radialScalarField`, `radialVectorField`, `multiDMassResidual`, `multiDMomentumResidual`, `radialConservativeMassResidual`, `radialMassResidual`, `radialConservativeMomentumResidual`).
- Test-function distribution spaces `𝓓(spacetimeDomain, ℝ)`: `Mathlib.Analysis.Distribution.TestFunction`.
- Physical 3D ambient space: `EuclideanSpace ℝ (Fin 3)`.
- Smooth cutoffs & integration by parts: `Real.smoothTransition`, `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`, `TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts`.
- Spherical polar measure disintegration on $S^2$: `TauCeti.MeasureTheory.Constructions.HaarToSphere`.

## Module Map

| Module | Lines | Summary |
|---|---:|---|
| [`RadialNavierStokes.lean`](Papers/arxiv_2508_12492/RadialNavierStokes.lean) | 812 | 3D radial viscous stress `viscousStressEntry`, Fréchet divergence `radialViscousStressDiv`, gravity force, 3D-to-1D PDE equivalence `isRadialNSPSolOn_iff_threeDNSP`, homologous and singular isothermal sphere solutions |
| [`SelfSimilarReduction.lean`](Papers/arxiv_2508_12492/SelfSimilarReduction.lean) | 909 | Self-similar ansatz `(ssRho, ssVelOfW)`, ODE system `IsSelfSimilarODEOn`, spacetime reduction `selfSimilar_solves_radSys`, Section 3.1 critical-point ODEs, large-$y$ asymptotics, and `H'` identity `ssH_deriv_at_zero` |
| [`SelfSimilarBounds.lean`](Papers/arxiv_2508_12492/SelfSimilarBounds.lean) | 791 | Comparison principles (`comp_thm`, `lemma_comp`), `thm_Rvac_sharp`/`thm_Rvac`, `thm_H`, `thm_Hless`, repaired `thm_main_anl_repaired`, unconditional small-density `thm_main_anl_of_small_d1`, pre-$y_d$ bounds, `ode_at_W_eq_neg_one`, and outflow slope bound |
| [`CollapseCounterexample.lean`](Papers/arxiv_2508_12492/CollapseCounterexample.lean) | 954 | Piecewise Picard–Lindelöf ODE counterexample `disproof_thm_main_anl` showing Theorem 3.2 fails for large $d_1 = 10^6$ without a barrier hypothesis |
| [`SelfSimilarExistence.lean`](Papers/arxiv_2508_12492/SelfSimilarExistence.lean) | 1,454 | Global Picard–Lindelöf collapse ODE existence `exists_global_selfSimilar_collapse_ode` on $[\varepsilon, \infty)$ under $0 < d_1 \le \frac{2}{3}\varepsilon$ and classical spacetime PDE solutions `exists_selfSimilar_radSys_collapse_sol` for $A \in \{0, 1\}$ |
| [`ShadowWaveCore.lean`](Papers/arxiv_2508_12492/ShadowWaveCore.lean) | 1,052 | 3D shadow wave ansatz (`sdwRho`, `sdwU`), weak residuals `weakMassResidual`/`weakMomentumResidual`/`sdwCanonicalMomResidual`, `IsApproxWeakSol`, `IsLocallyUniformlyBigO`, core mass identities, spherical integrals, and `hydrostaticCoreCancellation` |
| [`ExteriorCutoff.lean`](Papers/arxiv_2508_12492/ExteriorCutoff.lean) | 1,012 | Smooth radial-cone cutoff `extCutoff` and boundary-layer integration-by-parts limit `extCutoff_ibp_limit` |
| [`ExteriorDivergence.lean`](Papers/arxiv_2508_12492/ExteriorDivergence.lean) | 685 | Reduction of exterior spacetime weak mass and momentum integrals on $\|x\| \ge \varepsilon t$ to spherical fluxes along $\|x\| = \varepsilon t$ (`integral_exterior_ball_divergence_of_radNSP`) |
| [`ShadowWaveAsymptotics.lean`](Papers/arxiv_2508_12492/ShadowWaveAsymptotics.lean) | 1,350 | Global test-function Taylor bounds `exists_testFunction_taylor_bounds`, `IsLocallyUniformlyBigO` combinators, and master weak mass residual expansion `weakMassResidual_asymptotic` |
| [`ShadowWaveMomentumCore.lean`](Papers/arxiv_2508_12492/ShadowWaveMomentumCore.lean) | 896 | $O(R^2)$ spherical dipole expansion `sphere_coord_mul_testFunction_bound`, core $1/\|x\|$-stress integrability `sdwMom_core_integrable`, and exterior continuity `sdwMom_ext_continuousOn` |
| [`ShadowWaveMomentum.lean`](Papers/arxiv_2508_12492/ShadowWaveMomentum.lean) | 927 | Master weak momentum residual asymptotic expansion `sdwCanonicalMomResidual_asymptotic_of_radNSP` exposing the core viscous stress contribution $\propto \varepsilon^{\nu-1}$ and exterior dipole gain |
| [`ShadowWaveTheorems.lean`](Papers/arxiv_2508_12492/ShadowWaveTheorems.lean) | 1,073 | Repaired viscous (`thm_sdw_repaired_weak_bounds`, `thm_sdw_repaired`, `thm_sdw_radSys`, `thm_sdw_distributional_of_assum56`) and inviscid (`thm_sdw0_general`, `thm_sdw0_repaired`, `thm_sdw0_distributional`) shadow wave theorems |
| [`ShadowWaveBenchmarks.lean`](Papers/arxiv_2508_12492/ShadowWaveBenchmarks.lean) | 989 | Concrete compactly supported test functions `testFnMass`/`testFnMom`, joint non-vacuity instantiations for all main theorems, and 5 explicit formalization notes counterexamples |
| [`arxiv_2508_12492.lean`](Papers/arxiv_2508_12492/) | 45 | Public umbrella exporting all 13 modules |

## Paper-to-Lean Correspondence

| Paper Location (`Gravitational_collapse_HE_v2.tex`) | Mathematical Item | Lean Declaration(s) |
|---|---|---|
| Sec. 1, Eqs. (1.1), (1.3) (L102–180) | 3D compressible NSP system, density-dependent viscosity $\mu(\rho) = t\rho$, stress tensor | `viscousStressEntry`, `viscousStressEntry_eq_symm_fderiv`, `threeDNSPMassRes`, `threeDNSPMomRes` (`RadialNavierStokes`) |
| Sec. 1, Eq. (1.4) (L183–198) | Spherical reduction, gravitational mass $g(r,t)$, radial NSP equivalence | `radialViscousStressDiv`, `gravityMass`, `radialGravityForce`, `radialNSPMassRes`, `radialNSPMomRes`, `IsRadialNSPSolOn`, `radSys_A`, `eulerPoisson_A`, `isRadialNSPSolOn_iff_threeDNSP` (`RadialNavierStokes`) |
| Sec. 2, Eqs. (2.1), (2.2), (2.5) (L217–279, L319–327) | Shadow wave ansatz, core blowup & dominance, weak mass/momentum residuals $I, J_i$ | `sdwRho`, `sdwU`, `weakMassResidual`, `weakMomentumResidual`, `sdwCanonicalMomResidual`, `IsApproxWeakSol`, `IsLocallyUniformlyBigO`, `tendsto_coreRho_atTop`, `tendsto_outer_div_coreRho_zero` (`ShadowWaveCore`) |
| Sec. 2, Remark 2.1 (L335–346) | Inflow monotonicity of $\alpha$, constant core mass when $\alpha(t) = t^{-3}$ | `alpha_deriv_neg_of_inflow`, `coreMass_const_of_alpha_ode`, `coreMass_inv_cube_eq`, `coreMass_eq` (`ShadowWaveCore`) |
| Sec. 2 (L353–356, L368–378) | Hydrostatic core pressure-gravity cancellation ($\nabla p_\varepsilon = \rho_\varepsilon \mathbf{f}_\varepsilon$), exterior divergence | `coreHydrostaticPressure`, `coreGravity_eq_radialGravityForce`, `hydrostaticCoreCancellation` (`ShadowWaveCore`); `extCutoff_ibp_limit` (`ExteriorCutoff`); `integral_exterior_ball_divergence_of_radNSP` (`ExteriorDivergence`) |
| Sec. 2, Eqs. (2.3), (2.4), (2.6) (L263–332) | Mass residual $I(\varepsilon, \varphi)$ expansion & cancellation of $\beta$ at $\nu = 1$ | `exists_testFunction_taylor_bounds`, `weakMassResidual_asymptotic` (`ShadowWaveAsymptotics`); `disproof_thm_sdw_and_sdw0_mass` (`ShadowWaveBenchmarks`) |
| Sec. 2, Eqs. (2.7), (2.9), (2.10) (L368–462) | Spherical dipole expansion, core viscous stress integral, momentum expansion $J_i(\varepsilon, \varphi)$ | `integral_ball_coreViscStress_dot_sdw` (`ShadowWaveCore`); `sphere_coord_mul_testFunction_bound` (`ShadowWaveMomentumCore`); `sdwCanonicalMomResidual_asymptotic_of_radNSP` (`ShadowWaveMomentum`) |
| Sec. 2, Theorem 2.1 (Eqs. (2.13)–(2.14), L474–501) | Repaired viscous shadow wave theorems ($O(\varepsilon)$ and distributional $1 < \nu < 2$) | `thm_sdw_momentum_weak_bounds`, `thm_sdw_repaired_weak_bounds`, `thm_sdw_repaired`, `thm_sdw_radSys`, `thm_sdw_distributional_of_assum56` (`ShadowWaveTheorems`); `disproof_thm_sdw_momentum_nu_one` (`ShadowWaveBenchmarks`) |
| Sec. 2, Theorem 2.2 (Eq. (2.15), L518–552) | Repaired inviscid Euler–Poisson shadow wave theorems ($O(\varepsilon)$ and $O(\varepsilon^{1/2})$ distributional) | `thm_sdw0_general`, `thm_sdw0_repaired`, `thm_sdw0_distributional` (`ShadowWaveTheorems`); `disproof_sdw0_half_power_not_bigO_id` (`ShadowWaveBenchmarks`) |
| Sec. 3, Theorem 3.1, Eqs. (3.1)–(3.2) (L587–655) | Self-similar reduction, collapse initial data, initial $R'(\varepsilon) < 0$ | `ssSimilarityVar`, `ssRho`, `ssVelOfW`, `ssH`, `IsSelfSimilarODEOn`, `HasCollapseInitCond`, `selfSimilar_solves_radSys`, `collapseInit_spacetime_values`, `collapseInit_implies_R_deriv_neg` (`SelfSimilarReduction`); `exists_global_selfSimilar_collapse_ode`, `exists_selfSimilar_radSys_collapse_sol` (`SelfSimilarExistence`) |
| Sec. 3.1, Eq. (3.5) (L680–713) | Inviscid isothermal & pressureless critical-point ODE reductions | `inviscid_isothermal_ss_ode`, `inviscid_isothermal_ss_ode_of_eulerPoisson`, `inviscid_pressureless_ss_ode`, `inviscid_pressureless_ss_ode_of_eulerPoisson` (`SelfSimilarReduction`) |
| Sec. 3.2, Lemma 3.1 (L783–792) | Strict derivative comparison on $[a, b]$ | `comp_thm` (`SelfSimilarBounds`) |
| Sec. 3.2, Proposition 3.1 (L796–820) | Power-law upper bound near $y = \varepsilon$ and vanishing as $\varepsilon \to 0^+$ | `thm_Rvac_sharp`, `thm_Rvac`, `tendsto_Rvac_upperBound` (`SelfSimilarBounds`) |
| Sec. 3.2, Lemma 3.2, Proposition 3.2 (L822–853) | ODE comparison with $f(x, u)$ and persistence of $W < -1/3$ when $H < 0$ | `lemma_comp`, `thm_H` (`SelfSimilarBounds`) |
| Sec. 3.2, Proposition 3.3, Eq. (3.8) (L859–880) | Persistence of $H(y) < 0$ under barrier $-2W - R > 0$ | `hasDerivAt_ssH_of_ode`, `ssH_deriv_at_zero` (`SelfSimilarReduction`); `thm_Hless` (`SelfSimilarBounds`) |
| Sec. 3.2, Theorem 3.2 (L886–906) | Global $W(y) < -1/3$ and $R'(y) < 0$ (repaired barrier, unconditional $d_1 \le \frac{2}{3}\varepsilon$, and counterexample) | `R_pos_of_ssODEMassRes`, `thm_main_anl_repaired`, `thm_main_anl_of_small_d1` (`SelfSimilarBounds`); `exists_global_collapse_ode_nonvacuous` (`SelfSimilarExistence`); `disproof_thm_main_anl` (`CollapseCounterexample`) |
| Sec. 3.2, Remark 3.3, Eqs. (3.10)–(3.11) | Sign of velocity vs. $W$, $t \to 0^+$ asymptotics, singular isothermal sphere | `ssVelOfW_pos_iff`, `ssVelOfW_neg_iff`, `tendsto_ss_at_zero_time`, `tendsto_W''_zero_atTop_of_assym_inf`, `exact_isothermal_sol_2_div_y_sq` (`SelfSimilarReduction`) |
| Sec. 3.2, Example 3.1 | Runge–Kutta numerical example initial data | `example_rungeKutta_init` (`SelfSimilarReduction`) |
| Sec. 3.2, Proposition 3.4 & slope bound (L1074–1090) | Persistence of $W < -1$ up to $y_d$, $W(b) = -1$ ODE identity, outflow slope bound $W'(y) < 2/y$ | `prop_W_lt_neg_one_before_yd`, `prop_W_lt_neg_one_before_yd_of_convex`, `ode_at_W_eq_neg_one`, `deriv_W_lt_two_div_of_ssH_neg` (`SelfSimilarBounds`); `disproof_ode_at_W_eq_neg_one_missing_A` (`ShadowWaveBenchmarks`) |
| Non-vacuity benchmarks | Explicit joint hypothesis satisfaction on exact PDE & self-similar collapse solutions | `homologousRho`, `isothermalSphereRho` (`RadialNavierStokes`); `benchmark_thm_sdw_radSys_homologous`, `benchmark_thm_sdw_distributional_homologous`, `benchmark_thm_sdw0_isothermal`, `benchmark_selfSimilar_radSys_collapse` (`ShadowWaveBenchmarks`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_12492
lake exe axioms --module Papers.arxiv_2508_12492
```
