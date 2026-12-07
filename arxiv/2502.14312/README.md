# Capillary Rise with a Slip Boundary Condition (`arXiv:2502.14312`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Authors:** Isidora Rapajić, Srboljub Simić, and Endre Süli
- **Title:** *Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time Dynamics of Solutions to Washburn's Equation*
- **Source:** `arXiv:2502.14312` (source TeX)

## Formalization Notes

The notes below record three localized statement discrepancies identified in the compiled LaTeX source `CapillaryRiseWithSlip.tex` (`arXiv:2502.14312`), together with the corresponding Lean counterexamples and amended statements.

### 1. Base Traction Integrals in Appendix B.3.2 (lines 1275–1276)

- **Source location:** Appendix B.3.2 (*Global forms of balance laws and Washburn's equation*), `CapillaryRiseWithSlip.tex`, lines 1275–1276 (`arXiv:2502.14312`).
- **Discrepancy:** From the local traction formulas $\mathbf{t}_1(\mathbf{n}_1) = p(0)\mathbf{e}_z - \mu (\partial_r v_z)\mathbf{e}_r$ (line 1255) and $\mathbf{t}_3(\mathbf{n}_3) = -p(h(t))\mathbf{e}_z + \mu (\partial_r v_z)\mathbf{e}_r$ (line 1269), the printed integrals over the bottom and top bases replace $\int_0^{2\pi} \mathbf{e}_r(\varphi)\,\mathrm{d}\varphi = \mathbf{0}$ by $2\pi \mathbf{e}_z$, giving
  $$\int_{\partial\mathcal{P}_{t1}} \mathbf{t}_1(\mathbf{n}_1)\,\mathrm{d}S_1 = R^2\pi p(0)\mathbf{e}_z - 2\pi\mu \left[\int_0^R r\,\frac{\partial v_z}{\partial r}\,\mathrm{d}r\right]\mathbf{e}_z,$$
  $$\int_{\partial\mathcal{P}_{t3}} \mathbf{t}_3(\mathbf{n}_3)\,\mathrm{d}S_3 = -R^2\pi p(h(t))\mathbf{e}_z + 2\pi\mu \left[\int_0^R r\,\frac{\partial v_z}{\partial r}\,\mathrm{d}r\right]\mathbf{e}_z.$$
  Because $\mathbf{e}_r(\varphi) = \cos\varphi\,\mathbf{e}_x + \sin\varphi\,\mathbf{e}_y$ has $\int_0^{2\pi} \mathbf{e}_r(\varphi)\,\mathrm{d}\varphi = \mathbf{0}$, the radial shear contributions vanish identically in each base integral individually. When added together on line 1281, the two spurious axial terms cancel, leaving the combined base force $R^2\pi [p(0) - p(h(t))]\mathbf{e}_z$ and the downstream Washburn equation unaffected.
- **Lean verification and repair (`Derivation.lean`):**
  - Exact base integrals: `CapillaryRiseWithSlip.bottomTractionIntegral_eq` ($= R^2\pi p(0)\mathbf{e}_z$), `CapillaryRiseWithSlip.topTractionIntegral_eq` ($= -R^2\pi p(h(t))\mathbf{e}_z$), and combined cancellation `CapillaryRiseWithSlip.bottom_add_top_tractionIntegral_eq`.
  - Disproof for every nondegenerate physical Poiseuille configuration ($R > 0$, $\mu \neq 0$, $v \neq 0$): `CapillaryRiseWithSlip.appendixB_bottomTraction_ne_paper_formula` and `CapillaryRiseWithSlip.appendixB_topTraction_ne_paper_formula`.

### 2. Boundary Case $\alpha = 0$ in the Transformation Lemma (Section 4, lines 481–507)

- **Source location:** Section 4 (*Global existence and uniqueness*), `\label{lema::transformisana_jednacina}` (`eq::H_jednacina`–`eq::transformisani_pocetniUslovi`), `CapillaryRiseWithSlip.tex`, lines 481–507 (`arXiv:2502.14312`).
- **Discrepancy:** The transformation lemma states for all $\alpha \ge 0$ that the dimensionless IVP $\omega (H H')' + \beta H H' + H = 1$ with $H(0) = \alpha$, $H'(0) = 0$ transforms via $u(s) = \frac{1}{2}H(\sqrt{\omega}\,s)^2$ into $u'' + (\beta/\sqrt{\omega})u' + \sqrt{2u} = 1$ with $u(0) = \alpha^2/2$, $u'(0) = 0$, and the exposition subsequently recovers $H(T) = \sqrt{2 u(T/\sqrt{\omega})}$ across $\alpha \in [0, 3/2]$ (line 1076). While the forward direction holds for every $\alpha \ge 0$, at $\alpha = 0$ the two $C^2([0, \infty))$ IVPs are not equivalent:
  1. Any $H \in C^2([0, \infty))$ satisfying $H(0) = 0$ and $H'(0) = 0$ makes $\omega(H H')' + \beta H H' + H = \omega((H')^2 + H H'') + \beta H H' + H$ vanish at $T = 0$, contradicting the right-hand side $1$. Thus no $C^2([0, \infty))$ solution to `IsDimensionlessWashburnSol ω β 0` exists.
  2. Conversely, the transformed IVP at $\alpha = 0$ admits genuine $C^2$ solutions (`transformedWashburnSol ω β 0` globally and `exists_isTransformedWashburnSolOn` locally). Applying $H(T) = \sqrt{2 u(T/\sqrt{\omega})}$ to any such $\alpha = 0$ solution yields $H(0) = 0$ and $H(T)/T \to 1/\sqrt{\omega} \neq 0$ as $T \to 0^+$, so the right-hand derivative at $0$ is $1/\sqrt{\omega} \neq 0$ and $H'(0) = 0$ fails.
  On $\alpha \in (0, 3/2]$, any solution satisfies $u > 0$ on $[0, \infty)$ and both directions hold identically.
- **Lean verification and repair (`DimensionalAnalysis.lean`, `Stability.lean`):**
  - Forward transformation for all $\alpha \ge 0$: `CapillaryRiseWithSlip.isTransformedWashburnSol_of_isDimensionlessWashburnSol`.
  - Exact bidirectional equivalence for $\alpha \in (0, 3/2]$: `CapillaryRiseWithSlip.isDimensionlessWashburnSol_iff_isTransformedWashburnSol_of_mem_Ioc` and `CapillaryRiseWithSlip.isTransformedWashburnSol_iff_isDimensionlessWashburnSol_of_mem_Ioc`.
  - Nonexistence and concrete $\alpha = 0$ inverse counterexample at $(\omega, \beta, \alpha, S) = (1, 1, 0, 1)$: `CapillaryRiseWithSlip.not_exists_isDimensionlessWashburnSol_zero`, `CapillaryRiseWithSlip.tendsto_inverse_zero_div`, `CapillaryRiseWithSlip.not_hasDerivWithinAt_inverse_zero_zero`, and `CapillaryRiseWithSlip.exists_isTransformedWashburnSolOn_zero_inverse_not_sol`.
  - Long-time convergence of $H(T) = \sqrt{2 u(T/\sqrt{\omega})}$ for all $\alpha \in [0, 3/2]$ (including $\alpha = 0$): `CapillaryRiseWithSlip.tendsto_inverse_transformedWashburnSol`.

### 3. Sign Typo in Equations `\eqref{eq::AA2}` and `\eqref{eq::AA3}` (Section 4, lines 824 and 832)

- **Source location:** Section 4 (*Global existence and uniqueness*), proof of Theorem `\label{th::global}`, `\label{eq::AA2}` and `\label{eq::AA3}`, `CapillaryRiseWithSlip.tex`, lines 824 and 832 (`arXiv:2502.14312`).
- **Discrepancy:** In the shifted Volterra identity on $[s_*, S]$ for $\alpha = 0$, `\eqref{eq::AA2}` and `\eqref{eq::AA3}` print the coefficient of $u'_* := u'(s_*)$ as
  $$\frac{\sqrt{\omega}}{\beta}\left(1 - \mathrm{e}^{\frac{\beta(s - s_*)}{\sqrt{\omega}}}\right) u'_*,$$
  omitting the minus sign in the exponent. Integrating $u'' + (\beta/\sqrt{\omega})u' = 1 - \sqrt{2u}$ from $s_*$ yields
  $$\frac{\sqrt{\omega}}{\beta}\left(1 - \mathrm{e}^{-\frac{\beta(s - s_*)}{\sqrt{\omega}}}\right) u'_*.$$
  Because $u'(s_*) > 0$ when $\alpha = 0$, for $s > s_*$ the printed factor $1 - \exp(\beta(s - s_*)/\sqrt{\omega})$ is strictly negative, making the printed right-hand side strictly smaller than $u(s)$. Since the Grönwall uniqueness step compares two solutions with identical initial values $(u_*, u'_*)$ at $s_*$, the cancellation leaves the downstream uniqueness argument unaffected.
- **Lean verification and repair (`WellPosedness.lean`):**
  - Sharp shifted Volterra identity with the corrected exponential factor: `CapillaryRiseWithSlip.eq_shiftedVolterra_of_isTransformedWashburnSolOn`.
  - Concrete counterexample on the actual solution `u := transformedWashburnSol 1 1 0` at $s = 1$, $s_* = 1/2$: `CapillaryRiseWithSlip.aa2_printed_formula_ne_solution_witness`.

## Source & Attribution

- **Title**: *Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time Dynamics of Solutions to Washburn's Equation*
- **Author(s)**: Isidora Rapajić, Srboljub Simić, Endre Süli
- **Copyright**: Copyright © 2025 Isidora Rapajić, Srboljub Simić, Endre Süli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14312 (`arXiv:2502.14312v1`); DOI: https://doi.org/10.1016/j.physd.2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal definitions, continuum-mechanical derivations, asymptotic model reductions, global existence and Hadamard well-posedness theorems, spectral linearization results, Lyapunov basin estimates, and long-time convergence results in Sections 2–5 and Appendices A–B of `arXiv:2502.14312`.

- **Outside scope:** Sections 1 (*Introduction*) and 6 (*Conclusions*) consist solely of prose motivation and future-work discussion without formal theorems; Figures 1–2 contain illustrative schematic and numerical solution plots rather than formal statements.
- **Continuum and PDE framing:** In Section 2 and Appendices A–B, the local cylindrical Navier–Stokes balance laws (`IsCylindricalMassBalance`, `IsCylindricalMomentumBalance`) and 3D divergence/curl identities (`spatialDiv3D`, `spatialCurl3D`) are formulated as pointwise differential identities for differentiable fields on the cylindrical pipe domain, and the global derivation of the 1D Washburn ODE assumes the Poiseuille slip velocity profile and constant capillary pressure drop as in the paper.
- **Formalization notes:** Three localized discrepancies in `arXiv:2502.14312` (Appendix B.3.2 base traction integrals, the $\alpha = 0$ boundary case of Section 4's transformation lemma, and a sign typo in Section 4's shifted Volterra formulas) are documented with compiling Lean counterexamples and sharp corrected statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / labels | Lean module | Summary of contents |
|:--- |:--- |:--- |
| Sec. 2.1–2.2, App. A, App. B.1 (`eq::MassBL`, `eq::MomentumBL`, `eq::VelocityField`, `eq::PressureField`, `eq::MassBalanceCylindrical`, `eq::MomentumBalanceCylindrical`) | [`CylindricalFlow.lean`](Papers/arxiv_2502_14312/CylindricalFlow.lean) | Cylindrical orthonormal frame, 3D Cartesian divergence/curl and cylindrical operators, pipe domain `pipeDomain` and boundary faces, axially parallel flow reduction $\partial_z v_z = 0$ and pressure reduction $p = p(z)$. |
| Sec. 2.3–2.4, App. B.2–B.4 (`eq::Poiseuille`, `eq::slipParameter`, `eq::MeanVelocity`, `eq::MomentumBalanceGlobal`, `eq::StressAcheson`, `eq::dimensionalWashburn`, `eq::Jurin_height`) | [`Derivation.lean`](Papers/arxiv_2502_14312/Derivation.lean) | Poiseuille profile with Navier slip length $L \ge 0$, slip parameter $\beta = (1 + 4L/R)^{-1}$, mean velocity $\bar{v} = v/(2\beta)$, global momentum, body-force, and Acheson boundary traction Bochner integrals, equivalence with `IsDimensionalWashburnSol`, Jurin height uniqueness, and Appendix B.3.2 base-traction counterexamples. |
| Sec. 3, Sec. 4 transformation (`eq::dimensionless`, `switala_scaled_with_imemersion1`, `omega_asymp`, `eq::omega_Bo-Oh`, `newscaled_*`, `lema::transformisana_jednacina`) | [`DimensionalAnalysis.lean`](Papers/arxiv_2502_14312/DimensionalAnalysis.lean) | Characteristic time $\tau$, inertia parameter $\omega = \frac{1}{128\cos\theta}(\mathrm{Bo}/\mathrm{Oh})^2$, equivalence between dimensional and dimensionless IVPs, power-law rescaling and all four asymptotic regime limits (negligible gravity, inertia, gravity+inertia with restricted Washburn profile $\sqrt{2t^*/\beta}$, viscosity), $\mathrm{Bo}/\mathrm{Oh}$ limits, transformation equivalence on $\alpha \in (0, 3/2]$, and $\alpha = 0$ counterexamples. |
| Sec. 4 existence & energy (`eq::transformisana_Ujednacina`, `eq::transformisani_pocetniUslovi`, `eq::AA`, `eq::AA+`, `eq::EnergyEstimate`, `th::global`) | [`WashburnExistence.lean`](Papers/arxiv_2502_14312/WashburnExistence.lean) | Solution predicates `IsTransformedWashburnSolOn` and `IsTransformedWashburnSol`, positive-part equivalence via `posPartEnergy`, Lipschitz regularized Picard–Lindelöf flows `uReg`, Volterra integral formulation, Arzelà–Ascoli existence on $[0, S]$ for $\alpha \in [0, 3/2]$, strict positivity, and sharp $u < 9/8$ / $u \le 9/8$ bounds. |
| Sec. 4 uniqueness & Hadamard (`th::global`, `eq::AA2`, `eq::AA3`) | [`WellPosedness.lean`](Papers/arxiv_2502_14312/WellPosedness.lean) | Uniqueness on $[0, S]$ for $\alpha \in (0, 3/2]$ via Grönwall, local uniqueness on $[0, s_*]$ at $\alpha = 0$ via Precup's decreasing-operator fixed-point theorem, shifted Volterra extension on $[s_*, S]$ (with corrected kernel sign and `\eqref{eq::AA2}` counterexample), global solutions `transformedWashburnSol` and `dimensionlessWashburnSol`, and Hadamard continuity `continuousOn_transformedWashburnSolMap`. |
| Sec. 5 stability & convergence (`eq::sistem_U`, `eq::critical_U`, `eq::sistem_Ulinear`, `thm:lin`, `eq::crit`, `corr1`, `lema::LyapunovFunction`, `thm:Lyapunov`, `eq::U_bounds`) | [`Stability.lean`](Papers/arxiv_2502_14312/Stability.lean) | Autonomous phase-plane system on $\Omega = \{u \ge 0\}$, unique equilibrium $(1/2, 0)$, Hurwitz linear stability, critical threshold $\omega_* = \beta^2/4$, three-regime spectral trichotomy and critical `-1`-eigenspace, local continuous-time Hartman–Grobman conjugacy, global $C^1$ Lyapunov function `posPartLyapunov`, basin interval $[u_{\min}, u_{\max}] \subseteq [0, 9/8]$, global asymptotic stability in `washburnBasin α` via LaSalle's invariance principle, and convergence $u(s) \to 1/2$, $H(T) \to 1$, $h(t) \to h_e$. |

## Reusable Infrastructure Developed Alongside This Formalization

- [`PaperLib.Analysis.FixedPoint.DecreasingCone`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/DecreasingCone.lean): normal cones on ordered real normed spaces (sequential sandwich characterization, boundedness of order intervals), Precup's fixed-point existence and uniqueness theorem for compact antitone operators on `[u₀, v₀]`, and normal-cone instances on `BoundedContinuousFunction` and `C(X, Y)`.
- [`PaperLib.Dynamics.Hyperbolic.FlowLinearization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Hyperbolic/FlowLinearization.lean): continuous-time exponential dichotomies, Duhamel integral bounds, global continuous-time Hartman–Grobman conjugacy for Lipschitz vector fields, and local continuous-time Hartman–Grobman linearization for $C^1$ vector fields at hyperbolic equilibria on finite-dimensional normed spaces.
