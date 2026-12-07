# Guidance and Control of Unmanned Surface Vehicles via HEOL (`arXiv:2505.00168v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled LaTeX source of
Loïck Degorre, Emmanuel Delaleau, Cédric Join, and Michel Fliess,
*Guidance and Control of Unmanned Surface Vehicles via HEOL* (`arXiv:2505.00168v1`,
file `2025-ifac-flat-mfc-usv.tex` prior to `\end{document}`), formalized in
`Papers/arxiv_2505_00168/Errata.lean`, `Papers/arxiv_2505_00168/HEOLController.lean`, and
`PaperLib/Optimization/ModelFreeControl/SecondOrder.lean`.

1. **Tracking-error definition and iPD disturbance-estimate sign (`Section 4.2`, lines 513–524 and 595–600)**
   - *Source text*: After setting `w_x = w_x^* - \Delta w_x` and `w_y = w_y^* - \Delta w_y`, the
     displayed line (521–522) prints `e_x = w_x^* - w_x`, `e_y = w_y^* - w_x` alongside
     `\ddot{e}_x = \Delta w_x`, `\ddot{e}_y = \Delta w_y`, and later (lines 597–598) prints
     `w_\zeta = \ddot{\zeta}^* + K_d \dot{e}_\zeta + K_p e_\zeta - \widehat{F}_\zeta`.
   - *Discrepancy*: The position tracking error is `e_\zeta = \zeta^* - \zeta` (while
     `\Delta w_\zeta = w_\zeta^* - w_\zeta`), and under the homeostat
     `\ddot{e}_\zeta = F_\zeta + \Delta w_\zeta` (`eq:homeo`, lines 527–532) and the iPD law
     `\Delta w_\zeta = -(K_p e_\zeta + K_d \dot{e}_\zeta + \widehat{F}_\zeta)` (`eq:ipd`, line 545),
     substituting `w_\zeta = w_\zeta^* - \Delta w_\zeta` yields
     `w_\zeta = \ddot{\zeta}^* + K_d \dot{e}_\zeta + K_p e_\zeta + \widehat{F}_\zeta` (the printed
     `-\widehat{F}_\zeta` corresponds instead to replacing `\widehat{F}_\zeta` by `-\widehat{F}_\zeta`
     or flipping the sign of `F_\zeta` in `eq:homeo`).
   - *Verification & repair*: `Papers.arxiv_2505_00168.counterexample_ipd_sign_mismatch`
     demonstrates the discrepancy (`F + (w_nom - w_printed) ≠ -K_d * de - K_p * e` for constant
     mismatch `F = \widehat{F} = 5` at `e = \dot{e} = 0`), while `trackingError`,
     `trackingErrorVel`, `trackingError_closedLoop_split`, and `heolBrunovskyControl` formalize the
     sign-consistent equations.

2. **Second-order algebraic estimator polynomial factor and control sign (`Section 4.2`, `eq:estimat`, lines 535–541)**
   - *Source text*: `eq:estimat` (line 538) writes `(T - \sigma^2) - 4(T - \sigma)\sigma + \sigma^2`
     as the weight multiplying `e_\zeta(\sigma + t - T)` and adds `+\frac{1}{2}(T - \sigma)^2\sigma^2 \Delta w_\zeta(\sigma + t - T)`.
   - *Discrepancy*: In `(T - \sigma)^2`, the exponent was placed inside the parentheses as `(T - \sigma^2)`
     instead of `(T - \sigma)^2 - 4(T - \sigma)\sigma + \sigma^2 = \frac{d^2}{d\sigma^2}\bigl[\frac{1}{2}(T-\sigma)^2\sigma^2\bigr]`
     (and for `\ddot{e}_\zeta = F_\zeta + \Delta w_\zeta`, twice integration by parts requires
     subtracting `\frac{1}{2}(T - \sigma)^2\sigma^2 \Delta w_\zeta`). Without both corrections, the
     estimator fails to annihilate constant signals `e \equiv 1` and fails to cancel known controls
     `\Delta w \equiv 1`.
   - *Verification & repair*: `Papers.arxiv_2505_00168.counterexample_literalPrintedAlgebraicEst`
     proves that for `T = 1` and zero disturbance `F \equiv 0`, the literal printed formula
     evaluates to `20` on `e \equiv 1, \Delta w \equiv 0` and to `5` on
     `e(t) = \frac{1}{2} t^2, \Delta w \equiv 1`, whereas `Dynamics.secondOrderAlgebraicEst` in
     `PaperLib/Optimization/ModelFreeControl/SecondOrder.lean` (and `heolAlgebraicEst`) evaluates
     to `0` on both and satisfies exact constant recovery and uniform `L^\infty` bounds.

3. **Axis-swapped reference velocity terms in reconstructed heading (`Section 4.2`, `eq:reconstruct_final`, line 607)**
   - *Source text*: `eq:reconstruct_final` (lines 607–608) writes
     `\psi = \arctan\bigl((w_y + \beta \dot{x}^*) / (w_x + \beta \dot{y}^*)\bigr)` alongside
     `F_u = (w_x + \beta \dot{x}^*) \cos\psi + (w_y + \beta \dot{y}^*) \sin\psi`.
   - *Discrepancy*: Comparing with `eq:reconstruct` (lines 397–398), `\dot{x}^*` and `\dot{y}^*` are
     interchanged in the heading ratio; the consistent ratio is
     `(w_y + \beta \dot{y}^*) / (w_x + \beta \dot{x}^*)`.
   - *Verification & repair*: `Papers.arxiv_2505_00168.counterexample_literalPrintedPsiFinal`
     proves that for `\beta = 10`, `(\dot{x}^*, \dot{y}^*) = (2, 1)`, and `(w_x, w_y) = (0, 0)`, the
     literal formula of line 607 fails to satisfy `F_u \sin\psi - \beta \dot{y}^* = w_y`, whereas
     `heolGuidanceArctan` and `heolGuidanceArctan2` use the axis-consistent numerator/denominator and
     satisfy exact feedforward inversion (`heolGuidanceArctan2_exact_feedforward`).

4. **Note on Figure 1 body-axis labels (`fig:hov`, `figures/hovercraft.png` vs `eq:mod_SV:x`–`eq:mod_SV:y`)**
   - *Observation*: Figure 1 (`figures/hovercraft.png`) labels the forward surge axis as `\mathbold{y}_B`
     (measured clockwise by angle `\psi` from `\mathbold{y}_0`) and the transverse sway axis as
     `\mathbold{x}_B`, whereas the kinematic equations `eq:mod_SV:x`–`eq:mod_SV:y` (lines 261–262)
     use the standard right-handed rotation
     `\dot{x} = u \cos\psi - v \sin\psi`, `\dot{y} = u \sin\psi + v \cos\psi` corresponding to
     `\mathbold{x}_B` along surge `u` and `\mathbold{y}_B` along sway `v` rotated counterclockwise
     by `\psi` from `(\mathbold{x}_0, \mathbold{y}_0)`. The formalization follows the equations
     `eq:mod_SV`–`eq:reconstruct_final` consistently throughout.

## Source & Attribution

- **Title**: *Guidance and Control of Unmanned Surface Vehicles via HEOL*
- **Author(s)**: Loïck Degorre, Emmanuel Delaleau, Cédric Join, Michel Fliess
- **Copyright**: Copyright © 2025 Loïck Degorre, Emmanuel Delaleau, Cédric Join, Michel Fliess (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00168 (`arXiv:2505.00168v1`); Joint IFAC Conference: SSSC, TDS, COSY (2025), arXiv `eess.SY`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical models, differential flatness proofs, Brunovský input transformations, homeostat/iPD closed-loop stabilization arguments, second-order algebraic disturbance estimation, Riachy's integral derivative-free reformulation, cascade HEOL thruster guidance, and the numerical parameter configurations of Sections 2–5 and the Appendix of `arXiv:2505.00168v1`, proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Because Section 5 evaluates the controller via numerical ODE simulations (`Figures 3–8`) rather than closed-form trajectories, this formalization proves the exact structural properties of the Section 5 benchmarks (non-circularity of the Otter-like USV coefficients, nonzero physical yaw Munk coupling `c ≠ 0` forced by `a = 0.58 ≠ 1` under the Appendix formulas, non-degenerate straight-line hovercraft solution, and an explicit closed-loop Brunovský/homeostat/iPD stabilization witness with `e_y(0) = 10` under constant wind disturbance) rather than reproducing discrete simulation plots. Because Section 5.2 specifies `a = 0.58`, `b = -1.72` (rounding `-1/a`), `β_u = 10`, and `β_v = 15` without specifying numerical values for `c` or `γ`, `otterUsvBenchmarkCoefficients` parameterizes both `c` and `γ`.

## Module Map

- `PaperLib.Optimization.ModelFreeControl.SecondOrder` (`PaperLib/Optimization/ModelFreeControl/SecondOrder.lean`): Paper-independent second-order ultra-local models, iPD error control, Riachy's integral output reduction, second-order sliding-window algebraic estimator (`secondOrderAlgebraicEst`) with exact twice-integration-by-parts cancellation and uniform approximation bounds, quadratic Routh–Hurwitz criterion (`IsQuadraticHurwitz`), and Lyapunov exponential stability (`ipdLyapunovEnergy_le_exp`, `tendsto_zero_of_secondOrder_ipd`).
- `Papers.arxiv_2505_00168.VehicleModels` (`Papers/arxiv_2505_00168/VehicleModels.lean`): Physical hydrodynamic parameters (`HydrodynamicCoefficients`, Appendix), reduced three-DOF underactuated surface vessel equations (`IsSurfaceVesselSolution`), circular-hull hovercraft reduction (`IsHovercraftSolution`), yaw subsystem decoupling (`hovercraft_yaw_decoupled`), physical `a ≠ 1 → c ≠ 0` constraint (`toSurfaceVesselCoefficients_c_ne_zero_of_a_ne_one`, `otterUsvBenchmark_c_ne_zero_of_physical`), and Section 5 benchmark configurations (`otterUsvBenchmarkCoefficients`, `exists_physical_otterUsv_coefficients`, `otterUsvBenchmark_ne_hovercraft`, `exists_nondegenerate_hovercraft_solution`).
- `Papers.arxiv_2505_00168.Flatness` (`Papers/arxiv_2505_00168/Flatness.lean`): Twice-differentiable planar flat output trajectories (`PlanarFlatTrajectory`), forward and converse differential flatness (`hovercraft_implies_flatness`, `flatness_arctan_implies_hovercraft`), and four-quadrant `Real.arctan2` singularity-free reconstruction (`flatness_arctan2_implies_hovercraft`, Remark 1).
- `Papers.arxiv_2505_00168.BrunovskyForm` (`Papers/arxiv_2505_00168/BrunovskyForm.lean`): Planar Brunovský double-integrator coordinates and virtual acceleration inputs (`IsBrunovskySolution`), bidirectional dynamical equivalence with the hovercraft model (`hovercraft_toBrunovskySolution`, `brunovskySolution_toHovercraft`), and exact input inversion (`reconstruct_arctan_right_inv`, `reconstruct_arctan2_right_inv`).
- `Papers.arxiv_2505_00168.HEOLController` (`Papers/arxiv_2505_00168/HEOLController.lean`): Nominal feedforward controls (`nominalControl`), explicit surface-vessel mismatch and homeostat equations (`surfaceVessel_homeostat_eq`), repaired algebraic disturbance estimator (`heolAlgebraicEst`), Hurwitz iPD closed-loop exponential stabilization (`heol_closedLoop_exponential_convergence`), Riachy's integral reformulation (`riachy_homeostat_reduction`), cascade HEOL thruster guidance (`heolGuidanceArctan2_exact_feedforward`, `heol_nominal_feedforward_tracking`), and Section 5.1 wind-disturbance closed-loop stabilization witness (`exists_heol_hovercraft_wind_stabilization`).
- `Papers.arxiv_2505_00168.Errata` (`Papers/arxiv_2505_00168/Errata.lean`): Compiling counterexamples on genuine trajectories verifying the three compiled-TeX typos repaired in `## Formalization Notes`.
