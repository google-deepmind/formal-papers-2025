# Non-Linear Estimators for the Observation and Stabilisation of Falling Liquid Films

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes, *Non-linear estimators for the observation and stabilisation of falling liquid films* (`arXiv:2506.16987v1`).

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source (`article-arxiv.tex`, `arXiv:2506.16987v1`) during formalization in Lean 4, together with formalized counterexamples/comparisons on genuine smooth/matrix carriers and the corrected statements proved in `namespace Papers.arxiv_2506_16987`.

---

### Note 1: Normal-Momentum Gravity Sign & Lubrication Mass Flux (Section 2.1)

- **Location in `arXiv:2506.16987v1`**: `article-arxiv.tex`, Section 2.1 (`sub:navier_stokes`), line 143, compared against Section 2.2 line 199 and Section 2.3 line 213.
- **Printed statement**: Equation `(2.4)` prints the wall-normal momentum balance in coordinates `(x, y)` (with `y` pointing upward from the inclined plate at angle `0 < \theta < \pi/2`) as
  $$\mathrm{Re}(v_t + u v_x + v v_y) = -p_y + 2\cot\theta + v_{xx} + v_{yy},$$
  with `+2\cot\theta` instead of `-2\cot\theta`.
- **Note**: Because the wall-normal gravity component points in the `-y` direction, the hydrostatic pressure gradient satisfies `p_y = -2\cot\theta` at leading order, giving `p(x, y) = -h_{xx}/\mathrm{Ca} + 2\cot\theta (h(x) - y)` and streamwise pressure gradient `p_x = -h_{xxx}/\mathrm{Ca} + 2 h_x \cot\theta`. Integrating `u_{yy} = p_x - 2` with no-slip `u(x, 0) = 0` and zero interfacial shear `u_y(x, h) = 0` then yields the leading-order flux `(h^3/3)(2 - 2 h_x \cot\theta + h_{xxx}/\mathrm{Ca})` appearing in both `(2.14)` (line 199) and `(2.15)` (line 213). With the printed `+2\cot\theta` sign, hydrostatic balance gives `p_y = +2\cot\theta`, flipping the slope term in the lubrication flux to `+2 h_x \cot\theta`.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2506_16987.nusselt_satisfiesNavierStokes2D` and `Papers.arxiv_2506_16987.nusselt_satisfiesPrintedNavierStokes2D` (`Papers/arxiv_2506_16987/NavierStokesFilm.lean`) formalize both the repaired physical system (`SatisfiesNavierStokes2D`, `-2\cot\theta`) and the printed system (`SatisfiesPrintedNavierStokes2D`, `+2\cot\theta`), showing both are satisfied on the flat Nusselt flow (`h_x = 0`) with opposite vertical pressure gradients.
  - `Papers.arxiv_2506_16987.lubrication_flux_of_normal_pressure_sign` (`Papers/arxiv_2506_16987/ThinFilmPDEs.lean`) derives the exact leading-order lubrication flux for both signs `gravSign ∈ {-1, +1}`, and `Papers.arxiv_2506_16987.lubrication_flux_discrepancy_witness` constructs the smooth positive `L`-periodic interface `h(x) = 1 + (1/4)\sin(2\pi x / L)` on which the printed `+2\cot\theta` sign strictly differs from `benneyHydrostaticFlux` at `x = 0` for every `P : ThinFilmParams`.

---

### Note 2: Continuous-Time Algebraic Riccati Equation (CARE) Expression (Section 4)

- **Location in `arXiv:2506.16987v1`**: `article-arxiv.tex`, Section 4 (`sec:restricted_observations`), line 306.
- **Printed statement**: When specializing the static output-feedback LQR optimality system `(4.1)`–`(4.3)` (lines 299–303) to full-state observation `C = I` with feedback gain `K = -R^{-1} B^{\mathsf{T}} P`, line 306 prints
  $$0 = A^{\mathsf{T}} P + P A_c + - P B R^{-1} B^{\mathsf{T}} P,$$
  writing `P A_c` (where `A_c = A + B K`) in place of `P A` and omitting the state-cost matrix `Q` at `+ -`.
- **Note**: Substituting `A_c = A - B R^{-1} B^{\mathsf{T}} P` and `K = -R^{-1} B^{\mathsf{T}} P` into `(4.1)` (`0 = A_c^{\mathsf{T}} P + P A_c + Q + C^{\mathsf{T}} K^{\mathsf{T}} R K C`) with `C = I` and symmetric `P, R` yields
  $$A^{\mathsf{T}} P + P A + Q - P B R^{-1} B^{\mathsf{T}} P = 0.$$
  By contrast, the literal printed right-hand side `A^{\mathsf{T}} P + P A_c - P B R^{-1} B^{\mathsf{T}} P` evaluates along any solution `P` of the true CARE to `-(Q + P B R^{-1} B^{\mathsf{T}} P)`, which is strictly negative definite (and therefore nonzero) whenever `Q \succ 0` and `R \succ 0`.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2506_16987.staticOutputFeedback_id_iff_care` (`Papers/arxiv_2506_16987/FinslerAndLQR.lean`) proves that at `C = 1` with `R.PosDef`, `P.IsSymm`, and `IsUnit S`, the static output-feedback system `SatisfiesStaticOutputFeedback A B 1 Q R P S K` holds if and only if `K = lqrGain B R P`, `(A + B * K) * S + S * (A + B * K)ᵀ + 1 = 0`, and `SatisfiesCARE A B Q R P` (`Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P = 0`).
  - `Papers.arxiv_2506_16987.printedCAREResidual_eq_of_satisfiesCARE`, `Papers.arxiv_2506_16987.printedCAREResidual_ne_zero`, and `Papers.arxiv_2506_16987.printedCAREResidual_thinFilm_fin_one_ne_zero` (`Papers/arxiv_2506_16987/FinslerAndLQR.lean`) prove `printedCAREResidual A B R P = -(Q + P * B * R⁻¹ * Bᵀ * P) ≠ 0` and verify a concrete `Fin 1` thin-film counterexample (`A = -1, B = 1, Q = 1, R = 1, P = √2 - 1`).
  - `Papers.arxiv_2506_16987.existsUnique_stabilizing_care_of_isStabilizable` (`Papers/arxiv_2506_16987/KleinmanAndPseudoinverse.lean`) proves existence and uniqueness of the positive-definite stabilizing solution to the corrected CARE via Kleinman–Newton iteration.

---

### Note 3: Weighted-Residual Flux Estimator Forcing Coupling Term (Section 4.1)

- **Location in `arXiv:2506.16987v1`**: `article-arxiv.tex`, Section 4.1 (`sub:observation_and_estimation`), line 340.
- **Printed statement**: Equation `(4.7)` writes the flux evolution equation of the nonlinear weighted-residual estimator `(z, w)` under known basal actuation `f` as
  $$w_t = -\frac{5w}{2\mathrm{Re}\, z^2} + \frac{5z}{6\mathrm{Re}}\left[2 - 2\cot\theta\, z_x + \frac{z_{xxx}}{\mathrm{Ca}}\right] + \frac{9 w^2 z_x}{7 z^2} - \frac{17 w w_x}{7 z} + \frac{f w}{2 h} + g_2,$$
  printing `+ \frac{f w}{2 h}` (referencing the unmeasured physical film height `h`) in place of `+ \frac{f w}{2 z}`.
- **Note**: In the weighted-residual model `(2.15)` (line 213), the forcing–flux coupling term in `\frac{2\mathrm{Re}}{5} h^2 q_t = \dots + \frac{\mathrm{Re}}{5} h f q` divides by `\frac{2\mathrm{Re}}{5} h^2` to yield `+\frac{f q}{2 h}`. Substituting the estimator variables `(z, w)` for `(h, q)` yields `+\frac{f w}{2 z}` (`wrEstimatorFluxRate`), which depends only on `(z, w)` and known forcing `f`. Whenever `h(x) \neq z(x)` and `f(x) w(x) \neq 0`, the printed expression `+ f w / (2 h)` differs from `wrEstimatorFluxRate`, although both share the identical first-order linearization around the Nusselt equilibrium `(h_0 = 1, z_0 = 1, w_0 = 2/3, f_0 = 0)`.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2506_16987.wrEstimatorFluxRate_eq_wrFluxRate_add` (`Papers/arxiv_2506_16987/NonlinearEstimator.lean`) establishes `wrEstimatorFluxRate P z w f g₂ x = wrFluxRate P z w f x + g₂ x` whenever `z(x) ≠ 0`.
  - `Papers.arxiv_2506_16987.printedWREstimatorFluxRate_discrepancy_witness` (`Papers/arxiv_2506_16987/NonlinearEstimator.lean`) constructs the smooth positive `L`-periodic tuple `h(x) = 1 + (1/4)\sin(2\pi x / L)`, `z(x) = 3/2`, `w(x) = 2/3`, `f(x) = 1`, `g₂(x) = 0` where `h(0) = 1 ≠ 3/2 = z(0)` and `printedWREstimatorFluxRate ≠ wrEstimatorFluxRate` at `x = 0` for every `P : ThinFilmParams`.
  - `Papers.arxiv_2506_16987.hasDerivAt_wrEstimator_nusselt` (`Papers/arxiv_2506_16987/NonlinearEstimator.lean`) proves that both `wrEstimatorFluxRate` and `printedWREstimatorFluxRate` have the identical Gateaux/Fréchet derivative `linWRFluxRHS P zHat wHat fHat x + g₂Hat x` at the Nusselt equilibrium.

---

### Note 4: Leading-Order Flux Approximation in Section 4.2 (`fig:flux-comparision`)

- **Location in `arXiv:2506.16987v1`**: `article-arxiv.tex`, Section 4.2 (`sub:estimation_and_control`), lines 391–398, compared against `(2.14)`–`(2.15)` (lines 199, 213).
- **Printed statement**: Line 391 and the caption of `fig:flux-comparision` (line 395) print the linear leading-order flux approximation `q = 2h/3`, stating at line 398 that it underestimates the magnitude of the deviation from the Nusselt flux `q_N = 2/3` in almost all areas. By contrast, the leading-order `O(1)` lubrication flux closure from `(2.14)`–`(2.15)` is `q_0(h) = (2/3) h^3`, whose perturbation expansion around `h = 1 + \hat{h}` is `2\hat{h} + 2\hat{h}^2 + (2/3)\hat{h}^3` (with linear slope `2` rather than `2/3`).
- **Formalized comparison & witness**:
  - `Papers.arxiv_2506_16987.printedLeadingOrderFlux` and `Papers.arxiv_2506_16987.leadingOrderFlux` (`Papers/arxiv_2506_16987/LinearizationAndDispersion.lean`) formalize both the literal printed linear approximation `q = 2h/3` and the nonlinear `O(1)` lubrication closure `q_0(h) = (2/3) h^3`, together with their Nusselt perturbation formulas (`printedLeadingOrderFlux_nusselt_deviation`, `leadingOrderFlux_nusselt_expansion`).
  - `Papers.arxiv_2506_16987.abs_printedLeadingOrderFlux_sub_lt` proves that at every non-Nusselt positive film height `h(x) > 0` (`h(x) ≠ 1`), `|2 h(x)/3 - 2/3| < |(2/3) h(x)^3 - 2/3|` strictly, and `Papers.arxiv_2506_16987.printedLeadingOrderFlux_discrepancy_witness` exhibits the smooth positive `L`-periodic film `h(x) = 1 + (1/4)\sin(2\pi x / L)` at `x = L/4` (`h(L/4) = 5/4`, `5/6 ≠ 125/96`).

## Source & Attribution

- **Title**: *Non-linear estimators for the observation and stabilisation of falling liquid films*
- **Author(s)**: Oscar Holroyd, Radu Cimpeanu, Susana N. Gomes
- **Copyright**: Copyright © 2025 Oscar Holroyd, Radu Cimpeanu, Susana N. Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16987 (`arXiv:2506.16987v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, lemmas, propositions, theorems, and counterexamples are formalized inside `namespace Papers.arxiv_2506_16987` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every analytical derivation, PDE reduction, stability/Lyapunov/Finsler/CARE/Kleinman synthesis, Moore–Penrose pseudoinverse bound, linear dispersion analysis, staggered Jacobian Schur complement sparsity result, nonlinear estimator formulation, separation principle, and periodic shift symmetry result from `article-arxiv.tex` (`arXiv:2506.16987v1`) is proved; numerical PDE time-stepping experiments and benchmark DNS plots (`Section 2.3`, `Section 4`, `Sections 4.1–4.3`, and `Appendix B`) are empirical simulations outside the scope of formal proof.

Four mathematical discrepancies identified in `arXiv:2506.16987v1` during formalization—along with explicit smooth/matrix counterexamples and corrected/comparison statements—are documented in `## Formalization Notes`.

## Module Map

- [`NavierStokesFilm.lean`](Papers/arxiv_2506_16987/NavierStokesFilm.lean) (Section 2, Eqs. `(2.1)`–`(2.11)`): Dimensional and nondimensional falling-film parameters (`DimensionalFilmParams`, `ThinFilmParams`), 2D Navier–Stokes free-surface system (`SatisfiesNavierStokes2D`, `SatisfiesPrintedNavierStokes2D`), tangential and normal stress projections, Nusselt parabolic base flow verification, and depth-integrated kinematic mass conservation.
- [`ActuatorProfiles.lean`](Papers/arxiv_2506_16987/ActuatorProfiles.lean) (Section 2, Eqs. `(2.12)`–`(2.13)`, `fig:actuators`): Periodic Gaussian suction/blowing actuator profiles (`actuatorProfile`, `basalForcing`), exact unit normalization over `[0, L]`, and convergence to Dirac-delta point forcing as `ω → 0`.
- [`ThinFilmPDEs.lean`](Papers/arxiv_2506_16987/ThinFilmPDEs.lean) (Section 2, Eqs. `(2.14)`–`(2.15)`): Benney long-wave PDE (`benneyFlux`, `benneyRHS`), two-equation weighted-residual integral boundary-layer PDE (`wrVelocityProfile`, `weightedResidualRHS`), Nusselt steady-state verification, genuine `Re → 0⁺` asymptotic limits (`tendsto_weightedResidualRHS_re_zero`, `tendsto_benneyFlux_re_zero`) and long-wave consistency, and Note 1 counterexample (`lubrication_flux_discrepancy_witness`).
- [`HurwitzLyapunov.lean`](Papers/arxiv_2506_16987/HurwitzLyapunov.lean) (Section 3.1–3.2, Eqs. `(3.1)`–`(3.7)`): Infinite-dimensional (`HilbertControlSystem`) and finite-dimensional LQR quadratic objectives, `thinFilmStateWeight`, Hurwitz spectral characterization (`IsHurwitz`), exponential matrix semigroup decay, and continuous-time Lyapunov/Sylvester uniqueness theorems.
- [`FinslerAndLQR.lean`](Papers/arxiv_2506_16987/FinslerAndLQR.lean) (Section 4, Eqs. `(4.1)`–`(4.4)`): Finsler's Lemma (`posDef_sub_smul_transpose_mul_of_neg_on_ker`), static output feedback Lyapunov inequality (`SatisfiesStaticOutputFeedback`), LQR continuous-time algebraic Riccati equation (`SatisfiesCARE`), stabilizability/detectability duality, and Note 2 counterexamples (`printedCAREResidual_ne_zero`, `printedCAREResidual_thinFilm_fin_one_ne_zero`).
- [`KleinmanAndPseudoinverse.lean`](Papers/arxiv_2506_16987/KleinmanAndPseudoinverse.lean) (Sections 4–4.1, Eqs. `(4.1)`–`(4.4)`): Existence and uniqueness of the positive-definite stabilizing CARE solution via Kleinman–Newton iteration (`existsUnique_stabilizing_care_of_isStabilizable`), LQR closed-loop optimality (`le_discreteQuadraticCost_of_satisfiesCARE`), Moore–Penrose pseudoinverse (`moorePenroseMatrix`), Penrose identities, minimum-norm optimality, and nontrivial kernel loss when `p < n`.
- [`LinearizationAndDispersion.lean`](Papers/arxiv_2506_16987/LinearizationAndDispersion.lean) (Sections 3.2 & 4.2, Eqs. `(3.8)`–`(3.10)`, `(4.11)`, `fig:flux-comparision`): Gateaux/Fréchet linearizations around the Nusselt base state (`hasDerivAt_benneyRHS_nusselt`, `hasDerivAt_weightedResidual_nusselt`), leading-order flux comparison (`printedLeadingOrderFlux` `q = 2h/3` vs. `leadingOrderFlux` `(2/3) h^3`, `abs_printedLeadingOrderFlux_sub_lt`), Benney critical Reynolds number `Re_c = (5/4) cot θ`, weighted-residual dispersion relation (`wrDispersionPoly_roots_re_lt_zero_iff`), and unstable Fourier mode counts (`unstableModeCount_benchmark_re50`).
- [`StaggeredJacobian.lean`](Papers/arxiv_2506_16987/StaggeredJacobian.lean) (Appendix A, Eq. `(A.1)`, `fig:jacobian_sparsity`): Staggered half-grid finite differences (`staggeredForwardDiff`, `staggeredBackwardDiff`, `staggeredMidpointAvg`, `staggeredThirdDiff`) factoring `periodicCentralDiff2`, Crank–Nicolson `2n × 2n` block Jacobian Schur complement inverse (`fromBlocks_one₁₁_mul_inv_formula`, `isUnit_fromBlocks_one₁₁_iff`), asymmetric offset-support cancellation (`HasOffsetSupport`) instantiated on the nonlinear staggered weighted-residual Crank–Nicolson Jacobian with 4-point `z_{xxx}` stencil (`hasDerivAt_staggeredWR_crankNicolson`, `hasCyclicBandwidth_staggeredWR_schurComplement`, `isCirculantZMod_staggeredWR_schurComplement_uniform`), proving circulant structure at uniform states and cyclic pentadiagonal bandwidth `≤ 2` everywhere.
- [`NonlinearEstimator.lean`](Papers/arxiv_2506_16987/NonlinearEstimator.lean) (Sections 3.2, 4.1, 4.3, Eqs. `(3.11)`–`(3.12)`, `(4.5)`–`(4.10)`): Discretized Benney and weighted-residual control systems, nonlinear Benney and weighted-residual estimators, Note 3 (`printedWREstimatorFluxRate_discrepancy_witness` and Nusselt linearization invariance), coupled plant–estimator separation principle (`isHurwitz_coupledPlantEstimatorMatrix_iff`), dual LQR observer synthesis (`dualObserver_lqr_synthesis`), periodic shift symmetry with CARE covariance and LQR cost invariance (`uniform_shift_lqr_invariance`, `uniform_shift_thinFilm_lqr_invariance`, `uniform_shift_observer_lqr_invariance`, `relative_shift_not_invariant_witness`), and an end-to-end non-vacuous supercritical falling-film stabilization witness (`supercritical_thinFilm_coupled_control_witness`).
