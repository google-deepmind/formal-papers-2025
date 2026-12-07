# Photon Phase-Space Dynamics in a Plasma Wakefield Accelerator (`arXiv:2512.08295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory and benchmark parameters from Neil Beri, John Palastro, Qian Qian, Kyle Miller, Brandon Russell, and Alexander Thomas, *Photon Phase-Space Dynamics in a Plasma Wakefield Accelerator*, [`arXiv:2512.08295v1`](https://arxiv.org/abs/2512.08295).

This formalization compiles cleanly with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across all six submodules inside `namespace Papers.arxiv_2512_08295`.

## Source & Attribution

- **Title**: *Photon Phase-Space Dynamics in a Plasma Wakefield Accelerator*
- **Author(s)**: Neil Beri, John Palastro, Qian Qian, Kyle Miller, Brandon Russell, Alexander Thomas
- **Copyright**: Copyright © 2025 Neil Beri, John Palastro, Qian Qian, Kyle Miller, Brandon Russell, Alexander Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08295 (`arXiv:2512.08295v1`); arXiv physics.plasm-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Notes

- **Formalized analytical scope**: All analytical equations, coordinate transformations, ODE reparameterizations, closed-form photon trajectories, Liouville and Vlasov conservation laws, Wigner distributions and exact Gaussian marginals, Courant–Snyder ellipse geometry and angular velocity extrema, self-similar matched conditions and Jacobian-transformed `(χ_1, χ_2)` density Eq. `(27)`, Appendix A statistical moments and generalized variance invariant, Section 5 Table I power-law scalings, $A_d$ monotonicity/asymptotics, and Appendix B Table II analytical parameters (Suites B and C) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Numerical & PIC simulation content**: Empirical particle-in-cell (OSIRIS 4.0) and numerical RK45/macroparticle plots (Figs. 1–9 and Table II diagnostic mesh/solver settings) validate the analytical formulas numerically in the paper and are outside analytical proof scope, while the exact analytical parameters of Suites B and C are verified in `Papers/arxiv_2512_08295/ScalingLaws.lean`.
- **Repaired typographical formula discrepancies**: Two printed formula discrepancies in `arXiv:2512.08295v1` — Eqs. `(11b)` and `(19)` — are documented with Lean counterexamples and repaired consistent statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_08295.lean`](Papers/arxiv_2512_08295/) | All | Top-level `public import` umbrella exporting all six submodules |
| [`KineticTheory.lean`](Papers/arxiv_2512_08295/KineticTheory.lean) | Sec. 2.1, Eqs. `(1)`–`(11c)` | Dispersion relation, 1D/3D quasi-photon Hamiltonians & underdense limit, ray equations, Liouville divergence-free flow, Vlasov transport, Wigner distributions, 1D/3D marginals, pulse energy, comoving rays, wake-phase matching |
| [`LinearTrajectories.lean`](Papers/arxiv_2512_08295/LinearTrajectories.lean) | Sec. 2.2.1, Eqs. `(12)`–`(17)` | Linearized ODEs in $z$, $k_\delta$, and $\theta = \ln(k_\delta/k_{\delta 0})$, exact damped oscillatory trajectories, unit-determinant linear flow equivalence, attractor limits, and Eq. `(11b)` exponent discrepancy witness/repair |
| [`PhaseSpaceMoments.lean`](Papers/arxiv_2512_08295/PhaseSpaceMoments.lean) | Sec. 2.2.2 & App. A, Eqs. `(18)`–`(19)`, `(29)`–`(32)` | Initial chirped Gaussian pulse & Wigner density, exact second moments & coefficients $C_1$–$C_5$, generalized variance $\lvert\Sigma\rvert = 1/4$, evolved phase-space density, 2D Gaussian moments, and Eq. `(19)` conditional-variance discrepancy witness/repair |
| [`PhaseSpaceMarginals.lean`](Papers/arxiv_2512_08295/PhaseSpaceMarginals.lean) | Sec. 2.2.2, Eqs. `(20a)`–`(20b)` & energy $U$ | Marginal spatial intensity envelope $\lvert E/E_0\rvert^2$, spectral intensity $\lvert\hat{E}/E_0\rvert^2$, and ultrarelativistic pulse energy $U \propto k_\delta / k_{\delta 0}$ |
| [`SelfSimilar.lean`](Papers/arxiv_2512_08295/SelfSimilar.lean) | Sec. 4, Eqs. `(21)`–`(28)` | Similarity coordinates $(\chi_1, \chi_2)$, autonomous scaled ODEs, Courant–Snyder invariant, emittance $\epsilon_\gamma$, principal axes & eccentricity $\sqrt{6/7}$, polar angular velocity extrema at $\varphi = \pm\pi/4$, unique matching $(\tau, b_0)$, stationary $(\chi_1, \chi_2)$ density Eq. `(27)`, Jacobian pushforward bridge, and conserved photon-number integral |
| [`ScalingLaws.lean`](Papers/arxiv_2512_08295/ScalingLaws.lean) | Sec. 5, Table I, App. A–B, Table II | Matching bridge from App. A moments to self-similar solutions, exact Table I power-law scalings, $2\pi$-periodicity & discriminants, oscillation bounds & $k_\delta \to \infty$ asymptotics, transform-limited factorization, $A_d$ monotonicity/asymptotics, and Table II Suite B/C parameter verifications |

## Equation Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| ,  (`(1)`–`(2)`) | `plasmaDispersion`, `photonHamiltonian1D`, `photonHamiltonian3D`, `underdenseHamiltonian1D`, `underdenseHamiltonian3D` | `KineticTheory` |
| , ,  (`(3)`–`(5)`) | `IsRayTrajectory1D`, `IsRayTrajectory3D`, `hamiltonian_flow_div_free1D`, `hamiltonian_flow_div_free3D`, `geomOpticsParam`, `IsVlasovSolution1D`, `IsVlasovSolution3D`, `vlasov1D_iff_const_along_characteristic`, `vlasov3D_iff_const_along_characteristic` | `KineticTheory` |
| , , ,  (`(6)`–`(9)`) | `wignerDist1D`, `wignerDist3D`, `photonDensity1D`, `photonDensity3D`, `pulseEnvelopeSq1D_eq_normSq`, `pulseSpectrumSq1D_eq_normSq_fourier`, `pulseEnvelopeSq3D_eq_normSq`, `pulseSpectrumSq3D_eq_normSq_fourier`, `totalPulseEnergy1D`, `totalPulseEnergy3D` | `KineticTheory` |
| ,  (`(10)`–`(11)`) | `IsComovingRay1D`, `comovingRay1D_of_underdense_ray`, `IsWakePhaseMatched`, `maxWakeLorentzFactor` | `KineticTheory` |
| – (`(12)`–`(15)`) | `IsLinearizedWakeRayZGeneral`, `linearizedWakeRayZ_of_comoving`, `IsLinearizedWakeRayZ`, `linWakeRayZ_to_kdelta_consistent`, `linWakeRayZ_to_kdelta_of_phasematching`, `linWakeRayZ_phasematching_counterexample`, `IsLinearizedWakeRayKDelta`, `IsLinearizedWakeRayTheta`, `linWakeRay_kdelta_iff_theta` | `LinearTrajectories` |
| , ,  (`(16)`–`(17)`) | `linDeltaXi`, `linDeltaK`, `phaseOffset`, `amplitudeSq`, `initialPhase`, `linFlowMap`, `linInvFlowMap`, `linFlowLinearEquiv`, `linFlowMap_measurePreserving`, `tendsto_linDeltaXi_atTop`, `tendsto_linDeltaK_div_atTop` | `LinearTrajectories` |
| ,  (`(18)`–`(19)`) | `chirpedGaussianField1D`, `fwhmDuration`, `initialPhotonDensity`, `photonDensity1D_chirpedGaussianField1D`, `linPhotonDensity`, `linPhotonDensity_eq_initial_comp_invFlow`, `linPhotonDensity_printed_eq19_counterexample` | `PhaseSpaceMoments` |
| , – (`(29)`–`(32)`) | `momentCoeffC1`–`momentCoeffC5`, `linVarianceXi`, `linVarianceK`, `linCovarianceXiK`, `linChirpCoeff`, `linGeneralizedVariance_eq`, `phaseSpaceExpectation2D`, `phaseSpaceExpectation2D_one`, `phaseSpaceExpectation2D_xi`, `phaseSpaceExpectation2D_k`, `phaseSpaceExpectation2D_xi_sq`, `phaseSpaceExpectation2D_k_sq`, `phaseSpaceExpectation2D_xi_mul_k` | `PhaseSpaceMoments` |
| , , , energy $U$ | `linPulseEnvelopeNormSq`, `linPulseSpectrumNormSq`, `pulseEnvelopeSq1D_linPhotonDensity_eq`, `pulseSpectrumSq1D_linPhotonDensity_eq`, `totalPulseEnergy1D_linPhotonDensity` | `PhaseSpaceMarginals` |
| – (`(21)`–`(28)`) | `scaledChi1`, `scaledChi2`, `IsScaledWakeRayTheta`, `chiTraj1`, `chiTraj2`, `courantSnyderForm`, `photonEmittance`, `ellipse_area`, `ellipse_eccentricity_formula`, `hasDerivAt_arctan_div_eq_scaledAngularVelocity`, `hasDerivAt_arctan_cochart_eq_scaledAngularVelocity`, `selfSimilarTau`, `selfSimilarChirp`, `pulseMatching_moments`, `pulseMatching_unique`, `selfSimilarDensity`, `selfSimilarDensityPullback`, `selfSimilarDensity_eq_jacobian_mul_pullback`, `selfSimilarDensity_prefactor_eq_gaussian_normalization`, `selfSimilarDensity_integral`, `integral_selfSimilarDensity_mul_eq_physical` | `SelfSimilar` |
| Sec. 5, , App. A bounds,  | `linVarianceXi_matched`, `linVarianceK_matched`, `linCovarianceXiK_matched`, `linChirpCoeff_matched`, `linPhotonDensity_matched`, `integral_linPhotonDensity_matched_mul`, `tableI_selfSimilar_scaling_laws`, `momentCoeffC1_sq_sub_C2_C3`, `momentCoeffC1_sq_sub_C4_C5`, `linVarianceXi_oscillates_about_selfSimilar`, `linVarianceK_oscillates_about_selfSimilar`, `tendsto_linVarianceXi_atTop`, `tendsto_linVarianceK_atTop`, `transformLimited_of_linCovarianceXiK_eq_zero`, `linVarianceXi_zeroChirp_strictAntiOn_Ad`, `linVarianceK_zeroChirp_strictMonoOn_Ad`, `suiteB_parameters`, `suiteC_selfSimilar_parameters` | `ScalingLaws` |

## Verification

Verified on clean HEAD with:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2512_08295'`

## Formalization Notes

This section records two typographical formula discrepancies identified during formalization of Neil Beri et al., *Photon Phase-Space Dynamics in a Plasma Wakefield Accelerator* (`arXiv:2512.08295v1`), together with Lean 4 counterexamples under all standing assumptions and verified repaired statements in `Papers/arxiv_2512_08295/`.

### 1. Eq. `(11b)` (, `main.tex:149`)

- **Printed statement**:
  $$\frac{dk_\delta}{dz} = A_d \frac{n_\delta^{3/2}}{2 k_\delta}$$
  (`Papers.arxiv_2512_08295.IsWakePhaseMatched` in `KineticTheory.lean`).
- **Discrepancy**: In Section 2.2.1 (`main.tex:172–194`), the linearized ray equations Eqs. `(12)`–`(13)` have right-hand sides proportional to $n_\delta(z)^1$, and the prose (`main.tex:194`) states: *"Note that all terms on the right-hand sides of Eqs. (12) are proportional to $n_\delta(z)$ ... However, since the right-hand side of Eqs. (11b) is also proportional to $n_\delta$, the equations of motion can be reparameterized using the central wave number $k_\delta$ as the new independent variable"* to obtain Eq. `(14)` (, `main.tex:198–199`). Dividing Eqs. `(12)`–`(13)` directly by the printed Eq. `(11b)` with $n_\delta^{3/2}$ instead leaves an extra factor $n_\delta(z)^{-1/2}$ on every right-hand side term (`linWakeRayZ_to_kdelta_of_phasematching`).
- **Counterexample (`LinearTrajectories.lean`)**:
  - `Papers.arxiv_2512_08295.linWakeRayZ_phasematching_counterexample` constructs an open interval $s = (-\varepsilon, \varepsilon)$ around $z = 0$ with $A_d = 24$, $k_\delta(z) = e^{3z/2}$, $n_\delta(z) = \frac{1}{4} e^{2z}$, $\xi_\delta(z) = \frac{1}{8} e^{-z}$, and a genuine ODE solution $(\Delta\xi, \Delta k)$ satisfying every condition of `IsWakePhaseMatched` and `IsLinearizedWakeRayZ` under $A_d > 0$, $k_\delta > 0$, $n_\delta > 0$, yet $\frac{d\Delta\xi}{dk_\delta}\big|_{z=0} = 2 \neq 1$.
- **Repair (`LinearTrajectories.lean`)**:
  - Under the intended rate $\frac{dk_\delta}{dz} = A_d \frac{n_\delta}{2 k_\delta}$ (consistent with Eq. `(10b)` and Eq. `(13)`), `Papers.arxiv_2512_08295.linWakeRayZ_to_kdelta_consistent` derives Eq. `(14)` identically, and all subsequent Sections 2.2.1, 2.2.2, 4, 5, and Appendix A results hold unconditionally.

### 2. Eq. `(19)` (, `main.tex:249`)

- **Printed statement**:
  $$N(\Delta\xi, \Delta k, k_\delta) = \frac{\sqrt{\pi}|E_0|^2 \tau}{4\hbar k_{\delta 0}} \exp\left[-\frac{\Delta\xi^2}{2\langle\Delta\xi^2\rangle}\right] \exp\left[-\frac{(\Delta k - b\Delta\xi)^2}{2\langle\Delta k^2\rangle}\right].$$
- **Discrepancy**: For a bivariate Gaussian distribution with covariance determinant $|\Sigma| = \langle\Delta\xi^2\rangle\langle\Delta k^2\rangle - \langle\Delta\xi\Delta k\rangle^2 = 1/4$ and regression slope $b = \langle\Delta\xi\Delta k\rangle / \langle\Delta\xi^2\rangle$, factoring the quadratic form in $(\Delta\xi, \Delta k)$ requires the *conditional* variance $\sigma_{k\mid\xi}^2 = \langle\Delta k^2\rangle - b^2 \langle\Delta\xi^2\rangle = 1 / (4\langle\Delta\xi^2\rangle)$ in the second exponential denominator, i.e. $2(\langle\Delta k^2\rangle - b^2 \langle\Delta\xi^2\rangle) = 1 / (2\langle\Delta\xi^2\rangle)$ instead of the marginal variance $2\langle\Delta k^2\rangle$. Using $2\langle\Delta k^2\rangle$ contradicts Eq. `(18)` (, `main.tex:241`) already at $k_\delta = k_{\delta 0}$ whenever $b_0 \neq 0$, as well as Eq. `(20)` (, `main.tex:261–262`) and Eqs. `(30)`–`(32)`.
- **Counterexample (`PhaseSpaceMoments.lean`)**:
  - `Papers.arxiv_2512_08295.linPhotonDensity_printed_eq19_counterexample` proves at $A_d = 1$, $k_{\delta 0} = 10$, $\tau = 1$, $b_0 = 1$, $\Delta\xi = 1$, $\Delta k = 2$ (at $k_\delta = k_{\delta 0}$) that $2\langle\Delta k^2\rangle = 17/4 \neq 4 = 2(\langle\Delta k^2\rangle - b^2 \langle\Delta\xi^2\rangle)$ and the printed expression differs strictly from the exact Gaussian phase-space density $N_0$.
- **Repair (`PhaseSpaceMoments.lean`, `PhaseSpaceMarginals.lean`, `ScalingLaws.lean`)**:
  - `Papers.arxiv_2512_08295.linPhotonDensity` uses the exact conditional-variance denominator $2(\langle\Delta k^2\rangle - b^2 \langle\Delta\xi^2\rangle) = 1/(2\langle\Delta\xi^2\rangle)$, recovering `linPhotonDensity_eq_initial_comp_invFlow`, `linPhotonDensity_self`, exact Appendix A expectations (`phaseSpaceExpectation2D_*`), exact Eq. `(20)` marginals (`pulseEnvelopeSq1D_linPhotonDensity_eq`, `pulseSpectrumSq1D_linPhotonDensity_eq`), and exact energy scaling (`totalPulseEnergy1D_linPhotonDensity`).
