# Antiferromagnetic Domain Walls Under Spin-Orbit Torque (`arXiv:2509.22241v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Theodorou and S. Komineas, *Antiferromagnetic domain walls under
spin-orbit torque* (`arXiv:2509.22241v2`), constructed under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom imports.

## Source & Attribution

- **Title**: *Antiferromagnetic domain walls under spin-orbit torque*
- **Author(s)**: George Theodorou, Stavros Komineas
- **Copyright**: Copyright © 2026 George Theodorou, Stavros Komineas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22241 (`arXiv:2509.22241v2`); arXiv cond-mat.mtrl-sci (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, discrete-to-continuum scaling laws, spherical PDE reductions, DM
invariance and sign-flip symmetries, exact static, precessing, low-current perturbative,
high-current critical, and oscillatory domain-wall results from
`DWcurrent.tex` (`arXiv:2509.22241v2`), as well as the antipodal
semicircle equivalence shown in Figure 2, are proved unconditionally
under **standard Lean axioms**. Two formula omissions in the v2 text are documented
with formal counterexamples and repairs under [Formalization Notes](#formalization-notes). The
paper's finite-difference numerical lattice simulations (`12,000`-site mesh spanning
`x ∈ [-300, 300]`) and empirical numerical plots (Figures 1 and 3–7) are outside the scope of
deductive theorem proving.

## Formalization Notes

1. **Lorentz-profile virial relation (`DWcurrent.tex:413-414`, `arXiv:2509.22241v2`)**: Inserting
   the Lorentz-contracted profile `Θ(ξ) = Θ₀(ξ / √(1 - v²))` into the virial identity (Eq. (12),
   `v ∫ (Θ')² dξ = β π / α`) yields `∫ (Θ')² dξ = 2 / √(1 - v²)` and hence
   `v / √(1 - v²) = π β / (2α)` and `v = (π β / (2α)) / √(1 + (π β / (2α))²)`. The printed
   display at `DWcurrent.tex:413-414` omits the factor of `π`, writing `v / √(1 - v²) = β / (2α)`.
   Formalized in [`PerturbativeOrder3.lean`](Papers/arxiv_2509_22241/PerturbativeOrder3.lean) via
   `lorentz_virial_velocity_iff`, `lorentz_virial_velocity_eq_iff`, the explicit counterexample
   `erratum_lorentz_virial_missing_pi_counterexample` (`α = 1, β = 1/2`), and the `O(β³ / α³)`
   Taylor comparison `lorentz_velocity_expansion_order3` /
   `iteratedDeriv_three_lorentz_velocity_zero` confirming the absence of an `O(β³ / α)` term
   (`DWcurrent.tex:416`).
2. **Third-order solvability integral (`DWcurrent.tex:804`, Appendix A, Eq. (A6), `arXiv:2509.22241v2`)**:
   In `g₃ = g₃,rest - α v₃ Θ₀'`, substituting `Θ₀'(ξ) = -sech(ξ)` into the solvability condition
   `∫ g₃(ξ) sech(ξ) dξ = 0` yields `∫ g₃,rest sech + 2 α v₃ = 0`, so
   `v₃ = -(1 / (2α)) ∫ g₃,rest(ξ) sech(ξ) dξ`. The printed expression in Eq. (A6)
   (`DWcurrent.tex:804`) omits the leading minus sign. Formalized in
   [`PerturbativeOrder3.lean`](Papers/arxiv_2509_22241/PerturbativeOrder3.lean) via `integral_g3_mul_homSol1_eq_zero_iff`,
   `v3_pert_param_split`, `v3Virial_eq_v3_pert`, and `erratum_eqv3_sign_disproof` (witnessing an
   explicit `α > 0` where the unsigned expression fails the solvability integral `∫ g₃ sech = 0`
   and differs from both the true value and `v3Virial α`).

## Module Structure

- [`Papers.arxiv_2509_22241`](Papers/arxiv_2509_22241/): root module exporting all nine paper
  modules.
- [`Defs.lean`](Papers/arxiv_2509_22241/Defs.lean) (**Section 2**): Euclidean `ℝ³` carrier (`Vec3`), discrete spin-chain
  Hamiltonian (`discreteEnergy`) and variational derivative (`hasDerivAt_discreteEnergy_single_site`),
  discrete LLG-SOT dynamics (`IsDiscreteLLGSOT`) and spin-length conservation, continuum scaling laws
  (`epsilonParam`, `physicalPosition`, `scaledTime`, `scaledDM`, `scaledAlpha`, `scaledBeta`,
  `continuumVelocity`, `physicalVelocity`), nonlinear `σ`-model PDE (`IsContinuumSigmaModelSOT`),
  and tetramer/total magnetization (`tetramerMagnetization`, `totalMagnetization`).
- [`SphericalAndHyperbolic.lean`](Papers/arxiv_2509_22241/SphericalAndHyperbolic.lean) (**Sections 2–5 shared core**):
  spherical Néel parametrization (`neelSpherical`, `eTheta`, `ePhi`), `C²` `HasDerivAt` chain rules,
  unified spherical PDE equivalences for general `(β₂ e₂ + β₃ e₃)` polarization and interfacial DM
  coupling (`isContinuumSigmaModelSOT_dm_e2_phi_zero_iff`), Gudermannian domain-wall calculus
  (`dwTheta`), literal-`deriv` static domain-wall solution (`isContinuumSigmaModelSOT_static_dwTheta_deriv`),
  definite `sech`/`tanh` integrals, and arbitrary-`D` discrete Néel chain non-vacuity
  (`nonvacuity_isDiscreteLLGSOT`).
- [`Precession.lean`](Papers/arxiv_2509_22241/Precession.lean) (**Section 4: Precessional dynamics**): separated precessional
  PDE, transient exponential decay (`precessionPhi`) to `ω = β/α` (Eq. (23)),
  precessing domain-wall width `precessingWallWidth` (`ω² < 1 ↔ |β/α| < 1`), exact
  full-PDE precessing solution (`isContinuumSigmaModelSOT_precessingNeel`), DM-symmetry and
  Lorentz-boost breaking, perpendicular, left half-line (`leftHalfMagnetization_precessingNeel_complex`),
  and right half-line magnetization, and `ω → 1⁻` divergence.
- [`PropagatingLowCurrent.lean`](Papers/arxiv_2509_22241/PropagatingLowCurrent.lean) (**Section 3, Section 3.1 & Appendix A**):
  tilted polarized equilibria (`tiltedPolarAngle`, `isContinuumSigmaModelSOT_traveling_steady_cases`,
  `cos_two_tiltedPolarAngle_pos_and_equatorial_neg`), planar traveling-wave ODE and DM invariance
  (`isContinuumSigmaModelSOT_dm_traveling_e2_phi_zero_iff`), antipodal wall equivalence
  (`antipodal_add_pi_traveling_e2_phi_zero`), total magnetization `ℳ₂` and sub-unity velocity bound
  (`abs_totalMagnetization_traveling_phi_zero_one_lt`), virial identity (`Eq. (12)`,
  `virial_identity_traveling_wall`), `O(β)` perturbation ODE (`HasDerivAt` at `β = 0`),
  variation-of-constants solution (`theta1`) via `PaperLib.Analysis.ODE.Wronskian`, solvability
  condition (`v₁ = π / (2α)`), boundedness equivalence (`bddRange_theta1_iff`), asymptotic matching
  (`tendsto_perturbative_wall_atBot_and_atTop`), and breakdown of definite parity
  (`perturbative_wall_lacks_definite_parity`).
- [`PropagatingHighCurrent.lean`](Papers/arxiv_2509_22241/PropagatingHighCurrent.lean) (**Section 3.2: High currents**):
  critical speed `v = 1` ODE (`Eq. (19)`), no-go theorem forbidding `Θ_P ↔ π + Θ_P` domain walls
  for `0 ≤ β < 1/2` (arbitrary DM coupling `lam`, `no_continuum_sigma_model_dm_traveling_wall_at_speed_one_deriv`),
  power-law critical wall at `β = 1/2` (`Eq. (20)`, `powerLawWall`,
  `isContinuumSigmaModelSOT_dm_powerLawWall_deriv`, non-vacuity) with `1/|ξ|` tail decay and both
  width evaluations (`|1 / Θ'| = α` at the inflection center `Θ = 3π/4` in
  `inv_deriv_powerLawWall_inflection` / `inv_abs_deriv_powerLawWall_inflection`, and `|1 / Θ'| = 2α`
  at `Θ = π/2` in `inv_deriv_powerLawWall_center` / `inv_abs_deriv_powerLawWall_center`,
  `DWcurrent.tex:475, 484, 494-495`), Lorentz-invariant width comparison, and linearized
  characteristic tail decay rates as `β → (1/2)⁻`.
- [`PerturbativeBounds.lean`](Papers/arxiv_2509_22241/PerturbativeBounds.lean) (**Section 3.1 & Appendix A**): canonical
  profiles `theta0Canon` and `theta1Canon`, exponential decay bounds (`theta1Canon_exp_bounds`),
  integrability of `Θ₁'`, `Θ₁'²`, `Θ₁''`, and orthogonality `∫ Θ₀' Θ₁' dξ = 0`
  (`integral_deriv_theta0Canon_mul_deriv_theta1Canon`).
- [`PerturbativeOrder2.lean`](Papers/arxiv_2509_22241/PerturbativeOrder2.lean) (**Appendix A, `O(β²)`**): closed-form
  `1 / α²` component `phiA`, `O(β²)` perturbation ODE, solvability `v₂ = 0`, global `C²` odd
  decaying solution `theta2`, exponential bounds, and integrability of `Θ₂'`.
- [`PerturbativeOrder3.lean`](Papers/arxiv_2509_22241/PerturbativeOrder3.lean) (**Section 3.1 & Appendix A, `O(β³)`**):
  `O(β³)` perturbation ODE, `1 / α³` and `1 / α` parameter split (`v3_pert_param_split`,
  `A₁ = π³ / 16`), exact virial agreement (`v3Virial_eq_v3_pert`, `v3Virial_param_split`), Eq. (A6)
  sign repair (`erratum_eqv3_sign_disproof`), and Lorentz-profile virial velocity,
  missing-`π` counterexample (`erratum_lorentz_virial_missing_pi_counterexample`), and `O(β³ / α³)`
  Taylor comparison (`lorentz_velocity_expansion_order3`, `iteratedDeriv_three_lorentz_velocity_zero`).
- [`Oscillations.lean`](Papers/arxiv_2509_22241/Oscillations.lean) (**Section 5: Domain wall oscillations**): coupled
  `(β₂ e₂ + β₃ e₃)` PDE equivalence (`Eqs. (28a)–(28b)`) with arbitrary DM coupling `lam`
  (`isContinuumSigmaModelSOT_spherical_p2_p3_dm_iff`) and non-vacuity, unique cubic polarized root for
  both `1 / 27 < β₃²` and `β₂² < |β₃|` (`existsUnique_polarizedCubicRoot_of_sq_lt_abs`), antipodal
  pairing, two-flavor sign-flip symmetry (`β₂ ↦ -β₂`, `Φ ↦ Φ + π`), traveling-precessing no-go and
  reduced Eqs. `(28a)–(28b)` / `(31)` (`eq28a_traveling_precessing_iff`,
  `eq28b_residual_bound_of_precessionFreq`), rescaled virial velocity (`virial_identity_eq31`) and
  `O(ω²)` convergence to `oscillatingVelocity` (`Eq. (32)`), and periodic bounded
  `oscillatingPosition`.

## Dependencies

Beyond `Mathlib`, this formalization reuses:
- `TauCeti.Analysis.SpecialFunctions.Hyperbolic` (`Real.hasDerivAt_tanh`, `Real.hasDerivAt_inv_cosh`,
  hyperbolic asymptotics)
- `TauCeti.MeasureTheory.Integral.Exp.Decay` (`TauCeti.integrable_exp_neg_mul_abs`,
  `TauCeti.exp_neg_integrableOn_Ioi`)
- `PaperLib.Analysis.SpecialFunctions.Gudermannian` (`Real.gudermannian`,
  `Real.hasDerivAt_gudermannian`)
- `PaperLib.Analysis.ODE.Wronskian` (`TauCeti.scalarWronskian`, `TauCeti.scalarWronskian_apply`)
