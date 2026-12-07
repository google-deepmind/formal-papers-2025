# Formalization of *Exact solutions of fluid equations on a sphere* (`arXiv:2505.03430v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Sun-Chul Kim and Habin Yim, *Exact solutions of fluid equations on a sphere* (`arXiv:2505.03430v1`), together with their formal counterexamples and sharp corrected statements in `Papers/arxiv_2505_03430/`.

### 1. Omitted `sin θ` Factor in Intermediate Streamfunction ODE (`Section 2`, `main.tex` line 146)

- **Source statement**: In Section 2 (`main.tex` line 146, `arXiv:2505.03430v1`), the intermediate divergence-form ODE for the zonal streamfunction `ψ(θ)` is written as
  $$\partial_\theta(\sin\theta\,\partial_\theta\psi) = -K_1 \ln\left(\tan\frac{\theta}{2}\right).$$
- **Note**: Expanding `\partial_\theta(\sin\theta\,\partial_\theta\psi) = \sin\theta\,\psi'' + \cos\theta\,\psi'` and dividing by `\sin\theta` gives `\psi'' + \cot\theta\,\psi' = -K_1(\sin\theta)^{-1}\ln(\tan(\theta/2))`, which disagrees with the paper's subsequent line (`main.tex` line 148: `\psi'' + \cot\theta\,\psi' = -K_1\ln(\tan(\theta/2))`) and integrated velocity formula (`main.tex` line 151). The right-hand side of line 146 omits the spherical area-element factor `\sin\theta`.
- **Formalized correction**: [`deriv_sin_mul_deriv_basicStreamfunction`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) proves the exact identity
  $$\partial_\theta\bigl(\sin\theta\,\partial_\theta\psi(\theta)\bigr) = -K_1\sin\theta\,\ln\left(\tan\frac{\theta}{2}\right) \qquad (\theta \in (0, \pi)),$$
  from which [`neg_colatLaplacian_basicStreamfunction`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) establishes `-\Delta_{S^2}\psi = K_1\ln(\tan(\theta/2))`.

### 2. Hemisphere Vorticity Integrals Equal `∓2π log 2` Rather Than `±log 2` (`Section 2`, `main.tex` lines 156–158)

- **Source statement**: In Section 2 (`main.tex` lines 156–158, `arXiv:2505.03430v1`), for the normalized basic vorticity `\omega(\theta) = \ln(\tan(\theta/2))` (`K_1 = 1, K_2 = 0`), the northern and southern hemisphere integrals are stated as
  $$\int_0^{2\pi}\int_0^{\pi/2} \omega\,d\theta\,d\varphi = -\int_0^{2\pi}\int_{\pi/2}^\pi \omega\,d\theta\,d\varphi = \ln 2.$$
- **Note**: On the northern hemisphere `\theta \in (0, \pi/2)`, `0 < \tan(\theta/2) < 1`, so `\omega(\theta) = \ln(\tan(\theta/2)) < 0` everywhere, whereas `\ln 2 > 0`. Integrating against the spherical area element `\sin\theta\,d\theta\,d\varphi` yields
  $$\int_0^{2\pi}\int_0^{\pi/2} \ln\left(\tan\frac{\theta}{2}\right)\sin\theta\,d\theta\,d\varphi = 2\pi \bigl[H(\theta)\bigr]_0^{\pi/2} = 2\pi(0 - \ln 2) = -2\pi\ln 2$$
  (and `+2\pi\ln 2` on the southern hemisphere `\theta \in (\pi/2, \pi)`), while the unweighted coordinate integral `\int_0^{2\pi}\int_0^{\pi/2}\omega(\theta)\,d\theta\,d\varphi` is strictly negative (`< 0 < \ln 2`).
- **Counterexamples and sharp values**:
  - [`northernHemisphere_surfaceIntegral_basicVorticity_ne_log_two`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) and [`northernHemisphere_coordIntegral_basicVorticity_ne_log_two`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) formally disprove equality with `\ln 2` for both the surface-weighted and unweighted integrals.
  - [`northernHemisphere_surfaceIntegral_basicVorticity`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) and [`southernHemisphere_surfaceIntegral_basicVorticity`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean) prove the exact hemisphere integrals `-2π log 2` and `+2π log 2`.

### 3. Omitted Exponent `2` in Mercator Conformal Scale Factor (`Section 3`, `main.tex` line 254)

- **Source statement**: In Section 3 (`main.tex` line 254, `arXiv:2505.03430v1`), under the Mercator substitution `\chi = \ln(\tan(\theta/2))` (`e^\chi = \tan(\theta/2)`), the colatitude sine is written as
  $$\sin\theta = \frac{2e^\chi}{1 + e^\chi}.$$
- **Note**: By the half-angle tangent identity, `\sin\theta = \frac{2\tan(\theta/2)}{1 + \tan^2(\theta/2)} = \frac{2e^\chi}{1 + e^{2\chi}} = (\cosh\chi)^{-1}`; the denominator on line 254 omits the exponent `2` on `e^\chi` (at `\chi = 0`, `\theta = \pi/2` gives `\sin(\pi/2) = 1`, whereas `2e^0/(1+e^0) = 1` accidentally agrees only at `\chi = 0`, and for `\chi = \ln 2` gives `4/5` rather than `4/3`).
- **Formalized correction**: [`sin_mercatorTheta_eq_exp`](Papers/arxiv_2505_03430/Setup.lean) and [`sin_mercatorTheta`](Papers/arxiv_2505_03430/Setup.lean) prove `\sin(\text{mercatorTheta }\chi) = 2 e^\chi / (1 + e^{2\chi}) = (\cosh\chi)^{-1}` for all `\chi \in \mathbb{R}`.

### 4. ODE Integration Error and Incorrect `sin² θ` Right-Hand Side in Section 3 (`Section 3`, `main.tex` lines 236, 301, 307)

- **Source statement**: In Section 3 (`arXiv:2505.03430v1`), two related identities appear:
  1. In Theorem 1 (`\psi = F(\omega)`), `\Phi(\omega) = -\omega / F''(\omega)` satisfies `(\Phi' / \Phi)' \Phi = 2` (`main.tex` lines 226–227), which line 236 integrates as `\Phi(\omega) = A e^{B\omega}`.
  2. In Theorem 2 (`\omega = G(\psi)`), with `J(\psi) = G(\psi)(G'(\psi))^3 / G''(\psi)`, applying the conformal Laplacian `\Delta_{\chi,\phi}` to `\log J(\psi) + 2\ln\sin\theta = 0` (`\sin\theta = (\cosh\chi)^{-1}`) is written on line 301 with `-\sin^2\theta` instead of `-2\sin^2\theta`, and on line 307 as
     $$-\frac{J'}{J}G + \left(\frac{J'}{J}\right)'\frac{G G'}{G''} = \sin^2\theta.$$
- **Note**:
  1. For `\Phi(\omega) = A e^{B\omega}` (`A \neq 0`), `\Phi' / \Phi = B` is constant, so `(\Phi' / \Phi)' \Phi = 0 \neq 2`; the positive `C^2` solutions of `(\Phi' / \Phi)' \Phi = 2` on an open interval are `\Phi(\omega) = \beta^{-2}\cosh^2(\beta(\omega - \omega_0))` (`\beta > 0`).
  2. Since `\Delta_{\chi,\phi}(\ln\sin\theta) = -\Delta_{\chi,\phi}(\ln\cosh\chi) = -\operatorname{sech}^2\chi = -\sin^2\theta`, differentiating `\ln J(\psi) + 2\ln\sin\theta` gives `-2\sin^2\theta`, and substituting `\Delta_{\chi,\phi}\psi = -\sin^2\theta\, G(\psi)` and `|\nabla_{\chi,\phi}\psi|^2 = \sin^2\theta\, (G G' / G'')` cancels the common factor `\sin^2\theta`, leaving the universal constant `2` (equivalently `(J'/J)' J = 2`) rather than `\sin^2\theta`.
- **Counterexamples and sharp identities**:
  - [`log_deriv_ode_exp_eq_zero`](Papers/arxiv_2505_03430/ConformalRigidity.lean) proves `(Φ' / Φ)'(s) * Φ(s) = 0 ≠ 2` for `Φ(s) = A e^{B s}` (`A ≠ 0`), while [`exists_cosh_sq_of_log_deriv_ode`](Papers/arxiv_2505_03430/ConformalRigidity.lean) classifies the positive `C²` solutions as `Φ(s) = β⁻² cosh²(β(s - ω₀))`.
  - [`conformal_log_laplacian_rhs_ne_sin_sq`](Papers/arxiv_2505_03430/MainTheorems.lean) proves `(Φ'/Φ)'(0)\,Φ(0) = 2 \neq 1/4 = \sin^2(\pi/6)` for `Φ(s) = \cosh^2 s`.
  - [`re_linear_of_harmonic_functional_relation_on_ball`](Papers/arxiv_2505_03430/ConformalRigidity.lean) proves the exact ODE `(Φ'/Φ)' * Φ = 2` and deduces the global linear rigidity `(W z).re = K₁ * z.re + K₂`.

## Source & Attribution

- **Title**: *Exact solutions of fluid equations on a sphere*
- **Author(s)**: Sun-Chul Kim, Habin Yim
- **Copyright**: Copyright © 2025 Sun-Chul Kim, Habin Yim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03430 (`arXiv:2505.03430v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Sun-Chul Kim and Habin Yim, *Exact solutions of fluid equations on a sphere* (`arXiv:2505.03430v1`, compiled from `main.tex`). All declarations live in `namespace Papers.arxiv_2505_03430` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib.Geometry.Sphere.ColatitudeChart` carriers.

## Module Structure

- [`Papers/arxiv_2505_03430.lean`](Papers/arxiv_2505_03430/): Root umbrella module re-exporting all five formalization files.
- [`Papers/arxiv_2505_03430/Setup.lean`](Papers/arxiv_2505_03430/Setup.lean): Spherical streamfunction velocity `u = ∇ψ × e_r`, incompressibility (`div u = 0`), curl-vorticity relation `(∇ × u) · e_r = -Δ_{S²} ψ`, convection Jacobian `J(ψ, ω)`, stationary Euler and Navier–Stokes vorticity-stream PDE predicates, the Stokes / Gauss zero-total-vorticity constraint `∬_{S²} ω dA = 0`, and the conformal Mercator coordinate transformation `χ = log(tan(θ / 2))`.
- [`Papers/arxiv_2505_03430/HarmonicConjugate.lean`](Papers/arxiv_2505_03430/HarmonicConjugate.lean): Explicit path-integral harmonic conjugate on `ℂ`, entire holomorphic lift of globally harmonic functions, and complex derivative / Euclidean gradient norm identities.
- [`Papers/arxiv_2505_03430/ConformalRigidity.lean`](Papers/arxiv_2505_03430/ConformalRigidity.lean): Nonlinear logarithmic-derivative ODE classification `(Φ' / Φ)' * Φ = 2`, real-slice holomorphic identity extension, global conformal-spherical rigidity `‖W'(z)‖² cosh²(Re z) = cosh²(Re W(z))` on `ℂ`, and local-to-global harmonic functional relation rigidity.
- [`Papers/arxiv_2505_03430/ZonalBasicSolution.lean`](Papers/arxiv_2505_03430/ZonalBasicSolution.lean): Section 2 zonal vorticity family `ω(θ) = K₁ log(tan(θ / 2)) + K₂`, ODE classification of `C²` zonal harmonic vorticities, Gauss constraint selection `K₂ = 0`, exact hemisphere vorticity integrals `∓2π log 2` (and disproof of the `= log 2` display formula), exact azimuthal velocity profile `u_φ`, zonal streamfunction `ψ`, pole continuity, equatorial reflection symmetry, and strict unimodality with maximum at `θ = π / 2`.
- [`Papers/arxiv_2505_03430/MainTheorems.lean`](Papers/arxiv_2505_03430/MainTheorems.lean): Liouville uniqueness for bounded global harmonic functions and spherical Poisson solutions, Section 3 classification theorems for functional relations `ψ = F(ω)` (`Theorem 1`) and `ω = G(ψ)` (`Theorem 2`), and disproof of the Section 3 `sin² θ` display formula.
- `## Formalization Notes`: Mathematical discrepancies identified in `arXiv:2505.03430v1` together with their formal counterexamples and sharp corrected statements.

## Source Correspondence

| Paper Location (`arXiv:2505.03430v1`) | Paper Statement / Construction | Lean Declaration (`Papers.arxiv_2505_03430.*`) | Module | Fidelity | Proof Status | Notes |
|---|---|---|---|---|---|---|
| Sec. 1, Eqs. (2)–(4) (`main.tex:88–112`) | Streamfunction velocity `u = ∇ψ × e_r`, incompressibility `div u = 0`, curl-vorticity `ω = -Δ_{S²} ψ`, stationary NS system | `streamVelocity`, `sphericalDiv_streamVelocity_eq_zero`, `normalVorticity_streamVelocity_eq_neg_colatLaplacian`, `IsStationaryNavierStokesVorticityStream` | `Setup.lean` | Faithful | Proved | Formulated on `Geometry.Sphere` colatitude/geographic charts |
| Sec. 1, Eq. (6) (`main.tex:120–125`) | Stokes / Gauss zero-total-vorticity constraint `∬_Σ ω dA = 0` | `colatSurfaceIntegral`, `colatSurfaceIntegral_normalVorticity_eq_zero_of_contDiff` | `Setup.lean` | Faithful | Proved | Proved via periodicity and fundamental theorem of calculus |
| Sec. 2 (`main.tex:135–143`) | Zonal vorticity ODE `dω/dθ = K₁ / sin θ`, general solution `ω(θ) = K₁ log(tan(θ / 2)) + K₂`, and Gauss selection `K₂ = 0` | `zonalVorticity`, `exists_zonalVorticity_of_colatLaplacian_eq_zero`, `colatSurfaceIntegral_zonalVorticity_eq_zero_iff`, `basicVorticity` | `ZonalBasicSolution.lean` | Faithful | Proved | Full two-sided `C²` ODE classification on `(0, π)` |
| Sec. 2 (`main.tex:146–151`) | Zonal streamfunction ODE `ψ'' + (cot θ) ψ' = -K₁ log(tan(θ / 2))` and azimuthal speed `u_φ` | `basicAzimuthalSpeed`, `basicAzimuthalSpeed_eq_integral`, `basicStreamfunction`, `neg_colatLaplacian_basicStreamfunction`, `isCommonEulerNavierStokesSolution_basic` | `ZonalBasicSolution.lean` | Faithful | Proved | Restores omitted `sin θ` factor in `main.tex:146` (see `## Formalization Notes`) |
| Sec. 2 (`main.tex:154–162`) | Pole limits `u_φ(0) = u_φ(π) = 0`, equatorial symmetry `u_φ(π - θ) = u_φ(θ)`, and strict maximum at `θ = π / 2` | `tendsto_basicAzimuthalSpeed_zero`, `tendsto_basicAzimuthalSpeed_pi`, `continuousOn_basicAzimuthalSpeed`, `basicAzimuthalSpeed_pi_sub`, `basicAzimuthalSpeed_pi_div_two`, `strictMonoOn_basicAzimuthalSpeed_Icc_zero_pi_div_two`, `strictAntiOn_basicAzimuthalSpeed_Icc_pi_div_two_pi`, `basicAzimuthalSpeed_lt_log_two_of_ne_pi_div_two` | `ZonalBasicSolution.lean` | Faithful | Proved | Also evaluates exact hemisphere vorticity integrals `∓2π log 2` (`## Formalization Notes`) |
| Sec. 3 (`main.tex:219–271`) | Simultaneous Euler & NS system (`J(ψ, ω) = 0`, `Δ_{S²} ω = 0`), Mercator coordinate `χ = log(tan(θ / 2))`, and conformal Laplacian reduction | `IsCommonEulerNavierStokesSolution`, `isCommonEulerNavierStokesSolution_iff_forall_viscosity`, `mercatorChi`, `mercatorTheta`, `mercatorEquiv`, `colatLaplacian_mercatorTheta_eq_cosh_sq_mul_laplacian`, `harmonicOnNhd_univ_mercatorPullback_iff` | `Setup.lean` | Faithful | Proved | Restores `e^{2χ}` denominator in `sin θ` (`main.tex:254`; see `## Formalization Notes`) |
| Sec. 3, Thm. 1 (`main.tex:231–233, 273–315`) | Functional relation `ψ = F(ω)` forces the unique zonal basic flow `ω = K₁ log(tan(θ / 2))`, `ψ = basicStreamfunction K₁ θ + C`, `u = (-K₁ u_φ) e_φ` | `exists_zonalVorticity_of_streamfunction_eq_comp_vorticity`, `exists_basicSolution_of_streamfunction_eq_comp_vorticity` | `MainTheorems.lean` | Faithful | Proved | Proved via holomorphic lift, conformal rigidity (`ConformalRigidity.lean`), Gauss constraint, and Liouville uniqueness |
| Sec. 3, Thm. 2 (`main.tex:235–237, 317–325`) | Inverse functional relation `ω = G(ψ)` (`G' ≠ 0`) forces the same unique zonal basic flow family | `exists_zonalVorticity_of_vorticity_eq_comp_streamfunction`, `exists_basicSolution_of_vorticity_eq_comp_streamfunction` | `MainTheorems.lean` | Faithful | Proved | Proved via local `C⁴` inverse function theorem reduction to Theorem 1 |

## Scope

- All results in `Papers/arxiv_2505_03430/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 3 assumes `C²` regularity of `(ψ, ω)` on `(0, π) × ℝ`, `C⁴` regularity of the functional profile `F` (or `G`), non-degeneracy of the gradient at a point `(θ₀, φ₀)` where `ω(θ₀, φ₀) ≠ 0` (and `G'(ψ(θ₀, φ₀)) ≠ 0` in Theorem 2), global boundedness of `ψ` on `(0, π) × ℝ` (ensuring regularity across the poles under Mercator pullback), and the Gauss zero-total-vorticity condition `colatSurfaceIntegral ω = 0`.
