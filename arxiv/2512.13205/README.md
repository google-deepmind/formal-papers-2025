# Scaling Laws for Stationary Navier-Stokes-Fourier Flows (`arXiv:2512.13205v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled source `NSF-scaling-submitted-arXiv.tex` (`arXiv:2512.13205v1`).

### 1. Typographical Exponent Sign in Appendix Reduced Velocity (`NSF-scaling-submitted-arXiv.tex`, line 204)

- **Source statement**: In the Appendix (`NSF-scaling-submitted-arXiv.tex`, line 204), reduced units are listed as:
  $$\rho^* = \rho \ell^d, \quad v^* = v \sqrt{\varepsilon / m}, \quad T^* = k_{\mathrm{B}} T / \varepsilon, \quad P^* = P \ell^d / \varepsilon, \quad \sigma^* = \sigma \ell^d / \varepsilon, \quad J^* = J \ell^d \sqrt{m} / \varepsilon^{3/2}.$$
- **Note**: Because $\varepsilon$ has dimensions of energy ($M L^2 T^{-2}$) and $m$ has dimensions of mass ($M$), $\sqrt{\varepsilon / m}$ has dimensions of velocity ($L T^{-1}$). Multiplying $v$ by $\sqrt{\varepsilon / m}$ gives $v^*$ dimensions of squared velocity ($L^2 T^{-2}$) rather than a dimensionless quantity, and violates the scaling invariance of the energy-balance identity $-\kappa^* \partial_{x^*} T^* = J^* + \sigma^* v^*$ where $J^* / \sigma^* = (J / \sigma) \sqrt{m / \varepsilon}$.
- **Formalization resolution**: In `Papers/arxiv_2512_13205/Defs.lean` (`ReducedUnits.velocity`) and `Papers/arxiv_2512_13205/ModelsAndUnits.lean` (`reducedUnits_kineticRatio_invariant`, `reducedUnits_integratedNSF_invariant`), reduced velocity is defined with the dimensionally consistent reciprocal factor:
  $$v^* = v \sqrt{m / \varepsilon},$$
  under which $v^*$ is dimensionless, $J^* / \sigma^* = (J / \sigma)\sqrt{m / \varepsilon}$, and $\omega^*(x) = \frac{1}{2}(v^*(x) + J^* / \sigma^*)^2 = (m / \varepsilon)\,\omega(x)$ preserves the stationary NSF equations identically. Conversely, `reducedUnits_printedVelocity_not_invariant` in `ModelsAndUnits.lean` exhibits an explicit stationary NSF solution for which substituting the printed formula $v \sqrt{\varepsilon / m}$ breaks the integrated heat-flux law.
- **Concrete verification**: Taking $\ell = 1$, $m = 1$, $\varepsilon = 4$, $k_{\mathrm{B}} = 1$, $v = 2$, $J = 2$, and $\sigma = 1$ gives $J^* = 2 \cdot 1^d \cdot \sqrt{1} / 4^{3/2} = 1 / 4$ and $\sigma^* = 1 \cdot 1^d / 4 = 1 / 4$, hence $J^* / \sigma^* = 1$, which matches $(J / \sigma)\sqrt{m / \varepsilon} = 2 \cdot \sqrt{1 / 4} = 1$ only when $v^* = v \sqrt{m / \varepsilon} = 2 \cdot (1 / 2) = 1$, whereas $v \sqrt{\varepsilon / m} = 4$ mismatches $J^* / \sigma^*$ by a factor of $\varepsilon / m = 4$.

### 2. Appendix Spatial Coordinate and Transport-Coefficient Reduced Units (`NSF-scaling-submitted-arXiv.tex`, line 204)

- **Source statement**: Line 204 lists $\rho^* = \rho \ell^d$, $T^* = k_{\mathrm{B}} T / \varepsilon$, $P^* = P \ell^d / \varepsilon$, $\sigma^* = \sigma \ell^d / \varepsilon$, and $J^* = J \ell^d \sqrt{m} / \varepsilon^{3/2}$ (citing standard Lennard-Jones reduced units), without writing explicit formulas for $x^*$, $\eta^*$, or $\kappa^*$.
- **Formalization convention**: `ReducedUnits.position` rescales the spatial coordinate as $x^* = x / \ell$ (so $\partial_{x^*} = \ell \partial_x$), and `ReducedUnits.viscosity` and `ReducedUnits.conductivity` use the standard dimensionless $d$-dimensional Lennard-Jones transport prefactors $\eta^* = \eta \ell^{d-1} / \sqrt{m \varepsilon}$ and $\kappa^* = \kappa \ell^{d-1} \sqrt{m} / (k_{\mathrm{B}} \sqrt{\varepsilon})$, under which `reducedUnits_integratedNSF_invariant` establishes exact invariance of Eqs. (1)–(3) on the rescaled domain $I^* = \{x / \ell : x \in I\}$.

### 3. Regularity Domain & Sign-Branch Hypotheses in Spatial Scaling (`NSF-scaling-submitted-arXiv.tex`, lines 138–142 & 155)

- **Source statement**: Line 138 writes $\partial_x v = \pm (2 \omega)^{-1/2} \partial_x \omega$ and introduces $\mathcal{H}'_{P,\xi}(\omega) = (2 \omega)^{-1/2} \eta_P[\mathcal{R}_P(\omega + \xi)]$ (with a stray closing bracket in the separable analog ${\cal H}'_{\xi}(\omega/P)\equiv \left(2(\omega/P) \, \pi[{\cal R}(\omega/P+\xi)]]^{-1/2} \eta[{\cal R}(\omega/P+\xi)\right)$ on line 155).
- **Formalization resolution**: For $(2 \omega(x))^{-1/2}$ to be real-valued and for the sign $\pm$ in $v(x) + J / \sigma = \pm \sqrt{2 \omega(x)}$ to remain constant across the spatial domain, $\omega(x) > 0$ (equivalently $v(x) + J / \sigma \ne 0$, which under Eq. (3) and $\kappa > 0$ is equivalent to $\partial_x T(x) \ne 0$, i.e., absence of an interior temperature extremum) must hold on the convex subinterval $I_0 \subseteq I$. In `Papers/arxiv_2512_13205/SpatialScaling.lean` (`kineticField_spatial_scaling`) and `Papers/arxiv_2512_13205/SeparableFluids.lean` (`hardParticle_spatial_scaling`), this non-vanishing sign-branch condition `∀ x ∈ I₀, 0 < s * (v x + J / σ)` (`s ∈ {1, -1}`) and the invertibility of $\mathcal{G}_P$ and $\mathcal{H}_{P,\xi}$ (corresponding to footnotes 1 and 2 of the source) are stated explicitly as domain hypotheses, alongside sufficient monotonicity criteria (`isobaricPrimitive_strictMonoOn_of_pos_neg`, `spatialPrimitive_strictMonoOn_of_visc_pos`).

## Source & Attribution

- **Title**: *Scaling laws for stationary Navier-Stokes-Fourier flows and the unreasonable effectiveness of hydrodynamics at the molecular level*
- **Author(s)**: P. I. Hurtado, J. J. del Pozo, P. L. Garrido
- **Copyright**: Copyright © 2025 P. I. Hurtado, J. J. del Pozo, P. L. Garrido (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13205 (`arXiv:2512.13205v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, ODE reductions, scaling laws, and physical specializations in the compiled LaTeX source `NSF-scaling-submitted-arXiv.tex` (`arXiv:2512.13205v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical molecular-dynamics simulation measurements and numerical curve-collapse plots (`Figs. 1–4`) are outside the scope of deductive theorem proving, while the analytical Appendix formulas (particle diameter volume fraction, full $C^1$ regularity on $(0, \infty)$ of the truncated and linearly-shifted 6-12 Lennard-Jones potential, and reduced-unit scaling invariance) and a concrete non-degenerate compressible Couette-Fourier flow solution are fully formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2512_13205/Defs.lean` | Divergence-form and integrated stationary uniaxial NSF systems, kinetic field `ω(x)`, isobaric and spatial primitives, master curves and surfaces, separability predicates, and Appendix definitions |
| `Papers/arxiv_2512_13205/FirstIntegrals.lean` | First integration of stationary uniaxial NSF equations (Eqs. (1)–(3)), converse differentiation, `σ ≠ 0 ↔ v₀ ≠ v₁`, velocity monotonicity, and sign-branch constancy |
| `Papers/arxiv_2512_13205/KineticScaling.lean` | Velocity-variable ODE (Eq. (4)), kinetic master-curve scaling laws `ρ(x) = ℛ_P(ω(x) + ξ)` and `T(x) = 𝒯_P(ω(x) + ξ)` (Eq. (5)), and monotonicity/invertibility criteria |
| `Papers/arxiv_2512_13205/SpatialScaling.lean` | Spatial scaling law `ω(x) = 𝒲_{P,ξ}(±σ * x + ζ)` (Eq. (6)) and inherited biparametric master-surface scaling laws for `ρ(x)` and `T(x)` (Eq. (7)) |
| `Papers/arxiv_2512_13205/SeparableFluids.lean` | Density-temperature separable hard-particle scaling (Eq. (8)) and `d`-dimensional inverse-power-law (`V(r) ∝ r^{-n}`) generalization |
| `Papers/arxiv_2512_13205/ModelsAndUnits.lean` | Explicit non-degenerate compressible Couette-Fourier flow instantiation, Appendix ball-packing diameter identity, `C^1` truncated linearly-shifted Lennard-Jones potential, and reduced-unit invariance |

## Key Formalized Results

| Source Reference (`arXiv:2512.13205v1`) | Lean Declaration (`Papers.arxiv_2512_13205`) |
|:--- |:--- |
| Stationary NSF first integrals, Eqs. (1)–(3) (lines 120–125) | `stationaryNSFSystem_implies_integrated`, `integrated_implies_stationaryNSFSystem` |
| Shear-stress non-vanishing `σ ≠ 0 ↔ v₀ ≠ v₁` & velocity monotonicity (line 126) | `shearStress_ne_zero_iff_boundaryVelocity_ne`, `velocity_strictMonoOn_of_shearStress_pos`, `velocity_strictAntiOn_of_shearStress_neg` |
| Velocity-variable reduction ODE, Eq. (4) (lines 127–130) | `hasDerivAt_isobaricPrimitive_comp_rho`, `hasDerivAt_isobaricPrimitive_wrt_velocity` |
| Kinetic master-curve scaling `ρ(x) = ℛ_P(ω(x) + ξ)`, `T(x) = 𝒯_P(ω(x) + ξ)`, Eq. (5) (lines 131–137) | `isobaricPrimitive_eq_kineticField_add_shift`, `density_temperature_kinetic_scaling`, `isobaricPrimitive_strictMonoOn_of_pos_neg` |
| Spatial scaling `ω(x) = 𝒲_{P,ξ}(±σ x + ζ)`, Eq. (6) (lines 138–142) | `hasDerivAt_spatialPrimitive_comp_kineticField`, `kineticField_spatial_scaling`, `spatialPrimitive_strictMonoOn_of_visc_pos` |
| Spatial master surfaces `ℛ̄_P, 𝒯̄_P`, Eq. (7) (lines 143–148) | `density_temperature_spatial_scaling`, `density_temperature_spatial_scaling_at` |
| Hard-particle separable scaling, Eq. (8) (lines 150–155) | `hardParticle_isobaricTransport_and_primitive`, `hardParticle_kinetic_scaling`, `hardParticle_spatial_scaling` |
| Inverse-power-law (`V(r) ∝ r^{-n}`) scaling (line 155) | `ipl_isobaric_scaling`, `ipl_isobaric_transport_scaling`, `ipl_isobaric_tendsto_hardParticle` |
| Non-degenerate stationary NSF flow witness | `couetteFourierModel_integratedNSF`, `couetteFourierModel_stationaryNSF`, `couetteFourierModel_kinetic_and_spatial_scaling` |
| Appendix particle diameter, $C^1$ shifted LJ potential, and reduced units (lines 202–204) | `hardParticleDiameter_volumeFraction`, `truncatedShiftedLJ_continuousOn`, `truncatedShiftedLJDeriv_continuousOn`, `truncatedShiftedLJ_contDiffOn_one`, `reducedUnits_kineticRatio_invariant`, `reducedUnits_integratedNSF_invariant`, `reducedUnits_printedVelocity_not_invariant` |

See `## Formalization Notes` for minor notation and regularity domain notes on `arXiv:2512.13205v1`.
