# Formalization of *Plasma dynamics in thin domains* (`arXiv:2501.19171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a Lean 4 formalization of **Darryl D. Holm, Ruiao Hu, and Oliver D. Street**, *Plasma dynamics in thin domains* (`arXiv:2501.19171v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope

- **Included**: All compiled mathematical definitions, variational principles, Euler–Poincaré equations, Kelvin–Noether circulation theorems, Legendre transformations, Lie–Poisson Hamiltonian structures, Casimir invariants, and stochastic SALT/SFLT models from Sections 1–4 of `arXiv:2501.19171v1`.
- **Excluded**: Commented-out draft outlines in the TeX source (Hall shallow water MHD, Thermal Quasi-Magnetostrophy, TRSW Hall MHD) that do not appear in the compiled manuscript.
- **Adjusted formulations**: Two minor statement discrepancies in Proposition 2.1 (Coriolis sign in potential vorticity) and Proposition 3.1 (baroclinic and Lorentz sources in TRSW-MHD Casimirs) are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Preliminaries & Geometry | [`CartanVectorCalc.lean`](Papers/arxiv_2501_19171/CartanVectorCalc.lean) | Coordinate-free 2-manifold Cartan identities (`advect_lieDeriv_topForm_eq_zero`, `pathIntegral_lieDeriv_oneForm_eq_pathIntegral_interior_mextDeriv`, `integralTopForm_lieDeriv_topForm_eq_zero`) and 2D vector calculus (`vecAdvect_self_eq_curl2_perp_add_half_grad_normSq`, `div2_weighted_advection_preservation`). |
| Section 2.1 (`RSW-sec`) | [`RswMhdVariational.lean`](Papers/arxiv_2501_19171/RswMhdVariational.lean) | Non-dimensionalization (`rswDim_to_nondim_momentum`), RSW-MHD Lagrangian & Euler–Poincaré equations (`hasDerivAt_rswLagrangianDensity`, `rswEulerPoincare_eq_momentumResidual`), Kelvin–Noether theorem (`rsw_kelvinNoether_circulation`), and stream-function formulation (`weightedMagDiv_magFieldOfStream_eq_zero`, `rswStreamMomentum_eq_rswMomentum`, `stream_advection_implies_mag_advection`). |
| Section 2.2 (`Ham-RSW-MHD-sec`) | [`RswMhdHamiltonian.lean`](Papers/arxiv_2501_19171/RswMhdHamiltonian.lean) | Legendre transform (`rswLegendre_identity`), Lie–Poisson equations in `(m, B, η)` and `(m, ψ, η)` (`rswLiePoisson_eq_momentum`, `rswStreamLiePoisson_eq_momentum`), Jacobian congruence `J ∘ 𝒥_{LP} ∘ J^T = 𝒥_{PV}` (`jac_congruence_lp_to_pv`), Dellar `4 × 4` bracket (`pvBracketOp_eq_dellarPvBracketOp`), and Proposition 2.1 Casimir conservation (`rsw_pv_transport_eq`, `rsw_casimir_conservation_flux`). |
| Section 3 (`TRSW-MHD-sec`) | [`TrswMhd.lean`](Papers/arxiv_2501_19171/TrswMhd.lean) | TRSW-MHD momentum & buoyancy equations (`trswMomentumResidual_zero_stratification`), Euler–Poincaré principle (`hasDerivAt_trswLagrangianDensity`, `trswEulerPoincare_eq_momentumResidual`), Kelvin–Noether circulation (`trsw_kelvinNoether_circulation`), Legendre transform (`trswLegendre_identity`), baroclinic PV generation (`trsw_pv_transport_eq`), and Proposition 3.1 pure-advected Casimir conservation (`trsw_pure_advected_casimir_flux`). |
| Section 4 (`Stoch-RSW-MHD`) | [`StochasticRswMhd.lean`](Papers/arxiv_2501_19171/StochasticRswMhd.lean) | Fisk–Stratonovich discrete product/chain rules (`stratonovichDiscreteProductRule`), SALT RSW-MHD (`hasDerivAt_saltScaledHamDensity`, `salt_lie_deriv_velocity_identity`, `salt_weighted_mag_div_preservation`, `salt_kelvinNoether_noise_circulation`), and SFLT RSW-MHD (`sflt_coadjoint_force_identity`, `sflt_lorentz_force_identity`, `sflt_induced_mag_dynamics`, `sfltForcingOp_skew_divergence`). |
| Witnesses & Counterexamples | [`Counterexamples.lean`](Papers/arxiv_2501_19171/Counterexamples.lean) | Non-vacuous vortex-Alfvén RSW-MHD equilibrium (`rsw_intended_domain_equilibrium_witness`) and formal counterexamples for Proposition 2.1 (`counterexample_prop2_1_pv_sign`) and Proposition 3.1 (`counterexample_prop3_1_baroclinic_pv`). |

## Formalization Notes

The notes below record two mathematical statement discrepancies identified during formalization of **Darryl D. Holm, Ruiao Hu, and Oliver D. Street**, *Plasma dynamics in thin domains* (`arXiv:2501.19171v1`), together with compiling counterexamples and sharp amended statements, followed by a brief notational note on an intermediate variational-derivative alias.

---

### 1. Coriolis Sign in Potential Vorticity (`Proposition 2.1`, eq. `eq:qv def`, `arXiv:2501.19171v1`, line 545)

#### Statement in Source

Proposition 2.1 (`prop:RSWMHS casimirs`, eq. `eq:RSWMHD casimirs`) states that
$$C(q, \psi, \eta) = \int \bigl(\eta \phi(\psi) + \eta q \varphi(\psi)\bigr)\,d^2x$$
is a Casimir invariant of the RSW-MHD system, defining the potential vorticity in eq. `eq:qv def` (line 545) as
$$q = \frac{1}{\eta}\left(\nabla^\perp \cdot \mathbf{u} - \frac{f}{\mathrm{Ro}}\right).$$

#### Note

Under the paper's Coriolis force sign convention $+\frac{f}{\mathrm{Ro}}\mathbf{u}^\perp$ in the momentum equation (eq. `eqn:RSW-MHD-motion-VC`, line 239) and $\nabla^\perp \cdot \mathbf{R} = f$ (line 382), the canonical momentum density is $\mathbf{m} = \eta(\mathbf{u} + \mathrm{Ro}^{-1}\mathbf{R})$ (eq. `eqn:moment map`, line 463). Taking the 2D curl of the momentum equation yields
$$\partial_t(\nabla^\perp \cdot \mathbf{u} + f/\mathrm{Ro}) + \nabla \cdot \bigl((\nabla^\perp \cdot \mathbf{u} + f/\mathrm{Ro})\mathbf{u}\bigr) = \mu^{-2}\nabla \cdot \bigl((\nabla^\perp \cdot \mathbf{B})\mathbf{B}\bigr),$$
so the conserved potential vorticity is $q = \eta^{-1}(\nabla^\perp \cdot \mathbf{u} + f/\mathrm{Ro})$ (which agrees with the Jacobian entry $\eta^{-1}\partial_j(u_i + R_i/\mathrm{Ro}) - \eta^{-1}\partial_i(u_j + R_j/\mathrm{Ro})$ in the proof at line 584). With the printed minus sign $q_{\text{paper}} = \eta^{-1}(\nabla^\perp \cdot \mathbf{u} - f/\mathrm{Ro})$, one instead obtains
$$\partial_t(\eta q_{\text{paper}}) + \nabla \cdot (\eta q_{\text{paper}}\mathbf{u}) = \mu^{-2}\nabla \cdot \bigl((\nabla^\perp \cdot \mathbf{B})\mathbf{B}\bigr) - \frac{2f}{\mathrm{Ro}}\nabla \cdot \mathbf{u},$$
which fails to be conserved in compressible shallow-water flow ($\nabla \cdot \mathbf{u} \neq 0$, $f \neq 0$).

#### Counterexample and Adjusted formulation

- **Counterexample**: [`counterexample_prop2_1_pv_sign`](Papers/arxiv_2501_19171/Counterexamples.lean) constructs an explicit smooth solution of the RSW-MHD equations on $\mathbb{R}^2$ with $\eta = 1$, $\eta_t = -2$, $\mathbf{u}(x, y) = (x, y)$, $\mathbf{u}_t(x, y) = (-x + y, -y - x)$, $\mathbf{B} = 0$ ($\psi = 1$), $h = 0$, and $f = \mathrm{Ro} = \mathrm{Fr} = \mu = 1$, for which $\partial_t(\eta q_{\text{paper}}) + \nabla \cdot (\eta q_{\text{paper}}\mathbf{u}) = -4 \neq 0$, whereas $\partial_t(\eta q) + \nabla \cdot (\eta q \mathbf{u}) = 0$.
- **Formalized statement**: [`rsw_pv_transport_eq`](Papers/arxiv_2501_19171/RswMhdHamiltonian.lean) and [`rsw_casimir_conservation_flux`](Papers/arxiv_2501_19171/RswMhdHamiltonian.lean) establish exact local conservation of $C(q, \psi, \eta) = \int (\eta \phi_1(\psi) + \eta q \phi_2(\psi))\,d^2x$ for all smooth $\phi_1, \phi_2$ with $q = \eta^{-1}(\nabla^\perp \cdot \mathbf{u} + f/\mathrm{Ro})$.

---

### 2. Baroclinic and Lorentz Sources in TRSW-MHD Potential Vorticity (`Proposition 3.1`, `arXiv:2501.19171v1`, lines 777–785)

#### Statement in Source

Proposition 3.1 (`arXiv:2501.19171v1`, lines 777–785) states that the TRSW-MHD equations possess the Casimir invariants
$$C(q, \psi, \eta, b) = \int \Bigl(\eta\bigl(\phi(\psi) + \Phi(b)\bigr) + \eta q\bigl(\varphi(\psi) + \Gamma(b)\bigr)\Bigr)\,d^2x$$
for arbitrary smooth functions $\phi, \varphi, \Phi, \Gamma$.

#### Note

Taking the 2D curl of the TRSW-MHD momentum equation (eq. `eq:TRSWMHD-VC`, line 652) gives the potential vorticity transport equation
$$\partial_t(\eta q) + \nabla \cdot (\eta q \mathbf{u}) = \mu^{-2}\nabla \cdot \bigl((\nabla^\perp \cdot \mathbf{B})\mathbf{B}\bigr) + \frac{\mathfrak{s}}{2\mathrm{Fr}^2}\nabla^\perp(\eta - 2h) \cdot \nabla b.$$
Consequently:
1. The purely advected-scalar family $C_0(\psi, \eta, b) = \int \eta\bigl(\phi(\psi) + \Phi(b)\bigr)\,d^2x$ is unconditionally conserved.
2. For the potential-vorticity weighted family $\int \eta q \bigl(\varphi(\psi) + \Gamma(b)\bigr)\,d^2x$, multiplying the transport equation by $\varphi(\psi) + \Gamma(b)$ yields two non-vanishing source terms in general:
   - the baroclinic torque source $\frac{\mathfrak{s}}{2\mathrm{Fr}^2}\bigl(\varphi(\psi) + \Gamma(b)\bigr)\nabla^\perp(\eta - 2h) \cdot \nabla b$, which does not vanish when $\nabla^\perp(\eta - 2h) \cdot \nabla b \neq 0$ (even in unmagnetized TRSW when $\varphi \neq 0$);
   - the Lorentz cross-gradient source $-\mu^{-2}\Gamma'(b)(\nabla^\perp \cdot \mathbf{B})(\mathbf{B} \cdot \nabla b) = -\mu^{-2}\eta^{-1}\Gamma'(b)(\nabla^\perp \cdot \mathbf{B})(\nabla^\perp \psi \cdot \nabla b)$, which does not vanish unless $\psi$ and $b$ are functionally aligned ($\nabla^\perp \psi \cdot \nabla b = 0$) or $\mathbf{B} = 0$.

#### Counterexample and Adjusted formulation

- **Counterexample**: [`counterexample_prop3_1_baroclinic_pv`](Papers/arxiv_2501_19171/Counterexamples.lean) exhibits an exact smooth TRSW-MHD state with $\mathbf{u} = 0$, $\eta = 1$, $h(x, y) = -x$, $b(x, y) = y$, $\mathbf{B} = 0$, $\mathbf{u}_t(x, y) = (-(1 + y), -1/2)$, and $\mathfrak{s} = \mathrm{Fr} = \mathrm{Ro} = \mu = 1$, for which $\partial_t(\eta q) + \nabla \cdot (\eta q \mathbf{u}) = +1 \neq 0$.
- **Formalized statement**: [`trsw_pv_transport_eq`](Papers/arxiv_2501_19171/TrswMhd.lean) proves the exact TRSW-MHD potential vorticity balance with the baroclinic source $\frac{\mathfrak{s}}{2\mathrm{Fr}^2}\nabla^\perp(\eta - 2h) \cdot \nabla b$, and [`trsw_pure_advected_casimir_flux`](Papers/arxiv_2501_19171/TrswMhd.lean) proves unconditional conservation of $\int \eta\bigl(\phi_1(\psi) + \Phi(b)\bigr)\,d^2x$.

---

### Notational Note: Variational Derivative Alias (`eqn:RSW-MHD-vars`, `arXiv:2501.19171v1`, line 321)

In eq. `eqn:RSW-MHD-vars` (line 321), the intermediate definition alias $=:\,\frac{1}{\mu^2}B^\flat \otimes \eta\,d^2x$ omits the minus sign from $\frac{\delta\ell}{\delta B} = -\frac{1}{\mu^2}\mathbf{B}\cdot d\mathbf{x}\otimes\eta\,d^2x$ (and similarly in Section 3, line 688). Both the action integrand (eq. `eqn:RSW-MHD-action`) and the Euler–Poincaré derivation (eq. `eq:RSWMHD-coord-free-motion`, line 366) use the negative sign; accordingly, [`rswVarDerivB`](Papers/arxiv_2501_19171/RswMhdVariational.lean) and [`trswVarDerivB`](Papers/arxiv_2501_19171/TrswMhd.lean) record the exact variational derivative $-\frac{\eta}{\mu^2}\mathbf{B}$.

## Source & Attribution

- **Title**: *Plasma dynamics in thin domains*
- **Authors**: Darryl D. Holm, Ruiao Hu, Oliver D. Street
- **Source**: [https://arxiv.org/abs/2501.19171](https://arxiv.org/abs/2501.19171) (`arXiv:2501.19171v1`)
- **Copyright**: Copyright © 2025 Darryl D. Holm, Ruiao Hu, Oliver D. Street (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided "as-is" without warranties or conditions of any kind (CC BY 4.0 Section 5).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2501.19171/` and the accompanying `README.md` files are an AI-generated formalization adapted from `arXiv:2501.19171v1`.
- **Non-Endorsement Notice**: The original authors do not endorse this formalization.
