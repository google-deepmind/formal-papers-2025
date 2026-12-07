# Kinetic Theory and the Mechanics of Isothermal Gas Spheres (`arXiv:2511.08814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Kinetic Theory and the Mechanics of Isothermal Gas Spheres: Derivation
of the Classical Emden--Chandrasekhar Equation via the Vlasov--Poisson Formalism* by Steven D.
Miller (`arXiv:2511.08814v1`).

All definitions, lemmas, propositions, theorems, and corollaries from the compiled source
(`ISOTHERMALFINAL.tex`) are formalized inside
`namespace Papers.arxiv_2511_08814` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Three minor
repairable discrepancies in the source preprint are formalized with explicit counterexamples
and repaired theorems; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Kinetic Theory and the Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar Equation via the Vlasov--Poisson Formalism*
- **Author(s)**: Steven D Miller
- **Copyright**: Copyright © 2025 Steven D Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08814 (`arXiv:2511.08814v1`); arXiv astro-ph.GA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Sections | Contents |
|---|---|---|
| [`Papers/arxiv_2511_08814.lean`](Papers/arxiv_2511_08814/) | All | Root umbrella re-exporting all modules |
| [`Defs.lean`](Papers/arxiv_2511_08814/Defs.lean) | §3 (Defs 3.1–3.2) | Phase-space observables (`particleNumber`, `totalMass`, `spatialMassDensity`, `scalarPressure`, `internalEnergyDensity`, `meanKineticEnergy`, `gravitationalPotentialEnergy`), Boltzmann entropy, Massieu functional, Vlasov--Poisson predicates, and 3D Gaussian momentum integrals |
| [`EmdenChandrasekhar.lean`](Papers/arxiv_2511_08814/EmdenChandrasekhar.lean) | §§1.1–1.6, §2.1 | Classical derivation of the Poisson--Boltzmann and Emden--Chandrasekhar ODE, small-radius expansion, singular isothermal sphere ($r^{-2}$), mass divergence, Bonnor--Ebert cutoff, polytrope $n \to \infty$ limit, homology invariance, first-order reduction, and Schönberg--Chandrasekhar core mass fraction (+ eq. (2.21) counterexample & repair) |
| [`VlasovMaxwellBoltzmann.lean`](Papers/arxiv_2511_08814/VlasovMaxwellBoltzmann.lean) | §3 (Thm 3.4, Lem 3.5, Thm 3.6, Cor 3.7, Lem 3.8, §3.1, Thm 3.9) | Jeans theorem (trajectories, energy, and angular momentum integrals), stationary Maxwell--Boltzmann verification, Massieu entropy maximization (+ Thm 3.6 counterexamples & repair), $\beta = 1/(k_B T)$ identification, second variation & Cauchy--Schwarz reduction, and kinetic derivation of the Emden--Chandrasekhar ODE |
| [`HydrostaticAndVirial.lean`](Papers/arxiv_2511_08814/HydrostaticAndVirial.lean) | §4 (Thm 4.1), §§5.1–5.2 (Lems 5.1–5.2) | Ideal gas law and hydrostatic equilibrium $\nabla P + \rho\nabla\Phi = 0$, internal and gravitational potential energy decomposition, scalar virial theorem $2\langle K\rangle + U = 0$ via canonical Newtonian potential (`KineticTransport.newtonianPotential 3`), bounded-domain gauge-shift counterexamples, and harmonic-trap non-vacuity witness |
| [`UniformStarsAndThermodynamics.lean`](Papers/arxiv_2511_08814/UniformStarsAndThermodynamics.lean) | §5.3 (Thm 5.3, Lems 5.4–5.5), §6 | Uniform-density star impossibility for isothermal gas and existence for non-isothermal profiles in both Newtonian gravity and relativistic TOV (including the exact Schwarzschild interior solution), polytrope energy divergence as $\gamma \to 1^+$ and finite-ball cutoff regularization, negative specific heat $C_V = -\frac{3}{2} N k_B < 0$ (+ non-vacuity witness), and relativistic Maxwell--Jüttner isothermal spheres (Tolman law, angular integrals, pressure isotropy $P_r = P_t$, 3D-to-1D spherical reduction, enclosed mass ODE, and Newtonian weak-field limit of TOV) |

## Main Results Correspondence

- **Section 1 (Classical Emden--Chandrasekhar equation & properties)**:
  - `boltzmann_density_of_isothermal_hydrostatic`, `poissonBoltzmann_of_isothermal_hydrostatic`,
    `dimensionless_emdenChandrasekhar_of_radial_poissonBoltzmann`
  - `small_r_quadratic_ansatz`, `harmonic_radial_solution`, `singular_isothermal_sphere_solution`,
    `singular_isothermal_mass_diverges`
  - `bonnorEbert_boundary_potential`, `polytrope_isothermal_limit`,
    `emdenChandrasekhar_homology_invariance`, `emdenChandrasekhar_firstOrder_system`,
    `emdenChandrasekhar_homology_autonomous`
- **Section 2 (Schönberg--Chandrasekhar limit)**:
  - `schoenbergChandrasekhar_coreMass_eq`, `schoenbergChandrasekhar_matching_K`,
    `schoenbergChandrasekhar_envelopeMass_n3`, `schoenbergChandrasekhar_coreMassFraction_corrected`,
    `schoenbergChandrasekhar_eq_2_21_counterexample`,
    `schoenbergChandrasekhar_eq_2_21_ne_of_solution`
- **Section 3 (Vlasov--Poisson & Maxwell--Boltzmann equilibria)**:
  - Definitions 3.1–3.2: `IsAdmissibleDistribution`, `SatisfiesStationaryVlasov`,
    `SatisfiesPoisson`, `SatisfiesVlasovPoisson`
  - Theorem 3.4 (Jeans): `jeans_theorem_const_along_trajectories`, `jeans_theorem_iff_deriv_zero`,
    `jeans_theorem_comp_integrals`, `jeans_theorem_satisfiesStationaryVlasov_of_comp`,
    `singleParticleEnergy_isIntegralOfMotion`, `angularMomentum_isIntegralOfMotion`,
    `angularMomentumZ_isIntegralOfMotion`
  - Lemma 3.5: `maxwellBoltzmann_satisfiesStationaryVlasov`
  - Theorem 3.6: `massieu_eulerLagrange_iff_maxwellBoltzmann`,
    `massieu_global_max_at_maxwellBoltzmann`, `maxwellBoltzmann_stationary_and_maximizes_massieu`
    (with counterexamples `thm_3_6_eq_3_28_missing_mass_counterexample`,
    `thm_3_6_boundary_zero_counterexample`, `thm_3_6_multiplier_kB_counterexample`)
  - Corollary 3.7 & Lemma 3.8: `maxwellBoltzmann_meanKineticEnergy`, `beta_eq_inv_kB_T`,
    `poissonBoltzmann_of_maxwellBoltzmann`
  - Section 3.1 (Second variation): `secondDeriv_boltzmannIntegrand`,
    `secondVariation_density_cauchySchwarz`, `secondVariation_maxwellBoltzmann_cauchySchwarz`
  - Theorem 3.9: `emdenChandrasekhar_of_maxwellBoltzmann_poisson`
- **Section 4 (Hydrostatic equilibrium)**:
  - Theorem 4.1: `maxwellBoltzmann_idealGasLaw`, `hydrostaticEquilibrium_of_maxwellBoltzmann`
- **Section 5 (Total energy, virial theorem, uniform stars, thermodynamics)**:
  - Lemma 5.1: `internalEnergyDensity_eq_three_halves_scalarPressure`,
    `maxwellBoltzmann_internalEnergyDensity_eq`, `totalEnergy_eq_internal_add_potential`,
    `maxwellBoltzmann_energyDecomposition_and_hydrostatic`
  - Lemma 5.2: `virial_advection_term_eq`, `virial_force_term_eq`, `virial_intermediate_eq`,
    `virial_potential_identity_newtonian`, `virial_newtonian_field_energy_eq`,
    `scalar_virial_theorem`, `virial_newtonian_gauge_counterexample`,
    `virial_newtonian_gauge_counterexample_exists`, `virial_harmonic_nonvacuity_witness`
  - Theorem 5.3: `uniformDensity_newtonian_isothermal_impossible`,
    `uniformDensity_newtonian_nonisothermal_exists`, `uniformDensity_tov_isothermal_impossible`,
    `uniformDensity_tov_nonisothermal_exists`, `uniformDensity_tov_nonisothermal_nonvacuity`
  - Lemma 5.4: `polytropicInternalEnergyDensity_eq`,
    `polytropicInternalEnergyDensity_tendsto_atTop_of_index`,
    `polytropicInternalEnergyDensity_tendsto_atTop_of_gamma`,
    `polytropicTotalEnergy_tendsto_atTop`, `finite_cutoff_ball_integrable`
  - Lemma 5.5: `maxwellBoltzmann_meanKineticEnergy_eq_three_halves`,
    `bound_isothermal_totalEnergy_eq`, `bound_isothermal_negative_specificHeat`,
    `bound_isothermal_negative_specificHeat_nonvacuity`
- **Section 6 (Relativistic isothermal spheres & Einstein--Vlasov)**:
  - `juttnerEnergy`, `juttnerEnergy_of_massShell`, `juttnerDistribution`, `tolman_juttner_eq`,
    `integral_sin_zero_pi`, `integral_cos_sq_mul_sin_zero_pi`,
    `integral_sin_sq_mul_sin_zero_pi`, `integrable_juttner_energyDensity`,
    `relativisticEnergyDensity_eq_oneDim`, `relativisticEnergyDensity_pos`,
    `relativisticPressure_isotropic`, `relativisticRadialPressure_eq_oneDim`,
    `relativisticRadialPressure_pos`, `hasDerivAt_enclosedMass`,
    `tov_tendsto_newtonian_weakField`, `tovRHS_tendsto_newtonianHydrostaticRHS`

## Verification

All modules compile under Lean 4 (`v4.36.0`) using only standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2511_08814'
```

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`ISOTHERMALFINAL.tex` (`arXiv:2511.08814v1`) of Steven D. Miller,
*Kinetic Theory and the Mechanics of Isothermal Gas Spheres: Derivation of the Classical
Emden--Chandrasekhar Equation via the Vlasov--Poisson Formalism*. Each item below is a
repairable local discrepancy accompanied by a formal counterexample and a repaired statement
proved in Lean 4 under standard Lean axioms.

---

### 1. Sign Error in the Schönberg--Chandrasekhar Core Mass Fraction (eq. (2.21))

- **Location**: `ISOTHERMALFINAL.tex:587` (Section 2.1, eq. (2.21); cf. eqs. (2.15), (2.17)–(2.20)
  at `ISOTHERMALFINAL.tex:549, 563-581`), `arXiv:2511.08814v1`.
- **Discrepancy**: Equation (2.21) states
  $$\frac{\mathcal{M}}{M} = \frac{\mathrm{J}(\xi_b)\, e^{+\Phi(\xi_b)/2}}{(4\pi)^{3/2}\,\omega_n}.$$
  In the preceding lines (`ISOTHERMALFINAL.tex:549, 570, 574-580`), substituting
  $K = a^2 \rho_b^{-1/n}$ (eq. (2.18)) into $M = 4\pi \omega_n (K/G)^{3/2}$ (eq. (2.15)) yields
  $M \propto \rho_b^{-3/(2n)}$, which specializes at $n = 3$ (`ISOTHERMALFINAL.tex:574, 579`,
  eqs. (2.19)–(2.20)) to $M \propto \rho_b^{-1/2} = \rho_c^{-1/2} e^{+\Phi(\xi_b)/2}$. Dividing
  $\mathcal{M} \propto \rho_c^{-1/2} \mathrm{J}(\xi_b)$ by $M \propto \rho_c^{-1/2}
  e^{+\Phi(\xi_b)/2}$ yields the factor $e^{-\Phi(\xi_b)/2}$, not $e^{+\Phi(\xi_b)/2}$.
- **Formal Counterexamples & Repair** (`Papers/arxiv_2511_08814/EmdenChandrasekhar.lean`):
  - `Papers.arxiv_2511_08814.schoenbergChandrasekhar_eq_2_21_counterexample`: concrete
    counterexample with $a = G = \rho_c = \omega_3 = \mathrm{J} = 1$ and $\Phi(\xi_b) = 2$.
  - `Papers.arxiv_2511_08814.schoenbergChandrasekhar_eq_2_21_ne_of_solution`: proves that
    for every $C^2$ solution $\Phi$ of the Emden--Chandrasekhar ODE on $(0, \infty)$ that is
    $C^1$ at $0$ with $\Phi(0) = 0$ and any boundary radius $\xi_b > 0$, both
    $\mathrm{J}(\xi_b) > 0$ and $\Phi(\xi_b) > 0$, so the literal eq. (2.21) fails for every
    regular solution.
  - `Papers.arxiv_2511_08814.schoenbergChandrasekhar_coreMassFraction_corrected`: proves the
    repaired formula $\mathcal{M}/M = \mathrm{J}(\xi_b)\,e^{-\Phi(\xi_b)/2} / ((4\pi)^{3/2}\omega_3)$.

---

### 2. Theorem 3.6: Missing Mass Factor, Boundary Condition, and Multiplier Scaling

- **Location**: `ISOTHERMALFINAL.tex:755-765` (eqs. (3.28)–(3.29)) and
  `ISOTHERMALFINAL.tex:832-839` (eqs. (3.37)–(3.38)), `arXiv:2511.08814v1`.
- **Discrepancies**:
  1. *Missing mass factor in eq. (3.28)* (`ISOTHERMALFINAL.tex:758`): The theorem writes the
     stationary Vlasov equation as
     $\frac{\mathbf{p}}{m}\cdot\nabla_x \mathcal{F}_E - \nabla_x\Phi\cdot\nabla_p\mathcal{F}_E = 0$,
     omitting the particle mass $m$ in the gravitational force term $-m\nabla_x\Phi$ used in
     Definition 3.2 (`ISOTHERMALFINAL.tex:639`), Lemma 3.5 (`ISOTHERMALFINAL.tex:734`), and
     Lemma 5.2 (`ISOTHERMALFINAL.tex:1412`). For $m \neq 1$, the Maxwell--Boltzmann distribution
     $\mathcal{F}_E = A \exp(-\beta(|\mathbf{p}|^2/(2m) + m\Phi))$ does not satisfy eq. (3.28).
  2. *Zero boundary condition on $\partial\Omega$* (`ISOTHERMALFINAL.tex:760`): Requiring
     $\mathcal{F}_E(\mathbf{x},\mathbf{p}) = 0$ on $\partial\Omega$ cannot hold for any $A > 0$
     and finite gravitational potential $\Phi$ on a nonempty boundary $\partial\Omega$, since
     $\mathcal{F}_E > 0$ everywhere.
  3. *Missing $1/k_B$ scaling of the energy multiplier* (`ISOTHERMALFINAL.tex:832-839`,
     eqs. (3.37)–(3.38)): Solving the Euler--Lagrange equation
     $-k_B(\ln \mathcal{F} + 1) - \alpha - \beta E = 0$ yields
     $\mathcal{F} = \exp(-(1 + \alpha/k_B))\exp(-(\beta/k_B) E)$, which differs from
     $\exp(-(1 + \alpha/k_B))\exp(-\beta E)$ whenever $k_B \neq 1$, $\beta \neq 0$, $E \neq 0$.
- **Formal Counterexamples & Repair** (`Papers/arxiv_2511_08814/VlasovMaxwellBoltzmann.lean`):
  - `Papers.arxiv_2511_08814.thm_3_6_eq_3_28_missing_mass_counterexample`: concrete witness
    with $m = 2$, $A = \beta = 1$, $\Phi(x) = x_0$, refuting literal eq. (3.28).
  - `Papers.arxiv_2511_08814.thm_3_6_boundary_zero_counterexample`: refutes
    $\mathcal{F}_E = 0$ on any nonempty $\partial\Omega$ for $A > 0$.
  - `Papers.arxiv_2511_08814.thm_3_6_multiplier_kB_counterexample`: refutes the unrescaled
    exponential formula for $k_B \neq 1$, $\beta \neq 0$, $E \neq 0$.
  - `Papers.arxiv_2511_08814.massieu_eulerLagrange_iff_maxwellBoltzmann`,
    `Papers.arxiv_2511_08814.massieu_global_max_at_maxwellBoltzmann`, and
    `Papers.arxiv_2511_08814.maxwellBoltzmann_stationary_and_maximizes_massieu`: prove the
    repaired theorem using the consistent force term $-m\nabla_x\Phi$, physical energy multiplier
    $k_B \beta$, and global entropy maximization over nonnegative distributions on
    $\Omega \times \mathbb{R}^3$.

---

### 3. Lemma 5.2 (Scalar Virial Theorem): Intermediate Sign Errors and Bounded-Domain Gauge

- **Location**: `ISOTHERMALFINAL.tex:1409-1430` and `ISOTHERMALFINAL.tex:1502-1531`
  (eqs. (5.40)–(5.46)), `arXiv:2511.08814v1`.
- **Discrepancy**:
  1. *Cancelling sign errors in the field-energy derivation* (`ISOTHERMALFINAL.tex:1510-1525`,
     eqs. (5.42)–(5.45)): Combining eqs. (5.40)–(5.41)
     ($\nabla a\cdot\nabla\Phi = |\nabla\Phi|^2 + \frac{1}{2}\mathbf{x}\cdot\nabla(|\nabla\Phi|^2)$
     with $\int \mathbf{x}\cdot\nabla(|\nabla\Phi|^2) = -3\int |\nabla\Phi|^2$, where
     $a(\mathbf{x}) = \mathbf{x}\cdot\nabla\Phi(\mathbf{x})$) gives the coefficient
     $1 - \frac{3}{2} = -\frac{1}{2}$, yet eq. (5.42) (`ISOTHERMALFINAL.tex:1511`) writes
     $\int \nabla a\cdot\nabla\Phi\,d^3x = +\frac{1}{2}\int |\nabla\Phi|^2\,d^3x$. Substituting
     this into $\mathcal{W} = -\frac{1}{4\pi G}\int \nabla a\cdot\nabla\Phi\,d^3x$ produces the
     wrong negative sign $\mathcal{W} = -\frac{1}{8\pi G}\int |\nabla\Phi|^2\,d^3x$ in eq. (5.43)
     (`ISOTHERMALFINAL.tex:1515-1516`). The true sign for the Newtonian potential is
     $\mathcal{W} = \int \rho\,\mathbf{x}\cdot\nabla\Phi\,d^3x = +\frac{1}{8\pi G}\int |\nabla\Phi|^2\,d^3x = -U > 0$,
     with $2\langle K\rangle = +\mathcal{W} = -U$. A second sign error at eq. (5.45)
     (`ISOTHERMALFINAL.tex:1524`) infers $\mathcal{W} = -\frac{1}{2}\int \rho\Phi\,d^3x = -U$
     by comparing eq. (5.43) and eq. (5.44)
     ($\int \rho\Phi\,d^3x = -\frac{1}{4\pi G}\int |\nabla\Phi|^2\,d^3x$), even though both
     displayed equations carry a minus sign; the two sign errors cancel and recover the true
     final virial identity $2\langle K\rangle + U = 0$ (eq. (5.46), `ISOTHERMALFINAL.tex:1530`).
  2. *Unconstrained potential gauge on the bounded-domain branch* (`ISOTHERMALFINAL.tex:1418`):
     On $\Omega = \mathbb{R}^3$, Lemma 5.2 explicitly assumes $f, \Phi \to 0$ as
     $|\mathbf{x}| \to \infty$ (fixing the additive constant of $\Phi$). On the bounded-domain
     branch ($\Omega$ bounded and $f|_{\partial\Omega} = 0$), however, no boundary or gauge
     condition on $\Phi|_{\partial\Omega}$ is stated. Adding any nonzero constant $c$ to a
     Poisson potential $\Phi_0$ preserves $\Delta(\Phi_0 + c) = 4\pi G\rho$ on $\Omega$ while
     shifting $2\langle K\rangle + U$ by $\frac{1}{2} c \int_{\Omega}\rho\,d^3x \neq 0$.
- **Formal Counterexamples & Repair** (`Papers/arxiv_2511_08814/HydrostaticAndVirial.lean`):
  - `Papers.arxiv_2511_08814.virial_newtonian_gauge_counterexample` and
    `Papers.arxiv_2511_08814.virial_newtonian_gauge_counterexample_exists`: construct a
    bounded open ball $\Omega$, a smooth compactly supported positive mass density $\rho_0$
    vanishing on $\partial\Omega$, its Newtonian potential $\Phi_0$, and $K > 0$ with
    $2K + U(\Omega, \rho_0, \Phi_0) = 0$ such that $\Phi_0 + c$ ($c \neq 0$) still solves
    $\Delta(\Phi_0 + c) = 4\pi\rho_0$ on $\Omega$ while violating $2K + U = 0$.
  - `Papers.arxiv_2511_08814.virial_grad_inner_grad_integral_eq`
    ($\int \langle \nabla(\langle x,\nabla\Phi\rangle), \nabla\Phi\rangle = -\frac{1}{2}\int \|\nabla\Phi\|^2$,
    correcting eq. (5.42)),
    `Papers.arxiv_2511_08814.virial_newtonian_field_energy_eq`
    ($\int \rho\Phi = -\frac{1}{4\pi G}\int \|\nabla\Phi\|^2$ and
    $\int \rho\langle x,\nabla\Phi\rangle = +\frac{1}{8\pi G}\int \|\nabla\Phi\|^2$,
    verifying eq. (5.44) and correcting eq. (5.43)),
    `Papers.arxiv_2511_08814.virial_potential_identity_newtonian`, and
    `Papers.arxiv_2511_08814.scalar_virial_theorem`: prove the complete virial derivation on
    $\mathbb{R}^3$ with consistent signs and the canonical Newtonian potential
    $\Phi = 4\pi G \cdot (-\Delta)^{-1}\rho$, yielding $2\langle K\rangle + U = 0$.
