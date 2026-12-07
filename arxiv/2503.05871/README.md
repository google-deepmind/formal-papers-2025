# Non-modal effects in black hole perturbation theory: Transient Superradiance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Javier Carballo, Christiana Pantelidou, and Benjamin Withers,
*Non-modal effects in black hole perturbation theory: Transient Superradiance*
(`arXiv:2503.05871v2`, DOI `10.1007/JHEP08(2025)179`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Unshifted vs. Canonical Boundary-Gauge Scalar Energy in Section 4 Energy Flux

- **Source location**: `paper.tex` (`arXiv:2503.05871v2`),
  Section 4 energy flux equation (`paper.tex:467-468`), and downstream consequences in the
  single-QNM flux equation (`paper.tex:473`), Theorem 1 (`paper.tex:489-495`), and the
  two-QNM flux formula (`paper.tex:523-525`).

### Nature of the Discrepancy

In the Section 4 energy flux equation (`paper.tex:467-468`), the source paper writes:
1. **Line 1** (`paper.tex:467`):
   $$\partial_\tau E_\psi = -2 \int d^2\vec{x}\, |\partial_\tau \psi|^2\Big|_{z=1} + \mu \int dz\, d^2\vec{x}\, \sqrt{-g}\, J^z.$$
2. **Line 2** (`paper.tex:468`):
   $$\partial_\tau E_\psi = -2 \int d^2\vec{x}\, |\partial_\tau \psi|^2\Big|_{z=1} + \mu \int d^2\vec{x}\, \partial_\tau Q_\psi,$$
   justifying the step via $\nabla_\mu J^\mu = 0$ and integration by parts in $z$.

Line 1 holds identically for the unshifted scalar energy $E_\psi$ defined in Section 3.3
(`paper.tex:296-305`, formalized in `scalarEnergy` and `hasDerivAt_scalarEnergy` in
`Papers/arxiv_2503_05871/EnergyFlux.lean`, as well as 4D local conservation
`bulkScalarEnergy_local_conservation` in `Papers/arxiv_2503_05871/BulkConservation.lean`).
However, for a regular $U(1)$ current satisfying $\partial_\tau \rho_Q = \partial_z J_z^{\mathrm{reg}}$
with $J_z^{\mathrm{reg}}(0) = 0$ and $Q_\psi = \int_0^1 \rho_Q(z)\, dz$, integrating
$\int_0^1 J_z^{\mathrm{reg}}(z)\, dz$ by parts gives:
$$\int_0^1 J_z^{\mathrm{reg}}(z)\, dz = \left[z\, J_z^{\mathrm{reg}}(z)\right]_0^1 - \int_0^1 z\, \partial_z J_z^{\mathrm{reg}}(z)\, dz = J_z^{\mathrm{reg}}(1) - \int_0^1 z\, \partial_\tau \rho_Q(z)\, dz = \partial_\tau Q_\psi - \partial_\tau \int_0^1 z\, \rho_Q(z)\, dz.$$

Consequently, Line 2 (`paper.tex:468`) differs from Line 1 by the bulk dipole time-derivative
$-\mu \partial_\tau \int_0^1 z\, \rho_Q(z)\, dz$ whenever $\mu q \ne 0$:
- The theorem `unshifted_energy_flux_counterexample_universal`
  (`Papers/arxiv_2503_05871/EnergyFluxCounterexample.lean`) proves for any subextremal $\mathrm{RN\text{-}AdS}_4$
  background ($\mu^2 < 12$, `IsCauchyHorizonRoot μ zc`, $\mu q \ne 0$) and **every** genuine
  $C^2(u \times [0, 1])$ solution of the hyperboloidal Hamiltonian PDE (`paper.tex:238-256`) on an
  open time neighborhood $u \in \mathcal{N}(0)$ matching the compactly supported
  $C_c^\infty((1/4, 3/4))$ Cauchy data $(\chi_0, \pi_0) = (\phi, i\phi)$ (`counterexampleBumpProfile`,
  which vanishes identically near $z = 0$ and $z = 1$ and therefore satisfies all AdS conformal
  boundary and horizon compatibility conditions to infinite order) that $\partial_\tau Q_\psi(0) = 0$
  and $-2|\partial_\tau \chi(0, 1)|^2 + \mu J_z^{\mathrm{reg}}(1) = 0$, yet
  $$\frac{d}{d\tau}\Big|_{\tau=0} E_\psi = -2\mu q \int_0^1 z^2 \gamma(z)\, \phi(z)^2\, dz \ne 0$$
  (strictly $> 0$ whenever $\mu q > 0$), refuting Line 2 (`paper.tex:468`) for unshifted $E_\psi$.
  In addition, `unshifted_energy_flux_counterexample` constructs an explicit closed-form
  $\tau$-quadratic 2-jet from the same compactly supported Cauchy data $(\phi, i\phi)$ and
  `counterexampleBumpAcc` at $\mu = \sqrt{7/2}$, $z_c = 2$, $q = 1$, $\vec{k}^2 = 0$ ($\mu^2 < 8$),
  vanishing identically on $\mathbb{R} \times ([0, 1/4] \cup [3/4, 1])$, solving the hyperboloidal
  Hamiltonian PDE at $\tau = 0$ across $(0, 1)$, and satisfying $\partial_\tau Q_\psi(0) = 0$,
  $\partial_\tau \tilde{E}_\psi(0) = 0$, and $\frac{d}{d\tau}\big|_{\tau=0} E_\psi > 0$.
- Likewise, for $\mu^2 < 8$ on unconstrained continuous triples (`scalarEnergy_pos_of_ne_zero`,
  `qnm_unshifted_scalarEnergy_pos_of_lt_eight`) and for $\mu^2 \le 11$ on $C^1([0, 1])$ profiles
  (`scalarEnergy_pos_of_hasDerivAt_ne_zero`, `qnm_unshifted_scalarEnergy_pos_of_hasDerivAt`),
  unshifted $E_\psi$ is unconditionally strictly positive on every nonzero continuous or
  $C^1([0, 1])$ profile for all $\omega \in \mathbb{C}$, so unshifted $E_\psi$ can never realize
  non-positive energy on $\mathbb{C} \setminus (S_1 \cup S_2)$ in Theorem 1.

### Sharp Formalized Repair

Both `hasDerivAt_scalarEnergy` (recording both Line 1 and the exact integration-by-parts formula
with $-\mu \int_0^1 z\, \partial_\tau \rho_Q\, dz$) and the repaired canonical boundary-gauge energy
$$\tilde{E}_\psi[\xi] := E_\psi[\xi] + \mu \int_0^1 z\, \rho_Q[\xi]\bigl(z\bigr)\, dz$$
(`canonicalScalarEnergy` in `Papers/arxiv_2503_05871/EnergyAndCharge.lean`) are formalized:
1. When $\mu q = 0$, $\tilde{E}_\psi = E_\psi$ identically (`canonicalScalarEnergy_eq_scalarEnergy_of_mul_eq_zero`).
2. `hasDerivAt_canonicalScalarEnergy` proves Line 2 (`paper.tex:468`) exactly for $\tilde{E}_\psi$,
   and both `unshifted_energy_flux_counterexample_universal` and
   `unshifted_energy_flux_counterexample` verify $\frac{d}{d\tau}\big|_{\tau=0} \tilde{E}_\psi = 0$
   on the compactly supported Cauchy data.
3. All downstream Section 4 results — `hasDerivAt_canonicalScalarEnergy_evolve_of_isQNMEigenmode`, `hasDerivAt_canonicalScalarEnergy_qnm_pos_iff`,
   Theorem 1 `qnm_canonicalScalarEnergy_pos_iff`, and the two-QNM flux
   and transient-superradiance theorems (`hasDerivAt_canonicalScalarEnergy_twoQNM`,
   `exists_transient_superradiance_two_qnm_solution`) — are proved for $\tilde{E}_\psi$ directly
   from the hyperboloidal Hamiltonian PDE, together with `qnm_scalarEnergy_pos_iff_of_mul_eq_zero`
   when $\mu q = 0$ (specialized to neutral scalars on charged $\mathrm{RN\text{-}AdS}_4$ in
   `qnm_scalarEnergy_pos_iff_of_q_eq_zero` and to Schwarzschild-$\mathrm{AdS}_4$ at $\mu = 0$ without
   a Cauchy horizon in `qnm_scalarEnergy_pos_iff_schwarzschild` in
   `Papers/arxiv_2503_05871/QNMTheorem.lean`).

### Energy Inner Product Regimes ($\mu^2 < 8$ Unconstrained vs. $\mu^2 \le 11$ $C^1([0, 1])$)

- In `Papers/arxiv_2503_05871/EnergySubspace.lean`, `EnergyModeSpace` stores unconstrained
  continuous triples $(\chi, \chi_z, \chi_t)$ on $[0, 1]$ without tying $\chi_z$ to
  $\partial_z \chi$; on such triples $\mu^2 < 8$ (`SubextremalRNAdS4`) is the sharp positivity
  threshold.
- When the physical $C^1([0, 1])$ compatibility $\partial_z \chi = \chi_z$ on $(0, 1)$ is
  enforced (`scalarEnergy_pos_of_hasDerivAt_ne_zero` in `Papers/arxiv_2503_05871/EnergyAndCharge.lean`
  and `EnergyC1ModeSpace` in `Papers/arxiv_2503_05871/C1EnergySubspace.lean`), integrating the
  boundary-vanishing term $-\frac{\mu^2}{4} z^4 (1 - z) |\chi(z)|^2$ by parts yields strictly
  positive Bernstein effective-potential coefficients across $\mu^2 \le 11$
  (`SubextremalC1RNAdS4`). This covers both the paper's primary benchmark $\mu = 2.9$
  ($\mu^2 = 8.41$, Figures 3–9, witnessed on explicit $C^1([0, 1])$ test profiles in
  `paperBenchmarkSubspace` and `paperBenchmarkSubspace_transient_growth`, while exact
  $C^2([0, 1])$ QNM subspaces solving the hyperboloidal Hamiltonian PDE are bridged abstractly by
  `evolvedSuperpositionC1_solves_hamiltonian`) and Figure 10's $\mu = 3.1$ ($\mu^2 = 9.61$,
  `fig10RNAdS4`).

## Source & Attribution

- **Title**: *Non-modal effects in black hole perturbation theory: Transient Superradiance*
- **Author(s)**: Javier Carballo, Christiana Pantelidou, Benjamin Withers
- **Copyright**: Copyright © 2025 Javier Carballo, Christiana Pantelidou, Benjamin Withers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05871 (`arXiv:2503.05871v2`); DOI: https://doi.org/10.1007/JHEP08(2025)179; arXiv gr-qc (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All analytical constructions, identities, and theorems from Sections 2–4 and Appendices A–C of
`arXiv:2503.05871v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the boundary-gauge repair documented in
`## Formalization Notes`. Numerical Chebyshev spectral collocation experiments
($N = 450$, 200-digit floating-point spectra and growth-curve plots in Figures 1–10) are outside
the analytical scope.

- **`Papers/arxiv_2503_05871/Background.lean`** (Sections 3.1–3.2):
  - Planar Reissner–Nordström–$\mathrm{AdS}_4$ blackening factor $f(r)$ and gauge potential $A_t(r)$,
    black brane thermodynamics ($T, s, \rho, \varepsilon, P$) and Euler relation $\varepsilon + P = T s + \mu \rho$,
    and the single-mode superradiant disk
    $\{(\mathrm{Re}\, \omega + \mu q / 2)^2 + (\mathrm{Im}\, \omega)^2 < (\mu q / 2)^2\}$.
  - Hyperboloidal radial compactification $r = 1/z$, Cauchy horizon root characterization
    $\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$ (proving $z_c > 1$ for $0 < \mu^2 < 12$), surface gravities
    $\kappa, \kappa_c$, Cauchy-horizon-regularized height function $h(z)$ with $h(0) = 0$, and the
    hyperboloidal metric determinant identity $g_{\tau\tau} g_{zz} - g_{\tau z}^2 = -1/z^4$.
- **`Papers/arxiv_2503_05871/BulkSpacetime.lean`** (Sections 3.1–3.2):
  - 4D planar static Einstein–Maxwell spacetime equations for pure $\mathrm{AdS}_4$ and planar
    $\mathrm{RN\text{-}AdS}_4$, covariant Maxwell divergence $\nabla_\mu F^{\mu\nu} = 0$, covariant
    Maxwell stress-energy conservation $\nabla_\mu (T_F)^\mu{}_\nu = 0$, hyperboloidal coordinate
    pullback, and the Schwarzschild-$\mathrm{AdS}_4$ ($\mu \to 0$) limit of $\gamma(z)$.
- **`Papers/arxiv_2503_05871/AppendixBWeights.lean`** (Section 3.3 & Appendix B):
  - Explicit energy and charge weight functions ($w_E, p_E, q_E, \alpha_1, \alpha_2, w_Q, p_Q, q_Q$),
    pole cancellations at $z = 0$ and $z = 1$, and strict positivity of $w_E^{\mathrm{reg}}(z)$ on $(0, 1]$.
- **`Papers/arxiv_2503_05871/EnergyAndCharge.lean`** (Section 3.3 & Appendix B):
  - `HyperboloidalMode` $\mathbb{C}$-vector space, Hermitian sesquilinear energy inner product
    $\langle \xi_1, \xi_2 \rangle$, quadratic scalar energy $E_\psi[\xi]$ with completion-of-the-square
    positive-definiteness for $\mu^2 < 8$ (`scalarEnergy_pos_of_ne_zero`) and $C^1([0, 1])$
    positive-definiteness up to $\mu^2 \le 11$ (`scalarEnergy_pos_of_hasDerivAt_ne_zero`),
    scalar charge $Q_\psi[\xi]$, and the canonical boundary-gauge energy
    $\tilde{E}_\psi[\xi] = E_\psi[\xi] + \mu \int_0^1 z\, \rho_Q[\xi]\bigl(z\bigr)\, dz$.
- **`Papers/arxiv_2503_05871/EnergyFlux.lean`** (Sections 3.2, 3.3, and 4):
  - Non-normal $2 \times 2$ Hamiltonian operator $\mathcal{H}$, pointwise and integrated charge and
    energy flux identities, and exact derivation of Line 2 for $\tilde{E}_\psi$ (`## Formalization Notes`).
- **`Papers/arxiv_2503_05871/EnergyFluxCounterexample.lean`** (Section 4):
  - Compactly supported $C_c^\infty((1/4, 3/4))$ refutations
    (`unshifted_energy_flux_counterexample_universal` for all genuine $C^2$ open-time PDE
    evolutions, plus the explicit $\tau$-quadratic 2-jet `unshifted_energy_flux_counterexample`)
    disproving Line 2 for unshifted $E_\psi$ (`## Formalization Notes`).
- **`Papers/arxiv_2503_05871/BulkConservation.lean`** (Sections 3.2–3.3 & Appendix B):
  - Reduction of the 4D covariant Klein–Gordon equation $(D_\mu D^\mu + 2)\psi = 0$ on plane waves
    to $\mathcal{H}$, transverse $(x_1, x_2)$-translation invariance, 4D-to-2D covariant divergence
    conservation for $J^\mu$ and $(T_\psi)^\mu{}_\nu$, vanishing of the Appendix B boundary term,
    and integrated bulk-to-mode charge and energy equalities.
- **`Papers/arxiv_2503_05871/QNMTheorem.lean`** (Sections 3.2 & 4):
  - QNM eigenvalue condition, exponential energy scaling, PDE-derived single-QNM
    energy flux, Theorem 1 (`qnm_canonicalScalarEnergy_pos_iff`, plus neutral-scalar
    `qnm_scalarEnergy_pos_iff_of_q_eq_zero` and Schwarzschild $\mu = 0$ limit
    `qnm_scalarEnergy_pos_iff_schwarzschild`) characterizing positive-energy QNM frequencies
    $S = S_1 \cup S_2$ with non-vacuity witnesses for both branches (plus unshifted positivity
    contrasts for $\mu^2 < 8$ and $C^1([0, 1])$ modes up to $\mu^2 \le 11$), and the two-QNM
    interference flux theorem proving $\partial_\tau \tilde{E}_\psi(0) > 0$ from pairs of distinct
    decaying QNMs in $S_2$ when $\mu q \ne 0$.
- **`Papers/arxiv_2503_05871/TruncatedPseudospectrum.lean`** (Sections 3.4–3.5 & Appendix C):
  - Finite-dimensional QNM subspace $W$, Gram–Schmidt orthonormalization $\{\zeta_n\}_{n=1}^M$,
    upper-triangular change-of-basis matrix $U_W$, truncated Hamiltonian matrix $H_W = U_W D_W U_W^{-1}$,
    optimal energy growth curve $G_W(\tau) = \|e^{-i H_W \tau}\|_2^2$, Appendix C resolvent-norm
    equality $\|R(\omega; \mathcal{H}_W)\|_{E_\psi} = \|R(\omega; H_W)\|_2$, and the Kreiss Matrix
    Theorem bound $\mathcal{K}^2(\mathcal{H}_W) \le \sup_{\tau \ge 0} G_W(\tau)$.
- **`Papers/arxiv_2503_05871/EnergySubspace.lean`** (Sections 3.3–3.5 & Figures 4, 12):
  - Genuine `InnerProductSpace ℂ` (`EnergyModeSpace`) induced by `energyInner` on $[0, 1]$ for
    unconstrained continuous triples ($\mu^2 < 8$), bridge `mkQNMSubspace` (with exact
    $C^2([0, 1])$ QNM PDE solutions bridged by `evolvedSuperposition_solves_hamiltonian`), and an
    explicit $M = 2$ $\mathrm{RN\text{-}AdS}_4$ witness on explicit $C^1([0, 1])$ test profiles
    with Cholesky factorization and $\mathcal{K}(\mathcal{H}_W) > 1$.
- **`Papers/arxiv_2503_05871/C1EnergySubspace.lean`** (Sections 3.3–3.5 & Figures 3–10):
  - Genuine `InnerProductSpace ℂ` (`EnergyC1ModeSpace`) for $C^1([0, 1])$ profiles satisfying
    $\partial_z \chi = \chi_z$ up to $\mu^2 \le 11$, bridge `mkQNMSubspaceC1` (with exact
    $C^2([0, 1])$ QNM PDE solutions bridged by `evolvedSuperpositionC1_solves_hamiltonian`), and
    a two-mode witness at $\mu = 2.9$ ($\mu^2 = 8.41$, plus $\mu = 3.1$ admissibility) on
    explicit $C^1([0, 1])$ test profiles proving $0 < |\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$,
    $\mathcal{K}(\mathcal{H}_W) > 1$, and transient energy growth.
- **`Papers/arxiv_2503_05871/OrrSommerfeld.lean`** (Section 2 & Appendix A):
  - Plane-Poiseuille laminar flow $U(y) = 1 - y^2$, 2D incompressible Navier–Stokes perturbation
    equations, Orr–Sommerfeld operator $O_{\mathrm{OS}}$, $O(\epsilon^2)$ zero-momentum diffusion
    equation, and second-order energy decomposition $E_\phi + \delta E_U$.
- **`Papers/arxiv_2503_05871/PlanePoiseuille.lean`** (Section 2 & Appendix A):
  - `PerturbedPoiseuilleSolution` structure, derived modal and mean-flow energy balance laws, the
    viscous dissipation theorem $\partial_t (E_\phi + \delta E_U) \le 0$ under no-slip boundary
    conditions, and an explicit non-degenerate polynomial solution witness.
