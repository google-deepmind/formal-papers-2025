# A Flux-Tunable Discrete Angular Filter

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tristan Lawrie and Oliver M. Brown, *A Flux-Tunable Discrete Angular
Filter* (`arXiv:2510.06395v2`, DOI `10.12693/APhysPolA.148.S25`, `Acta Physica Polonica A`,
Vol. 148, No. 5, 2025).

## Formalization Notes

Notes on minor typographical and domain-condition discrepancies encountered while formalizing
`apssamp.tex` (`arXiv:2510.06395v2`, *A Flux-Tunable Discrete
Angular Filter* by Tristan Lawrie and Oliver M. Brown).

1. **Missing parity condition $p \equiv q \pmod 2$ in the resonance pass-band formula (Eq. (23), `apssamp.tex` lines 357–363)**:
   - *Source claim*: States
     $$t_\mu = \frac{2ik}{2ik - \lambda}\delta_{k\ell_\mu, p\pi}\delta_{\kappa_y, \kappa_y^{(q)}}$$
     for arbitrary $p, q \in \mathbb{Z}$ with $\kappa_y^{(q)} = (\Phi + q\pi)/(\mu\ell)$, giving
     $\frac{2ik}{2ik - \lambda}$ whenever $k\ell_\mu \to p\pi$ and $\kappa_y = \kappa_y^{(q)}$.
   - *Discrepancy*: From Eq. (22), the real part of the denominator at
     $\kappa_y = \kappa_y^{(q)}$ is $\cos(q\pi) - \cos(k\ell_\mu) = (-1)^q - \cos(k\ell_\mu)$.
     As $k\ell_\mu \to p\pi$, this approaches $(-1)^q - (-1)^p$, which vanishes if and only if
     $p \equiv q \pmod 2$. When $p \not\equiv q \pmod 2$, the denominator converges to
     $\pm 2 \ne 0$ while the numerator $i\sin(k\ell_\mu) \to 0$, so $t_\mu \to 0$ rather than
     $2ik/(2ik - \lambda)$.
   - *Counterexample & repair*: Verified in Lean in
     [`resonance_parity_mismatch_counterexample`](Papers/arxiv_2510_06395/ResonanceAndUnitarity.lean) for $p = 0, q = 1$
     (giving $\lim t_\mu = 0$ while $2ik/(2ik - \lambda) \ne 0$). The positive pass-band theorem
     [`filterTrans_tendsto_passband`](Papers/arxiv_2510_06395/ResonanceAndUnitarity.lean) includes the parity condition
     $(p - q) \bmod 2 = 0$, and [`nonmagnetic_symmetric_unit_transmission`](Papers/arxiv_2510_06395/ResonanceAndUnitarity.lean)
     likewise assumes $p \equiv q \pmod 2$.

2. **Component order of the helical parameterization $\mathbf{r}_u(s)$ (`apssamp.tex` lines 307–310)**:
   - *Source claim*: Introduces cylindrical coordinates $(X, Y, Z) \to (R, Y, \Theta)$ and then
     writes $\mathbf{r}_u(s) = \left(R, \frac{2\pi s}{\ell_\mu}, s\sqrt{1 - \left(\frac{2\pi R}{\ell_\mu}\right)^2}\right)^T$.
   - *Discrepancy*: The vector potential $\mathbf{A} = \frac{\Phi}{2\pi R}\hat{\Theta}$ and the
     subsequent line integral $\int_0^{\ell_\mu} \frac{\Phi}{2\pi R}\cdot\frac{2\pi}{\ell_\mu} R\, ds = \Phi$
     (line 314) show that the second component $2\pi s/\ell_\mu$ is $\Theta(s)$ while the third
     component $s\sqrt{1 - (2\pi R/\ell_\mu)^2}$ is the axial coordinate $Y(s)$ (consistent with
     Fig. 1(b)–(c), where the solenoid runs along the $Y$-axis). Interpreting the tuple literally
     as $(R, Y, \Theta)$ yields a different line integral
     $\Phi \frac{\ell_\mu}{2\pi}\sqrt{1 - (2\pi R/\ell_\mu)^2}$ whenever
     $\frac{\ell_\mu}{2\pi}\sqrt{1 - (2\pi R/\ell_\mu)^2} \ne 1$.
   - *Counterexample & repair*: Verified in [`helix_cylindrical_order_erratum`](Papers/arxiv_2510_06395/QuantumGraph.lean)
     (evaluating the 3D line integral along `helixErratumParam`) and formalized with $(X, Y, Z)$
     Cartesian components in [`helixParam`](Papers/arxiv_2510_06395/QuantumGraph.lean), the 3D Coulomb-gauge
     vector potential [`solenoidVectorPotential`](Papers/arxiv_2510_06395/QuantumGraph.lean)
     ($\mathbf{A} = \frac{\Phi}{2\pi R}\hat{\Theta}$), and
     [`helix_vectorPotential_integral_eq_flux`](Papers/arxiv_2510_06395/QuantumGraph.lean).

3. **Typographical subscript swaps in block matrix definitions (`apssamp.tex` lines 289 and 327–331)**:
   - *Source claim*: Line 289 prints $S_{\mathcal{LB}} = S_{\mathcal{LB}} = \tau \mathbb{E}_2$, and
     Eq. (20) (lines 327–331) prints $\mathbf{a}_{\mathcal{L}}^{\text{in}} = P \mathbf{a}_{\mathcal{L}}^{\text{out}}$.
   - *Formalization note*: From Eqs. (11)–(12) and Eq. (15), the intended blocks are
     $S_{\mathcal{LB}} = S_{\mathcal{BL}} = \tau\mathbb{E}_2$
     and the transfer relation is $\mathbf{a}_{\mathcal{B}}^{\text{in}} = P \mathbf{a}_{\mathcal{B}}^{\text{out}}$
     (on the bond channels). Additionally, Eq. (4) (line 232) and Eq. (1)
     (line 215) contain minor typographical discrepancies ($\psi_{m,n}$ for $\psi_{m,e}$, and
     $\partial_z - iA_{m,e}$ for the covariant derivative $\partial_z + iA_{m,e}$, which still
     yields the same vertex sum because $A_{m,l} = A_{m,r} = 0$ and $A_{m,d} = -A_{m,u}$). Both
     are handled cleanly in
     [`QuantumGraph.lean`](Papers/arxiv_2510_06395/QuantumGraph.lean) and
     [`ScatteringMatrix.lean`](Papers/arxiv_2510_06395/ScatteringMatrix.lean).

4. **Flux-sign convention between the gauge transformation (`apssamp.tex` line 237) and Aharonov–Bohm matching (Eq. (8), line 250, and lines 318–322)**:
   - *Source claim*: Line 237 introduces the gauge transformation
     $\phi_{m,e}(z) = e^{+i \int_0^z A_{m,e}\, dz} \psi_{m,e}(z)$ and line 314 gives
     $\int_0^{\ell_\mu} A_{m,u}\, dz = \Phi$, while Eq. (8) (line 250; also writing
     $\phi_{m\pm\mu,e}(0)$ for $\phi_{m\pm\mu,d/u}(0)$) and lines 318–322 write
     $e^{+i\Phi}\phi_{m,u}(\ell_\mu) = \phi_{m+\mu,d}(0)$ and
     $e^{-i\Phi}\phi_{m,d}(\ell_\mu) = \phi_{m-\mu,u}(0)$.
   - *Discrepancy*: Under $\phi_{m,e}(z) = e^{+i\int_0^z A_{m,e}\, dz}\psi_{m,e}(z)$ with
     $\int_0^{\ell_\mu} A_{m,u}\, dz = +\Phi$ and physical continuity
     $\psi_{m,u}(\ell_\mu) = \psi_{m+\mu,d}(0)$, direct substitution gives
     $\phi_{m,u}(\ell_\mu) = e^{+i\Phi}\phi_{m+\mu,d}(0)$ (equivalently
     $e^{-i\Phi}\phi_{m,u}(\ell_\mu) = \phi_{m+\mu,d}(0)$) rather than
     $e^{+i\Phi}\phi_{m,u}(\ell_\mu) = \phi_{m+\mu,d}(0)$. Reversing the gauge phase sign
     ($\phi = e^{-i\int A}\psi$) or equivalently reversing the solenoid flux orientation
     ($\Phi \mapsto -\Phi$) yields $e^{+i\Phi}\phi_{m,u}(\ell_\mu) = \phi_{m+\mu,d}(0)$ and
     $e^{-i\Phi}\phi_{m,d}(\ell_\mu) = \phi_{m-\mu,u}(0)$, which is the convention used throughout
     all downstream formulas of `apssamp.tex` (Eq. (20), Eq. (22), and Eq. (23)).
   - *Formalization note*: In [`QuantumGraph.lean`](Papers/arxiv_2510_06395/QuantumGraph.lean),
     [`aharonovBohm_bond_gluing`](Papers/arxiv_2510_06395/QuantumGraph.lean) proves the exact
     consequence of line 237 (`gaugeTransform A_u ψ_u ℓ_μ = exp (I * Φ) * gaugeTransform (-A_u) ψ_d 0`),
     while [`aharonovBohm_bond_gluing_transfer`](Papers/arxiv_2510_06395/QuantumGraph.lean) proves
     the Eq. (8) / lines 318–322 phase-matching convention
     (`exp (I * Φ) * φ_{m,u}(ℓ_μ) = φ_{m+μ,d}(0)` and
     `exp (-I * Φ) * φ_{m,d}(ℓ_μ) = φ_{m-μ,u}(0)`) used by
     [`bond_amplitude_transfer`](Papers/arxiv_2510_06395/QuantumGraph.lean) and all downstream
     scattering and resonance theorems.

## Source & Attribution

- **Title**: *A Flux-Tunable Discrete Angular Filter*
- **Author(s)**: Tristan Lawrie, Oliver M. Brown
- **Copyright**: Copyright © 2025 Tristan Lawrie, Oliver M. Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06395 (`arXiv:2510.06395v2`); DOI: https://doi.org/10.12693/APhysPolA.148.S25; Acta Physica Polonica A, Vol. 148, No. 5 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 2 and 3 of `apssamp.tex` are
formalized inside `namespace Papers.arxiv_2510_06395` and proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero `sorry`s, and zero external theorem postulates. The numerical wave-field visualizations in
Figure 2(b)–(d) (and qualitative continuum wave-guiding remarks in Sections 1 and 4) are not
formalized as numerical PDE simulations.

## Module Map

- [QuantumGraph.lean](Papers/arxiv_2510_06395/QuantumGraph.lean):
  - Periodic metric graph $\Gamma(\mathcal{V}, \mathcal{E}, L)$ on `PaperLib.Analysis.MetricGraph.Defs`
    (`filterMetricGraph`, `StarChannel`, `filterMetricGraph_vertexDegree_eq_four`,
    `edgeMap_reverse_endpoints`).
  - 1D magnetic Schrödinger operator, plane-wave Bloch solutions, $\delta$-type vertex conditions,
    gauge transformation equivalence, and Aharonov–Bohm bond gluing/transfer (`magMomentumOp`,
    `magSchrodingerOp`, `magPlaneWave_is_solution`, `satisfiesDeltaBC_iff_gaugeTransform`,
    `aharonovBohm_bond_gluing`, `aharonovBohm_bond_gluing_transfer`, `bond_amplitude_transfer`).
  - Helical solenoid arc-length parameterization and 3D Coulomb-gauge magnetic vector potential
    in `EuclideanSpace ℝ (Fin 3)` (`helixParam`, `helixParam_speed_sq`, `solenoidThetaHat`,
    `solenoidVectorPotential`, `helix_vectorPotential_integral_eq_flux`, `helixDownwardParam`,
    `helixDownward_vectorPotential_integral_eq_neg_flux`, `helixErratumParam`,
    `helix_cylindrical_order_erratum`).
- [ScatteringMatrix.lean](Papers/arxiv_2510_06395/ScatteringMatrix.lean):
  - 4-valent $\delta$-vertex scattering coefficients $\tau(k;\lambda)$, $\rho(k;\lambda)$,
    boundary condition verification, and Kirchhoff–Neumann / Dirichlet limits (`vertexTau`,
    `vertexRho`, `delta_vertex_scattering_relation`, `vertexTau_zero_lam`,
    `vertexTau_tendsto_dirichlet`).
  - Block scattering matrices, non-reciprocity of the bond transfer matrix $P \ne P^\top$, Schur
    complement reduction $S_\mu$, and exact closed-form expressions for $t_\mu$ and
    $r_\mu = t_\mu - 1$ (`bondPhaseMat_ne_transpose_of_sin_ne_zero`, `schurLeadScattering_eq_matrix`,
    `schur_reduction_solves_coupled_system`).
- [ResonanceAndUnitarity.lean](Papers/arxiv_2510_06395/ResonanceAndUnitarity.lean):
  - Energy conservation $|r_\mu|^2 + |t_\mu|^2 = 1$ and scattering matrix unitarity
    $S_\mu \in U(2)$ (`filterTrans_normSq_add_refl_normSq`, `schurLeadScattering_mem_unitaryGroup`).
  - Resonance limit $k\ell_\mu \to p\pi$: off-resonance vanishing (`filterTrans_tendsto_zero_off_passband`),
    pass-band convergence to $\frac{2ik}{2ik-\lambda}$ (`filterTrans_tendsto_passband`),
    recovery of the non-magnetic symmetric filter (`nonmagnetic_symmetric_unit_transmission`),
    flux steering (`flux_tuning_steers_to_wavevector`), $\delta$-tunable transmittance
    (`valencyTwoVertexTau_normSq`, `delta_tuning_achieves_transmittance`), and the parity
    formalization note counterexample (`resonance_parity_mismatch_counterexample`).
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2510.06395v2`.
