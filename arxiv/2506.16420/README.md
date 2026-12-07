# Formalization of `arXiv:2506.16420v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Nine typographical or sign discrepancies identified in `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`) are documented in full—with compiling counterexamples under standard Lean axioms and amended formulations—in `### Detailed Source Notes` (covering Eq. (10) at lines 268–272, cross-spin integral index ordering at line 686, singlet/triplet sign conventions and `\widehat{S}^2 = 2` vs. `3/4` at lines 712/720/1035, the `\omega_i^{\mathrm{FCI},(0)}` zero-order term at line 1026, `\omega_{\mathrm{T}}^{\mathrm{FCI},(1)}` sign flips at lines 1048–1049, set-union vs. disjoint-spin sum in `\omega^{\mathrm{CP-UHF},(0)}` at line 783, rank `N_p` vs. `N` at line 1059, virtual index range `{N_p+1, ..., N_b}` at line 1067, and full basis trace limits `N_b` vs. `N_p` at lines 1070–1072).

## Source & Attribution

- **Title**: *Critical point search and linear response theory for computing electronic excitation energies of molecular systems. Part I: General framework, application to Hartree-Fock and DFT*
- **Author(s)**: Laura Grazioli, Yukuan Hu, Eric Cancès
- **Copyright**: Copyright © 2025 Laura Grazioli, Yukuan Hu, Eric Cancès (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16420 (`arXiv:2506.16420v2`); DOI: https://doi.org/10.1063/5.0302841; The Journal of Chemical Physics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical framework, analytical derivations, and algebraic benchmark properties of `arXiv:2506.16420v2` (`LR_Kahler_v2.tex`) in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_2506_16420` and exported via `Papers/arxiv_2506_16420.lean`.

### Formalized Scope

- **Section 2 (Hamiltonian dynamics on Kähler manifolds, Darboux coordinates, and Williamson's normal form)**: Riemannian/symplectic Kähler structure, steady-state vs. critical-point equivalence, linearized Kähler dynamics, energy conservation, Darboux frames, basis independence of symplectic eigenvalues, harmonic-oscillator normal form, separable block-diagonal Hessians, and Euclidean phase-space equivalence (`KahlerDynamics`, `WilliamsonNormalForm`).
- **Section 3 (Dynamics on Grassmannians, FCI on projective space, and mean-field TDHF/Casida theory)**: Grassmann projectors `GrassmannProjector`, unitary block diagonalization, real-analytic charts and compactness, tangent Kähler/exponential maps, quantum Liouville / Schrödinger equivalence on rank-one projective states, absence of spurious local minima on projective FCI, `CP-FCI = LR-FCI`, GHF/TDHF equivalence, Dirac bra-ket / `O(N_b)` MO frames, Casida `A, B` block decomposition, and concrete non-vacuity witnesses (`GrassmannBlockDiag`, `GrassmannKahler`, `GrassmannDynamics`, `GrassmannChart`, `ProjectiveSchrodinger`, `ProjectiveLinearResponse`, `ElectronicIntegrals`, `MeanFieldGHF`, `OrbitalFrames`, `CasidaResponseGHF`).
- **Section 4 & Appendix A (Weakly-interacting perturbation theory and FCI / CP / LR comparisons)**:
  - **FCI (`S_z = 0`, Section 4.1 & Appendix A.1)**: Fermionic Fock space via exterior algebras with canonical anticommutation relations, spin-swap parity and total spin `\widehat{S}^2` commutation, Slater–Condon matrix-element rules, real-analytic nondegenerate ground/singlet/triplet branches, exact first-order excitation energies, and strict singlet–triplet separation when `(ia|ai) > 0` (`FockPerturbation`, `FockSpinSector`, `FockSlaterCondon`, `FockParityBasis`, `FockSectorMatrix`, `FockExcitation`).
  - **CP-UHF (Section 4.2 & Appendix A.2)**: Exact `(Nb.choose Np)^2` non-interacting critical points, coupled Grassmann real-analytic implicit-function branches, global completeness via compactness, RHF + reality symmetry of the ground-state branch, analytic excitation energies via the envelope theorem, and first-order HOMO–LUMO shifts (`GrassmannBranchHelpers`, `CriticalPointUHF`, `CriticalPointUHFBranches`, `CriticalPointUHFEnergies`).
  - **LR-UHF and Quantitative Comparison (Section 4.2 & Appendix A.3)**: `4 N_p m × 4 N_p m` Hessian block diagonalization, matrix square-root and degenerate/simple symplectic-eigenvalue perturbation theory, exact coincidence of the lowest `LR-UHF` frequency with the `FCI` triplet energy up to `\mathcal{O}(\eta^2)` and strict separation below `CP-UHF` whenever `(ia|ai) > 0`, plus a joint `N_p = 2, N_b = 3` non-vacuity witness (`AnalyticEigenpair`, `SymplecticPerturbation`, `SymplecticSimplePerturbation`, `SymplecticBlockPerturbation`, `RHFFrame`, `LinearResponseUHFBlocks`, `LinearResponseUHF`, `UHFComparison`).
  - **Closed-Shell RHF and Spinless GHF (Section 4.2)**: `R-FCI` coincidence with `CP-RHF` vs. separation from `LR-RHF` (with an explicit `N_p = 1, N_b = 2` witness), and first-order coincidence of spinless `FCI`, `CP-GHF`, and `LR-GHF` (`SpinlessFock`, `RestrictedFCI`, `RestrictedHF`, `RHFAndSpinlessGHF`).
- **Section 5.2 Algebraic Structure (Non-interacting H4 eigenstates)**: Exact definitions of the eight lowest `\eta = 0` H4 FCI states (`N_p = 2, N_b = 4`), pairwise orthonormality, `\widehat{S}^2` and `\Pi` eigenvalues, zero-order energy ordering and pair degeneracies, the `\eta = 0` CP2 superposition identity, and the `H_4` `S_z = 0` FCI dimension count (`FockH4States`, `FockExcitation`). Table 1 and Figures 1–7 in Sections 5.1–5.2 report empirical PySCF finite-difference and `\eta \in [0, 2]` numerical trajectories on `H_2`, `H_4`, and `H_2O`.

## Module Map

| Module | Role in formalization |
|:--- |:--- |
| [`Papers/arxiv_2506_16420.lean`](Papers/arxiv_2506_16420/) | Top-level import umbrella for all 35 modules |
| [`KahlerDynamics.lean`](Papers/arxiv_2506_16420/KahlerDynamics.lean) | Sec. 2.1–2.3: Kähler metric/form, gradient, steady states, linearized flow, Euclidean Hamilton equivalence & Eq. (10) sign note |
| [`WilliamsonNormalForm.lean`](Papers/arxiv_2506_16420/WilliamsonNormalForm.lean) | Sec. 2.4: Darboux frames, Hessian block matrix, Williamson normal form, harmonic oscillator, separable Hamiltonians |
| [`GrassmannBlockDiag.lean`](Papers/arxiv_2506_16420/GrassmannBlockDiag.lean) | Sec. 3.1a: Complex Grassmann projectors, unitary block diagonalization, tangent block parameterization |
| [`GrassmannKahler.lean`](Papers/arxiv_2506_16420/GrassmannKahler.lean) | Sec. 3.1b: Grassmann Hermitian/Riemannian/symplectic forms, Frobenius projector, exponential map |
| [`GrassmannDynamics.lean`](Papers/arxiv_2506_16420/GrassmannDynamics.lean) | Sec. 3.2: Grassmann gradient, flow invariance, energy conservation, Riemannian Hessian, linearized flow |
| [`GrassmannChart.lean`](Papers/arxiv_2506_16420/GrassmannChart.lean) | Sec. 3.1 / 4.2: Real-analytic local Grassmann chart via matrix square root and compactness of `GrassmannProjector` |
| [`ProjectiveSchrodinger.lean`](Papers/arxiv_2506_16420/ProjectiveSchrodinger.lean) | Sec. 3.3a: Rank-one projectors, `\mathbb{C}\mathbb{P}^{n-1}` equivalence, Rayleigh quotient, Schrödinger–Liouville equivalence |
| [`ProjectiveLinearResponse.lean`](Papers/arxiv_2506_16420/ProjectiveLinearResponse.lean) | Sec. 3.3b: FCI steady states, global minimizers, absence of spurious local minima, `CP-FCI = LR-FCI` |
| [`ElectronicIntegrals.lean`](Papers/arxiv_2506_16420/ElectronicIntegrals.lean) | Sec. 3.4 / 4 / App. A: Real Mulliken two-electron integrals, `J/K/G`, GHF/UHF/RHF energies, Assumption `(H)` |
| [`MeanFieldGHF.lean`](Papers/arxiv_2506_16420/MeanFieldGHF.lean) | Sec. 3.4: GHF Fock operator, derivatives, TDHF / McWeeny equivalence, Aufbau projector, Darboux tangent basis, GHF Hessian |
| [`OrbitalFrames.lean`](Papers/arxiv_2506_16420/OrbitalFrames.lean) | Sec. 3.4: Dirac bra-ket rank-one operators and `O(N_b)` molecular-orbital frames |
| [`CasidaResponseGHF.lean`](Papers/arxiv_2506_16420/CasidaResponseGHF.lean) | Sec. 3.4: GHF Casida `A, B` blocks, symplectic eigenvalues, `N = 1, m = 1, N_b = 2` non-vacuity witness |
| [`AnalyticEigenpair.lean`](Papers/arxiv_2506_16420/AnalyticEigenpair.lean) | Sec. 4.1–4.2 / App. A.1: Analytic simple eigenpairs, Hellmann–Feynman derivative, analytic real-symmetric eigenbases |
| [`SymplecticPerturbation.lean`](Papers/arxiv_2506_16420/SymplecticPerturbation.lean) | App. A.3: First-order square-root expansion of `\Omega(\eta)` and `2 × 2` pair-block diagonalization |
| [`SymplecticSimplePerturbation.lean`](Papers/arxiv_2506_16420/SymplecticSimplePerturbation.lean) | Sec. 4.2 / App. A.3: Nondegenerate symplectic eigenvalue derivatives (`RHF` / spinless `GHF`) |
| [`SymplecticBlockPerturbation.lean`](Papers/arxiv_2506_16420/SymplecticBlockPerturbation.lean) | App. A.3 Lemma: Degenerate perturbation and splitting of `4n × 4n` block symplectic eigenvalues |
| [`FockPerturbation.lean`](Papers/arxiv_2506_16420/FockPerturbation.lean) | Sec. 4: Exterior-algebra fermionic Fock space, CAR identities, orbital-transform intertwining |
| [`FockSpinSector.lean`](Papers/arxiv_2506_16420/FockSpinSector.lean) | Sec. 4.1: `S_z = 0` configurations, spin operators `\widehat{S}_\pm, \widehat{S}_z, \widehat{S}^2`, spin-swap parity `\Pi` |
| [`FockSlaterCondon.lean`](Papers/arxiv_2506_16420/FockSlaterCondon.lean) | Sec. 4.1 / App. A.1: Slater–Condon rules for `\widehat{V}` and Section 4.1 / App. A.1 counterexamples |
| [`FockParityBasis.lean`](Papers/arxiv_2506_16420/FockParityBasis.lean) | Sec. 4.1: Fock adjointness and `\Pi = \pm 1` parity-adapted orthonormal bases |
| [`FockSectorMatrix.lean`](Papers/arxiv_2506_16420/FockSectorMatrix.lean) | Sec. 4.1 / App. A.1: Parity-block FCI matrices `fciPlusMatrix` / `fciMinusMatrix` and zero-order nondegeneracy |
| [`FockExcitation.lean`](Papers/arxiv_2506_16420/FockExcitation.lean) | Sec. 4.1 / 5.2 / App. A.1: Analytic FCI branches, first-order singlet/triplet slopes, H4 CP2 overlap at `\eta = 0` |
| [`FockH4States.lean`](Papers/arxiv_2506_16420/FockH4States.lean) | Sec. 5.2: Eight lowest `\eta = 0` H4 eigenstates, `\widehat{S}^2`/`\Pi` eigenvalues, ordering, and concrete witness |
| [`SpinlessFock.lean`](Papers/arxiv_2506_16420/SpinlessFock.lean) | Sec. 4.2: Spinless fermionic Fock space, CAR, orbital intertwining, and `N`-electron FCI matrix |
| [`GrassmannBranchHelpers.lean`](Papers/arxiv_2506_16420/GrassmannBranchHelpers.lean) | Sec. 4.2 / App. A.2: Coupled Grassmann analytic IFT branches and envelope-theorem derivatives |
| [`CriticalPointUHF.lean`](Papers/arxiv_2506_16420/CriticalPointUHF.lean) | Sec. 4.2: UHF Fock operators, derivatives, critical-point conditions, and Hessian |
| [`CriticalPointUHFBranches.lean`](Papers/arxiv_2506_16420/CriticalPointUHFBranches.lean) | Sec. 4.2: `(Nb.choose Np)^2` non-interacting critical points, analytic branches, completeness, RHF ground-state symmetry |
| [`CriticalPointUHFEnergies.lean`](Papers/arxiv_2506_16420/CriticalPointUHFEnergies.lean) | Sec. 4.2 / App. A.2: CP-UHF excitation energies, perturbative slopes, and CP-UHF counterexamples |
| [`RHFFrame.lean`](Papers/arxiv_2506_16420/RHFFrame.lean) | App. A.3: Analytic RHF ground-state MO frame `(\Phi(\eta), \varepsilon(\eta))` and unitary tangent conjugation |
| [`RestrictedFCI.lean`](Papers/arxiv_2506_16420/RestrictedFCI.lean) | Sec. 4.2: Doubly occupied `R-FCI` subspace and zeroth/first-order equivalence with `CP-RHF` |
| [`RestrictedHF.lean`](Papers/arxiv_2506_16420/RestrictedHF.lean) | Sec. 4.2: `LR-RHF` Casida blocks, symplectic perturbation, and `R-FCI = CP-RHF ≠ LR-RHF` witness |
| [`RHFAndSpinlessGHF.lean`](Papers/arxiv_2506_16420/RHFAndSpinlessGHF.lean) | Sec. 4.2: Spinless `FCI = CP-GHF = LR-GHF` first-order coincidence and concrete `1`- and `2`-electron witnesses |
| [`LinearResponseUHFBlocks.lean`](Papers/arxiv_2506_16420/LinearResponseUHFBlocks.lean) | App. A.3: Canonical `4 N_p m × 4 N_p m` UHF Hessian block form in the Darboux product basis |
| [`LinearResponseUHF.lean`](Papers/arxiv_2506_16420/LinearResponseUHF.lean) | Sec. 4.2 / App. A.3: `LR-UHF` degenerate symplectic perturbation and first-order excitation slopes |
| [`UHFComparison.lean`](Papers/arxiv_2506_16420/UHFComparison.lean) | Sec. 4.2: Quantitative `LR-UHF ≈ FCI-T < CP-UHF < FCI-S ≈ LR-UHF(+)` comparison and `N_p = 2, N_b = 3` witness |

### Detailed Source Notes (`arXiv:2506.16420v2`)

This note records mathematical and typographical discrepancies observed in `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`) during Lean 4 formalization, together with compiling counterexamples and amended formulations.

1. **Hamilton's equations sign in Eq. (10) (`LR_Kahler_v2.tex`, Section 2, lines 268–272)**
   - *Source text*: Under the decomposition $\bm{z} = \bm{q} + i \bm{p}$ (`line 258`), $H_{\mathrm{cl}}(\bm{q},\bm{p}) = \mathcal{E}(\bm{q} + i\bm{p})$, $g(z, z') = \mathrm{Re}(z^* z')$, $\omega(z, z') = \mathrm{Im}(z^* z')$, and $J z = i z$, Eq. (10) writes $\frac{d\bm{q}}{dt} = +\frac{\partial H_{\mathrm{cl}}}{\partial \bm{p}}$ and $\frac{d\bm{p}}{dt} = -\frac{\partial H_{\mathrm{cl}}}{\partial \bm{q}}$ as equivalent to $\frac{d\bm{z}}{dt} = J \mathrm{grad}_{\mathcal{M}} \mathcal{E}(\bm{z})$.
   - *Note*: Writing $\frac{d\bm{q}}{dt} + i \frac{d\bm{p}}{dt} = i \left(\frac{\partial H_{\mathrm{cl}}}{\partial \bm{q}} + i \frac{\partial H_{\mathrm{cl}}}{\partial \bm{p}}\right) = -\frac{\partial H_{\mathrm{cl}}}{\partial \bm{p}} + i \frac{\partial H_{\mathrm{cl}}}{\partial \bm{q}}$ gives the opposite signs $\frac{d\bm{q}}{dt} = -\frac{\partial H_{\mathrm{cl}}}{\partial \bm{p}}$ and $\frac{d\bm{p}}{dt} = +\frac{\partial H_{\mathrm{cl}}}{\partial \bm{q}}$ (the signs in Eq. (10) correspond instead to $\bm{z} = \bm{q} - i\bm{p}$).
   - *Counterexample & repair*: `KahlerDynamics.errata_classical_HD_sign_counterexample` on $n = 1$ with $\mathcal{E}(z) = \frac{1}{2}\|z\|^2$ and $z(t) = e^{it}$ (`dq/dt ≠ +∂H_cl/∂p` at $t = \pi/2$); amended formulations are proved in `KahlerDynamics.euclidean_kahler_dynamics_iff_hamilton` and `KahlerDynamics.euclidean_kahler_dynamics_conj_iff_hamilton`.

2. **Cross-spin two-electron integral index transposition (`LR_Kahler_v2.tex`, Section 4, line 686)**
   - *Source text*: Line 686 defines $(\kappa\mu|\lambda\nu)_{\sigma\sigma'} := (\kappa_\sigma\lambda_\sigma|\mu_{\sigma'}\nu_{\sigma'})$ for $\sigma \ne \sigma'$ inside the Hamiltonian expression $\sum_{\kappa,\lambda,\mu,\nu} (\kappa\mu|\lambda\nu)_{\sigma\sigma'} \widehat{a}^\dagger_{\kappa\sigma}\widehat{a}^\dagger_{\lambda\sigma'}\widehat{a}_{\nu\sigma'}\widehat{a}_{\mu\sigma}$.
   - *Note*: In the Mulliken chemist's notation `(pq|rs)` used throughout the paper (`line 614`), the creation/annihilation index pairing $(\kappa\sigma, \mu\sigma)$ and $(\lambda\sigma', \nu\sigma')$ requires $(\kappa_\sigma \mu_\sigma | \lambda_{\sigma'} \nu_{\sigma'})$ without transposing the middle indices $\mu, \lambda$. Transposing them annihilates diagonal Hartree matrix elements $(11|00)$ that should equal $1$.
   - *Counterexample & repair*: `FockSlaterCondon.erratum_line686_cross_spin_transpose` (`Np = 1, Nb = 2`, `erratumIntegrals2`); repaired using Mulliken pairing in `FockPerturbation.fockTwoBody`.

3. **Singlet/triplet sign swap and $\widehat{S}^2$ eigenvalue (`LR_Kahler_v2.tex`, Section 4.1, lines 712, 720, and Appendix A.1, lines 1029–1035)**
   - *Source text*: Line 712 states that under the orbital ordering in the unnumbered display equations at lines 708–709 ($\Phi_\alpha^{(0)}$ ending in $\phi_{N_{\rm p}+1}^{\alpha,0} \wedge \phi_{N_{\rm p}}^{\beta,0}$, $\Phi_\beta^{(0)}$ ending in $\phi_{N_{\rm p}}^{\alpha,0} \wedge \phi_{N_{\rm p}+1}^{\beta,0}$), $\Psi_{\rm S}^{(0)} := (\Phi_\alpha^{(0)} - \Phi_\beta^{(0)})/\sqrt{2}$ is a singlet ($\widehat{S}^2 = 0$) and $\Psi_{\rm T}^{(0)} := (\Phi_\alpha^{(0)} + \Phi_\beta^{(0)})/\sqrt{2}$ is a triplet in the $\widehat{S}^2 = 3/4$ sector (the $\widehat{S}^2 = 3/4$ value is repeated at line 720 and in Appendix A.1 at line 1035, whereas Appendix A.1 lines 1029–1035 use the correct $(+)$/$(-)$ singlet/triplet signs).
   - *Note*: First, with $\phi_{N_{\rm p}+1}^{\alpha,0}$ preceding $\phi_{N_{\rm p}}^{\beta,0}$ in $\Phi_\alpha^{(0)}$ and $\phi_{N_{\rm p}}^{\alpha,0}$ preceding $\phi_{N_{\rm p}+1}^{\beta,0}$ in $\Phi_\beta^{(0)}$, swapping spin flips produces an extra antisymmetry minus sign, so $(\Phi_\alpha^{(0)} + \Phi_\beta^{(0)})/\sqrt{2}$ is the singlet ($\widehat{S}^2 = 0$) and $(\Phi_\alpha^{(0)} - \Phi_\beta^{(0)})/\sqrt{2}$ is the triplet; cf. Section 5.2 (unnumbered display equation at line 972), where ordering $\phi_2^{\beta,0}\phi_3^{\alpha,0}$ in the second determinant restores $(+)$ for triplet and $(-)$ for singlet. Second, a spin-$1$ triplet has eigenvalue $S(S+1) = 1 \cdot 2 = 2$, whereas $3/4$ corresponds to spin $1/2$.
   - *Counterexample & repair*: `FockSlaterCondon.erratum_line712_swapped_singlet_triplet_and_spin_sq` (`Np = 1, Nb = 2`); repaired in `FockSpinSector.fciSinglet0`, `FockSpinSector.fciTriplet0`, `FockSpinSector.fockSpinSq_fciSinglet0`, and `FockSpinSector.fockSpinSq_fciTriplet0`.

4. **Spurious ground-state energy term in $\omega_i^{\mathrm{FCI},(0)}$ (`LR_Kahler_v2.tex`, Appendix A.1, line 1026)**
   - *Source text*: Line 1026 states $\omega_i^{{\rm FCI},(0)} = 2\sum_{j=1}^{N_{\rm p}} \varepsilon_j^0 + \varepsilon_{N_{\rm p}+1}^0 - \varepsilon_{N_{\rm p}}^0$.
   - *Note*: The excitation energy $\omega_i^{\mathrm{FCI}}(0) = E_i^{\mathrm{FCI}}(0) - E_0^{\mathrm{FCI}}(0)$ cancels $E_0^{(0)} = 2\sum_{j=1}^{N_{\rm p}} \varepsilon_j^0$, leaving $\varepsilon_{N_{\rm p}+1}^0 - \varepsilon_{N_{\rm p}}^0$ as in line 726.
   - *Counterexample & repair*: `FockSlaterCondon.erratum_line1026_zero_order_excitation_energy` (`Np = 1, Nb = 2`); repaired in `FockExcitation.fciFirstExcitationEnergy0`.

5. **Sign reversals in Appendix A.1 formula for $\omega_{\rm T}^{\mathrm{FCI},(1)}$ (`LR_Kahler_v2.tex`, Appendix A.1, lines 1048–1049)**
   - *Source text*: Lines 1048–1049 write $\omega_{\rm T}^{\mathrm{FCI},(1)} = \sum_{j=1}^{N_{\rm p}-1}(N_{\rm p}+1,N_{\rm p}+1||j,j)_{\beta\beta} + \sum_{j=1}^{N_{\rm p}}(N_{\rm p},N_{\rm p}||j,j)_{\beta\beta} - \sum_{j=1}^{N_{\rm p}}(N_{\rm p}+1,N_{\rm p}+1|j,j)_{\beta\alpha} - \sum_{j=1}^{N_{\rm p}}(N_{\rm p},N_{\rm p}|j,j)_{\beta\alpha} - (N_{\rm p}+1,N_{\rm p}|N_{\rm p},N_{\rm p}+1)_{\alpha\beta}$.
   - *Note*: Subtracting line 1043 from line 1042 gives $-\sum_{j=1}^{N_{\rm p}-1}(N_{\rm p},N_{\rm p}||j,j)_{\beta\beta}$ (noting the $j = N_{\rm p}$ term vanishes) and $+\sum_{j=1}^{N_{\rm p}}(N_{\rm p}+1,N_{\rm p}+1|j,j)_{\beta\alpha}$, matching Eq. (41) (`lines 730–733`).
   - *Counterexample & repair*: `FockSlaterCondon.erratum_lines1048_1049_triplet_sign_flips` (`Np = 1, Nb = 2`, giving `-1` vs. `+1`); repaired in `FockExcitation.fciTripletFirstOrder`.

6. **Set-union index collapse on double excitations in $\omega^{\mathrm{CP-UHF},(0)}$ (`LR_Kahler_v2.tex`, Section 4.2, line 783)**
   - *Source text*: Line 783 writes $\omega_{[I_\alpha,A_\alpha],[I_\beta,A_\beta]}^{{\rm CP-UHF},(0)} = \sum_{a \in A_\alpha \cup A_\beta} \varepsilon_a^0 - \sum_{i \in I_\alpha \cup I_\beta} \varepsilon_i^0$.
   - *Note*: Taking set unions merges identical orbital indices from $\alpha$ and $\beta$ excitations (`1` instead of `2` for doubly-excited minimal `H_2`), rather than summing the $\alpha$ and $\beta$ contributions separately: $(\sum_{a \in A_\alpha} - \sum_{i \in I_\alpha}) + (\sum_{a \in A_\beta} - \sum_{i \in I_\beta})$.
   - *Counterexample & repair*: `CriticalPointUHFEnergies.erratum_line783_union_double_excitation` (`Np = 1, Nb = 2`); repaired in `CriticalPointUHFEnergies.cpUHF_excitation_energies_general`.

7. **Upper sum limit $N$ instead of $N_{\rm p}$ in $\gamma_{\sigma,[\emptyset,\emptyset]}^{(0)}$ (`LR_Kahler_v2.tex`, Appendix A.2, line 1059)**
   - *Source text*: Line 1059 defines $\gamma_{\alpha,[\emptyset,\emptyset]}^{(0)} := \sum_{j=1}^N \phi_j^{\alpha,0} {\phi_j^{\alpha,0}}^T$ and $\gamma_{\beta,[\emptyset,\emptyset]}^{(0)} := \sum_{j=1}^N \phi_j^{\beta,0} {\phi_j^{\beta,0}}^T$ where $N = 2 N_{\rm p}$.
   - *Note*: Each spin component has rank $N_{\rm p}$ rather than $N = 2 N_{\rm p}$ (cf. Section 4.2 line 776).
   - *Counterexample & repair*: `CriticalPointUHFEnergies.erratum_line1059_ground_trace_N` (`Np = 1, Nb = 2`, trace `2 ≠ 1`); repaired in `CriticalPointUHFBranches.gsConfig` and `uhfConfigProjector`.

8. **Virtual index range $\{N+1,\dots,N_{\rm b}\}$ instead of $\{N_{\rm p}+1,\dots,N_{\rm b}\}$ (`LR_Kahler_v2.tex`, Appendix A.2, line 1067)**
   - *Source text*: Line 1067 indexes $I_\sigma \subset \{1, \dots, N\}$ and $A_\sigma \subset \{N + 1, \dots, N_{\rm b}\}$ with $N = 2 N_{\rm p}$.
   - *Note*: With $N = 2 N_{\rm p}$, the virtual set $A_\sigma$ is empty in any minimal basis ($N_{\rm b} = 2 N_{\rm p}$), contradicting line 776 ($I_\sigma \subset \{1,\dots,N_{\rm p}\}$, $A_\sigma \subset \{N_{\rm p}+1,\dots,N_{\rm b}\}$).
   - *Counterexample & repair*: `CriticalPointUHFEnergies.erratum_line1067_virtual_index_range` (`Np = 1, Nb = 2`); repaired via `SzZeroConfig` in `FockSpinSector` and `CriticalPointUHFEnergies`.

9. **Truncated trace limits $N_{\rm p}$ instead of $N_{\rm b}$ in Appendix A.2 (`LR_Kahler_v2.tex`, Appendix A.2, lines 1070–1072)**
   - *Source text*: Lines 1070–1072 sum the four orbital indices $\kappa, \lambda, \mu, \nu$ from $1$ to $N_{\rm p}$ instead of $1$ to $N_{\rm b}$.
   - *Note*: Excited orbitals in $A_\sigma \subset \{N_{\rm p}+1,\dots,N_{\rm b}\}$ have indices strictly above $N_{\rm p}$, so truncating at $N_{\rm p}$ drops all excited-orbital two-electron contributions (`0 ≠ 1` on `erratumIntegrals2`), whereas lines 1073–1076 correctly evaluate the full $1 \le \kappa,\lambda,\mu,\nu \le N_{\rm b}$ trace.
   - *Counterexample & repair*: `CriticalPointUHFEnergies.erratum_lines1070_1072_trace_limit_Np` (`Np = 1, Nb = 2`); repaired in `CriticalPointUHFEnergies.cpUHFFirstOrderEnergy` and `cpUHFFirstOrderEnergy_betaHL_sub_gs`.
