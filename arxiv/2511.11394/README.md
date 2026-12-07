# Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, equations, identities, inequalities, and
reductions in Bruno Mera and Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through Coupling
to a Markovian Bath*, `arXiv:2511.11394v2` (source file `arxiv_v2.tex`; Phys. Rev. Lett. 137,
046601 (2026)).

## Source & Attribution

- **Title**: *Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath*
- **Author(s)**: Bruno Mera, Tomoki Ozawa
- **Copyright**: Copyright © 2026 Bruno Mera, Tomoki Ozawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11394 (`arXiv:2511.11394v2`, source file `arxiv_v2.tex`); DOI: https://doi.org/10.1103/d766-sns5; Phys. Rev. Lett. 137, 046601 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Simulation Notes

All declarations live in `namespace Papers.arxiv_2511_11394` and are verified with zero `sorry`s
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical time-integration
plots in Figures 1–3 (`energies.pdf`, `dirichlet_energy_exact_vs_approx.pdf`,
`metric_curvature_difference_t0_Tshort.pdf`) are empirical simulation curves; all analytical
equations, initial-state properties, exact Chern number $\mathcal{C}(-1/2) = 1$, hopping-energy
bounds, and the extended Hubbard Dirichlet coupling integral ($\lambda_{\mathrm{D}} \simeq 1.183$,
$1.1825 < \lambda_{\mathrm{D}} < 1.1835$) associated with those figures are formalized and proved.

## Module Map

- `Papers/arxiv-2511.11394.lean`: top-level umbrella module re-exporting all modules of the paper.
- `Papers/arxiv-2511.11394/Defs.lean`: core definitions of Slater-determinant projectors
  (`IsSlaterProjector`, `IsRankSlaterProjector`), matrix commutator (`matrixComm`), complementary
  projector (`complProjector`), Grassmannian tangent projection (`grassmannianProj`), Grassmannian
  tangent space (`grassmannianTangentSpace`), Hartree-Fock mean-field potential
  (`meanFieldPotential`), energy (`hartreeFockEnergy`, `hartreeFockEnergyReal`), single-particle
  Hamiltonian (`hartreeFockHamiltonian`), Ohmic bath spectral density (`ohmicSpectralDensity`,
  `ohmicSpectralSuperoperator`), dissipation rate (`dissipationRate`), Hamiltonian and metriplectic
  flow vector fields (`hamiltonianFlowRHS`, `metriplecticFlowRHS`), Hartree-Fock critical set
  (`hartreeFockCriticalSet`), Brillouin-zone integral and coordinate partial derivatives
  (`bzIntegral`, `IsBZPeriodic`, `partialDeriv`, `partialDeriv2`, `matrixPartialDeriv`,
  `matrixPartialDeriv2`), positive-definite $2 \times 2$ metric predicate (`IsPosDefMetric2`),
  momentum-space overlap form factor (`formFactor`), Dirichlet coupling (`dirichletCoupling`),
  quantum metric (`quantumMetricEntry`, `quantumMetricMatrix`, `anisotropicMetricTrace`,
  `bzQuantumMetric`), Berry curvature (`berryCurvatureDensity`, `bzBerryCurvature`), Dirichlet
  energy (`dirichletEnergyDensity`, `bzDirichletEnergy`), Chern number (`bzChernNumber`), kinetic
  and Hartree-Fock energy functionals (`bzKineticEnergy`, `bzExactHartreeFockEnergy`,
  `bzApproxHartreeFockEnergy`), anisotropic Laplacian (`anisotropicLaplacian`,
  `bzAnisotropicLaplacian`), functional derivative (`bzRescaledApproxFunctionalDeriv`,
  `bzApproxFunctionalDeriv`), harmonic band predicate (`IsBZHarmonicBand`), ideal Chern band
  predicate (`IsBZIdealChernBand`), two-band Bloch projector (`blochProjector`), massive Dirac
  model (`massiveDiracVec`, `massiveDiracHamiltonian`, `massiveDiracInitialVec`),
  Landau-Lifshitz-Gilbert flow (`vecLaplacian`, `rescaledLLGEffectiveField`, `llgEffectiveField`,
  `bzLLGEffectiveField`, `llgRHS`), and extended Hubbard interaction (`extendedHubbardPotential`,
  `extendedHubbardIsotropicProfile`).
- `Papers/arxiv-2511.11394/MetriplecticFlow.lean`: Grassmannian tangent projection decomposition
  $\Pi_P(X) = [P, [P, X]] = (1 - P) X P + P X (1 - P)$, Hilbert-Schmidt orthogonal projection onto
  $T_P\mathrm{Gr}$, Markovian cutoff limit $\omega_c \to \infty$ of the Ohmic bath spectral
  density, exchange symmetry and Hermiticity of the Hartree-Fock mean-field potential $V(P)$,
  chain-rule derivative $\frac{d H_S}{d t} = \mathrm{tr}[\frac{\partial H_S}{\partial P}
  \frac{d P}{d t}]$ with $\frac{\partial H_S}{\partial P} = T + V(P)$, equivalence of the
  time-dependent Hartree-Fock equation (`eq:tdHF`) and Hamiltonian flow (`eq:hamflow`),
  particle-number conservation and Slater idempotency tangency along trajectories, Lyapunov
  monotonic energy decrease $\frac{d H_S}{d t} = -\gamma\,\mathrm{tr}[\Pi_P(\frac{\partial
  H_S}{\partial P})^2] \le 0$ (`eq: Lyapunov`) and global `AntitoneOn` monotonicity along the
  metriplectic flow (`eq: metriplectic`), characterization of the Hartree-Fock critical set via
  $\Pi_P(X) = 0 \iff [P, X] = 0$, and second-quantized Fock-space Slater-determinant energy
  identity $\langle \Psi, \widehat{H}_S \Psi \rangle = H_S(P)$.
- `Papers/arxiv-2511.11394/BandGeometry.lean`: small-$\mathbf{q}$ expansion of the projector
  overlap form factor $\mathrm{tr}[P(\mathbf{k}) P(\mathbf{k} - \mathbf{q})]$ ($\mathbf{q}^0$
  constant rank, $\mathbf{q}^1$ vanishing derivative, and $\mathbf{q}^2$ second-derivative
  identity $\mathrm{tr}(P\,\partial_i \partial_j P) = -\mathrm{tr}(\partial_i P\,\partial_j P)$),
  anisotropic polar integral reduction `eq:HS` $\to$ `eq:hsapprox`, pointwise anisotropic
  quantum-geometric trace inequality $\mathrm{tr}_h(g) \ge |F_{12}|$, global topological bound
  $E_{\mathrm{D}}(P) \ge \pi |\mathcal{C}(P)|$, global optimality of ideal Chern bands in a fixed
  Chern sector, $C^2$ ideal $\Rightarrow$ harmonic implication, and symmetry and positive
  semidefiniteness of the Brillouin-zone-integrated quantum metric $\bar{g}_{ij}$ (`eq:hij`).
- `Papers/arxiv-2511.11394/DirichletRelaxation.lean`: periodic integration by parts on
  $\mathrm{BZ}^2 = [0, 2\pi]^2$, anisotropic Green's identity, positive rescaling invariance
  $h \mapsto c h$ of $E_{\mathrm{D}}(P)$, and Gateaux and smooth time-dependent functional
  derivatives establishing $(2\pi)^2 \frac{\delta H_S}{\delta P(\mathbf{k})} = \lambda_T
  T(\mathbf{k}) - \lambda_{\mathrm{D}} \Delta_h P(\mathbf{k})$.
- `Papers/arxiv-2511.11394/ExactHartreeFockFlow.lean`: exact (non-small-$\mathbf{q}$) lattice
  Hartree-Fock exchange potential $V_{\mathrm{ex}}[v, P]$ and functional derivative
  $\frac{\delta H_S}{\delta P}$ for `eq:HS`, Gateaux and smooth time-dependent chain rule,
  Lyapunov dissipation and `AntitoneOn` monotonicity along the exact metriplectic flow
  (`eq: metriplectic-flow-Chern`), and a concrete strictly dissipative extended Hubbard witness.
- `Papers/arxiv-2511.11394/HarmonicChernFlow.lean`: equivalence of the generalized Landau level
  (harmonic band) conditions $Q(\Delta_h P)P = 0 \iff [P, \Delta_h P] = 0 \iff \Pi_P(\Delta_h P) =
  0$, Grassmannian Euler-Lagrange stationarity characterization via unitary conjugation variations
  $P_s(\mathbf{k}) = e^{is A(\mathbf{k})} P(\mathbf{k}) e^{-is A(\mathbf{k})}$, integrated
  Lyapunov dissipation and `AntitoneOn` monotonicity in the dominant-Dirichlet regime
  ($\lambda_T = 0$, $\lambda_{\mathrm{D}} > 0$), and topological conservation of the Chern number
  $\mathcal{C}(P(b)) = \mathcal{C}(P(a))$ along smooth $2\pi$-periodic Slater-projector evolutions.
- `Papers/arxiv-2511.11394/MassiveDiracLLG.lean`: two-band Bloch projector parametrization
  $P(\vec{n}) = \frac{1}{2}(I + \vec{n} \cdot \vec{\sigma})$ via `TauCeti.pauli`, idempotency iff
  $\vec{n} \cdot \vec{n} = 1$, nonvanishing spectral gap of the massive Dirac model at $M = -1/2$,
  lower-band initial Slater projector, calculus-linked equivalence of the two-band metriplectic PDE
  with the Landau-Lifshitz-Gilbert equation (`eq: LLG equation`) $\partial_t \vec{n} = -\vec{n}
  \times \vec{h} + \gamma\,\vec{n} \times (\vec{n} \times \vec{h})$, conservation of
  $|\vec{n}|^2 = 1$, Bloch-vector formulas for $E_T$, $g_{ij}$, $F_{12}$, $E_{\mathrm{D}}$, and
  $\mathcal{C}$, unit-sphere hopping energy bounds, quartic Taylor error bound for the extended
  Hubbard interaction, and exact analytical evaluation of the extended Hubbard Dirichlet coupling
  integral $\lambda_{\mathrm{D}} = \frac{1}{4\pi}(\frac{U + 4V}{4} Q^4 - \frac{V}{6} Q^6)$ with
  sharp enclosure $1.1825 < \lambda_{\mathrm{D}} < 1.1835$ at $(U, V, Q) = (8, 3/4, \pi/2)$.
- `Papers/arxiv-2511.11394/MassiveDiracHomotopy.lean`: nonvanishing spectral gap for
  $M \notin \{-2, 0, 2\}$, exact massive Dirac Berry curvature formula, Bloch-sphere homotopy
  invariance of $\mathcal{C}(P(\vec{n}))$, vanishing Chern number $\mathcal{C}(M) = 0$ for
  $M < -2$, and constancy of $\mathcal{C}(M)$ on $(-2, 0)$.
- `Papers/arxiv-2511.11394/MassiveDiracChern.lean`: exact topological jump $\Delta\mathcal{C} = 1$
  across $M = -2$ proving $\mathcal{C}(M) = 1$ for all $M \in (-2, 0)$ (in particular
  $\mathcal{C}(-1/2) = 1$), together with concrete non-vacuity witnesses at $M = -1/2$.

## Formalization Notes

None.
