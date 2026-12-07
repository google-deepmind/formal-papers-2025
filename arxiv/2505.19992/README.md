# Robust Feedback Control of Collisional Plasma Dynamics in Presence of Uncertainties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Albi, Giacomo Dimarco, Federica Ferrarese, and Lorenzo Pareschi,
*Robust feedback control of collisional plasma dynamics in presence of uncertainties*
(`arXiv:2505.19992v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Robust feedback control of collisional plasma dynamics in presence of uncertainties*
- **Author(s)**: Giacomo Albi, Giacomo Dimarco, Federica Ferrarese, Lorenzo Pareschi
- **Copyright**: Copyright © 2025 Giacomo Albi, Giacomo Dimarco, Federica Ferrarese, Lorenzo Pareschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19992 (`arXiv:2505.19992v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Boundary

All proofs in `Papers/arxiv-2505.19992/` are checked under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`):

- **Formalized analytical & numerical framework (`arXiv:2505.19992v2`)**:
  - **Section 1 & Section 2.1 (`VlasovBGKModel.lean`)**: 2D orthogonal magnetic cross-product
    $\mathbf{v}_\perp \times \mathbf{B}_{\mathrm{ext}}$, Lorentz force, self-consistent collisional
    Vlasov–Poisson–BGK residual, macroscopic moments $(\rho, \mathbf{U}, T)$, normalized 2D
    Maxwellian equilibrium $\mathcal{M}[\rho, \mathbf{U}, T]$, conservation of mass, momentum,
    and kinetic energy for both the BGK operator $\mathcal{Q}(f)$ and the exponential relaxation
    step $f_N^* = e^{-\nu h} f_N^n + (1 - e^{-\nu h})\mathcal{M}_N^n$, exact solution of the
    nonlinear BGK collision initial-value problem, linear and variance-augmented moment running
    costs $\mathcal{D}$, expectation and worst-case risk operators $\mathcal{P}$, and the
    introductory and Section 2.1 continuous control functionals $\mathcal{J}$.
  - **Section 2.2 & Section 4.1.1 (`StochasticCollocation.lean`, `ParticleTransport.lean`)**:
    differentiability-guarded electrostatic Poisson coupling and Gauss's divergence law
    $\mathrm{div}\,\mathbf{E} = \rho - 1$, uncertainty expectation $\mathbb{E}[\varphi]$ and
    variance $\sigma^2[\varphi]$ identified with `ProbabilityTheory.variance`, discrete stochastic
    collocation sums and probability measures (Algorithm 1) with $L^p$ integrability, polynomial
    exactness and geometric Bernstein-ellipse spectral convergence of Gauss–Legendre quadrature,
    $L^\infty$ collocation error diagnostic $\mathrm{err}_{N_z}(T)$, global PIC empirical
    phase-space measure, cell-wise PIC moments $(\tilde{\rho}_j^n, \tilde{\mathbf{U}}_j^n,
    \tilde{T}_j^n)$, DSMC Bernoulli–Gaussian collision jump law matching the BGK exponential
    relaxation step in expectation, continuous Lorentz characteristic ODE and magnetic work-free
    identity, and the semi-implicit Filbet–Jin scheme with closed-form inversion, zero-field
    kinetic-energy contraction, and $\mathcal{O}(h^2)$ discrepancy relative to the modified
    explicit scheme.
  - **Section 3 (`InstantaneousControl.lean`)**: modified explicit-velocity integrator, ensemble
    particle mean, discrete one-step cost functional $\mathcal{J}^{h,N}$ under the parameter
    rescaling $(\alpha_x, \beta_x, \gamma, \nu) \mapsto (\alpha_x/h, \beta_x/h, \gamma h, \nu/h)$
    for $L^2(\Omega_z)$ random states and $z$-dependent targets $\hat{y}(t, z)$, separable
    quadratic decomposition, closed-form box-projected particle feedback control $B_m \in [-M, M]$
    (Proposition 1), augmented-Lagrangian KKT characterization, worst-case specialization,
    continuous-time limit $h \to 0$, and cell-wise weighted spatial averaging $\hat{B}_k$ with
    admissibility and sub-optimality guarantees.
  - **Appendix A & Section 4 (`CellControlComparison.lean`, `BenchmarkDiagnostics.lean`)**:
    cell-averaged discrete cost functional $\mathcal{J}_k^{N,h}$, closed-form cell-wise feedback
    control $B_k \in [-M, M]$ (Proposition 2), single-cell and multi-cell box optimality, KKT
    characterization, continuous-time $h \to 0$ limit, Jensen quadratic-denominator comparison,
    single-particle cell coincidence, strict sub-optimality of cell-constant controls under
    heterogeneous particle feedback, 2D Sod shock tube and Kelvin–Helmholtz initial data with exact
    macroscopic moment recovery, boundary thermal energy and worst-case temperature diagnostics,
    smooth Poisson potential instantiation, and multi-regime witnesses under the Section 4
    numerical parameters.
- **Empirical simulation plots**: Section 4 and Appendix A display numerical simulation figures
  illustrating the behavior of the schemes on 2D meshes; those plots present numerical outputs of
  the algorithms and diagnostics formalized above rather than additional mathematical claims.

## Module Map

| Source (`arXiv:2505.19992v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2.1 (Vlasov–Poisson–BGK equations and continuous control objective) | `Papers/arxiv-2505.19992/VlasovBGKModel.lean` | `orthogonalCrossB`, `lorentzForce`, `vlasovBGKResidual`, `chargeDensity`, `meanVelocity`, `temperature`, `localMaxwellian`, `bgkOperator`, `relaxationStep`, `moments_localMaxwellian`, `bgkOperator_conserves_moments`, `relaxationStep_conserves_moments`, `hasDerivAt_relaxationStep_eq_bgkOperator`, `linearDiscrepancyD`, `momentFunctional`, `momentVarianceFunctional`, `runningCostD`, `statOperator`, `expectationOperator`, `worstCaseOperator`, `introControlObjective`, `continuousControlObjective` |
| Section 2.2 (Poisson coupling, uncertainty moments, Algorithm 1) & Section 4.1.1 (collocation error diagnostic) | `Papers/arxiv-2505.19992/StochasticCollocation.lean` | `IsPoissonPotential`, `poisson_divergence_eq`, `uncertaintyExpectation`, `uncertaintyVariance`, `uncertaintyVariance_eq_variance`, `scExpectation`, `scVariance`, `scMeasure`, `isProbabilityMeasure_scMeasure`, `memLp_scMeasure`, `gaussLegendreCollocationExpectation`, `gaussLegendreCollocation_exact_poly`, `abs_integral_sub_gaussLegendre_le_bernsteinEllipse`, `abs_expectation_sub_gaussLegendre_le_of_isUniform`, `scCollocationInfError`, `le_scCollocationInfError` |
| Section 2.2 (PIC/DSMC empirical moments, jump collision law, Filbet–Jin transport) | `Papers/arxiv-2505.19992/ParticleTransport.lean` | `empiricalPhaseMeasure`, `integral_empiricalPhaseMeasure`, `discrCellDensity`, `discrCellMeanVelocity`, `discrCellTemperature`, `empiricalCellVelMeasure`, `discrCellMoments_eq_integral`, `dsmcCollisionVel`, `dsmcCollisionVel_expectation_eq_relaxation`, `IsLorentzCharacteristic`, `hasDerivAt_kineticEnergy_of_isLorentzCharacteristic`, `IsFilbetStep`, `filbetVel`, `filbetPos`, `isFilbetStep_iff`, `filbetVel_norm_sq_add_diff`, `filbetVel_norm_le_of_zero_field`, `filbetVel_sub_explicit_norm_le` |
| Section 3 (Proposition 1: instantaneous particle feedback control and cell interpolation) | `Papers/arxiv-2505.19992/InstantaneousControl.lean` | `explicitPosX`, `explicitPosY`, `explicitVelX`, `explicitVelY`, `particleMean`, `memLp_particleMean`, `discreteParticleCost`, `discreteCostFunctional`, `scaledDiscreteCostFunctional`, `scaled_particle_cost_eq_quad`, `particleDenominator`, `particleFeedbackControl`, `isMinOn_scaledDiscreteCostFunctional_iff`, `IsParticleControlKKT`, `isParticleControlKKT_iff`, `continuousParticleFeedbackControl`, `tendsto_particleFeedbackControl_zero`, `cellInterpolatedControl`, `cellInterpolatedControl_mem_Icc`, `cellInterpolatedControl_suboptimal` |
| Appendix A (Proposition 2: cell-wise feedback control and strategy comparison) | `Papers/arxiv-2505.19992/CellControlComparison.lean` | `cellAvg`, `cellDiscreteCost`, `scaledCellCostFunctional`, `scaled_cell_cost_eq_quad`, `cellDenominator`, `cellFeedbackControl`, `isMinOn_scaledCellCostFunctional_iff`, `isMinOn_sum_scaledCellCostFunctional_iff`, `IsCellControlKKT`, `isCellControlKKT_iff`, `continuousCellFeedbackControl`, `tendsto_cellFeedbackControl_zero`, `cellSx_add_Sv_le_particle_avg`, `cellSx_add_Sv_lt_particle_avg_of_ne`, `cellFeedbackControl_eq_particleFeedbackControl_of_singleton`, `cellConstControl_suboptimal_strict` |
| Section 4 (2D Sod shock tube, Kelvin–Helmholtz initial data, and boundary diagnostics) | `Papers/arxiv-2505.19992/BenchmarkDiagnostics.lean` | `sodInitialDensity`, `sodInitialTemp`, `sodInitialTempScaled`, `sodInitialDist`, `sodInitialDist_moments`, `kelvinInitialDensity`, `kelvinInitialTemp`, `kelvinInitialDist`, `kelvinInitialDist_moments`, `boundaryDensity`, `boundaryMeanVel`, `boundaryEnergy`, `boundaryTemp`, `boundary_centered_momentum_eq_zero`, `exists_worstCase_boundaryTemp_node`, `gl2Measure`, `witness_poisson_potential`, `witness_particleControl_three_regimes`, `witness_cell_vs_particle_strict_gap`, `witness_cellControl_three_regimes_worstCase`, `witness_sod_kelvin_and_filbet_dynamics` |
