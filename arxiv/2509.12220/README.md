# Formalization of `arXiv:2509.12220` — RELift: Learned Coarse-to-Fine Propagators for Time-Dependent PDEs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, operator
decompositions, deterministic approximation bounds, statistical generalization guarantees, spectral
subgrid expansions, evaluation metrics, neural tangent kernel properties, numerical discretization
results, and Vlasov–Poisson electron dynamics from:

- **Title:** RELift: Learned Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to
  Electron Dynamics
- **Authors:** Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu Ren, Alec Dektor, Michael W. Mahoney,
  Harish S. Bhat, and Chao Yang
- **Source:** `arXiv:2509.12220v2` (`2026-03-13` revision; Sections II–VII and Appendices A–H)
- **Package modules:** 11 concrete Lean 4 modules under `Papers/arxiv_2509_12220/`

All declarations live in `namespace Papers.arxiv_2509_12220` and build cleanly against `Mathlib`,
`TauCeti`, `cslib`, and `PaperLib`. Empirical neural-network training curves, GPU wall-clock timings,
architecture hyperparameter tables, and experimental test-error figures/plots in the source
document do not constitute mathematical definitions or theorems and lie outside mathematical theorem
scope.

## Formalization Notes

During formalization of `arXiv:2509.12220` (`2026-03-13` revision), two minor display/formula
imprecisions and one standard measure-theoretic regularity omission in the appendices were
identified and addressed with exact proofs under standard Lean axioms; no compiled numbered
theorems required omission:

- **Appendix A — Subgrid vorticity advection expansion (Appendix A: Intuition on approximate
  space-time separability and memory, `main.tex:2824–2829`):** The paper splits the two-dimensional periodic vorticity
  $\omega = \omega_< + \omega_>$ into low- and high-wavenumber components via orthogonal Fourier
  projectors $\Pi_<, \Pi_>$ and writes the high-wavenumber evolution equation as
  $$\partial_t \omega_> = \nu \Delta \omega_> + \Pi_> B(\omega_<, \omega_<) + \Pi_> B(\omega_<, \omega_>) + \Pi_> B(\omega_>, \omega_>),$$
  where $B(\omega_1, \omega_2) = -((\nabla^\perp (-\Delta)^{-1} \omega_1) \cdot \nabla \omega_2)$.
  Because $B$ is bilinear and non-symmetric, expanding $\Pi_> B(\omega_< + \omega_>, \omega_< + \omega_>)$
  yields four terms and retains the omitted cross-scale term $\Pi_> B(\omega_>, \omega_<)$ (advection
  of large-scale vorticity $\omega_<$ by small-scale velocity $\mathbf{u}_>$), which does not
  vanish identically even when $\omega_<$ and $\omega_>$ have disjoint Fourier supports.
  - **Repaired four-term identities:** `Papers.arxiv_2509_12220.fourierHighProj_vorticityAdvection_four_term`,
    `Papers.arxiv_2509_12220.fourierHighProj_viscous_vorticity_four_term`, and the abstract
    operator identity `Papers.arxiv_2509_12220.abstract_subgrid_four_term_expansion` prove the
    exact identity including $\Pi_> B(\omega_>, \omega_<)$.
  - **Constructive counterexample (`0` custom axioms):**
    `Papers.arxiv_2509_12220.subgrid_vorticity_three_term_counterexample` exhibits the smooth,
    real-valued, mean-zero $[0, 1]^2$-periodic trigonometric polynomials
    `counterexampleLowVorticity` ($\cos(2\pi x)$, modes $(\pm 1, 0)$ with $|k| = 1 \le k_c = 1$)
    and `counterexampleHighVorticity` ($\cos(4\pi y)$, modes $(0, \pm 2)$ with $|k| = 2 > k_c = 1$)
    and proves that the three-term formula differs from $\Pi_> B(\omega, \omega)$ both in Fourier
    coefficients and pointwise in physical space at $(x, y) = (1/8, 1/16)$.
- **Appendix C — 2D wave leapfrog CFL expression (Appendix C: Dataset generation,
  `main.tex:3108`):** The inline text writes $\mathrm{CFL} = c\,\Delta t \sqrt{2} < 1$,
  omitting the spatial grid-spacing denominator $h$. The formalization proves the exact
  grid-normalized stability theorem `Papers.arxiv_2509_12220.waveLeapfrogEnergy2D_nonneg_of_cfl`
  under $\frac{c\,\Delta t}{h}\sqrt{2} \le 1$, verifies the Appendix C fine-grid setting
  ($c = 0.5$, $\Delta t = 0.01$, $h = 1/128$) in
  `Papers.arxiv_2509_12220.waveLeapfrog_cfl_fine_grid`, and provides constructive checkerboard
  counterexamples (`Papers.arxiv_2509_12220.waveLeapfrogEnergy2D_cfl_counterexample` on $2 \times 2$
  and `Papers.arxiv_2509_12220.waveLeapfrogEnergy2D_cfl_counterexample_unitSquare` on $256 \times 256$
  with $h = 1/256$) showing that $c\,\Delta t \sqrt{2} < 1$ alone does not ensure discrete energy
  nonnegativity.
- **Appendix E — Uniform generalization bound regularity hypotheses (Appendix E: One–step test
  error generalization, `main.tex:3156–3241`, Eq. (30)):** The informal derivation in Appendix E
  takes a uniform supremum $\Phi(S) := \sup_{\theta \in \Theta} (\mathcal{R}(\theta) - \widehat{\mathcal{R}}_m(\theta))$
  and empirical Rademacher supremum $\widehat{\mathfrak{R}}_m(\mathcal{F})$ over a parameter
  space $\Theta$ without stating measurability or separability assumptions. To ensure Borel
  measurability of these uncountable suprema on the product space `Fin m → AvgL1Grid N_f`,
  `Papers.arxiv_2509_12220.relift_one_step_generalization_bound` (and its pointwise variant
  `Papers.arxiv_2509_12220.relift_one_step_generalization_bound_of_forall`) includes standard
  Borel measurability (`Measurable`) for $P_f, P_c, P, N_\theta$ together with second-countable
  parameter continuity (`SecondCountableTopology Θ`, `ContinuousOn (fun θ ↦ N θ w) Θ_set`), which
  holds for Euclidean neural-network parameter spaces $\Theta \subseteq \mathbb{R}^P$ and is
  inhabited by `Papers.arxiv_2509_12220.exists_relift_generalization_witness`. When `Θ_set` is
  countable, `Papers.arxiv_2509_12220.relift_one_step_generalization_bound_countable` establishes
  the same bound assuming measurability alone without topological or continuity hypotheses.

## Module Structure

| Module | File | Source Sections | Key Formalized Content |
| :--- | :--- | :--- | :--- |
| `Papers.arxiv_2509_12220.Defs` | `Papers/arxiv_2509_12220/Defs.lean` | §II, §IV–V | `AvgL1Grid`, `subsampleCLM`, `spatialDecimation2D` ($\|P\| = s^2$, `spatialDecimation2D_gridSample_unitSquareGridPts`), `expPropagator` (`TauCeti.Semigroups` & `isClassicalSolution_expPropagator`), `phase1Loss`, `phase2Loss`, `exists_lift_propagator_noncomm`, `exists_expPropagator_lift_noncomm`, `effectivePropagator`, `rollout`, `storageRatio_four_downsampling` |
| `Papers.arxiv_2509_12220.LinearModalPDE` | `Papers/arxiv_2509_12220/LinearModalPDE.lean` | §IV, App. A, C | Periodic 2D heat & wave modal evolution, high-mode decay & timescale cutoff, integrating-factor Duhamel step, 2D wave PDE verification (`waveMode2D_pde_eq`), leapfrog energy conservation, CFL nonnegativity & `waveLeapfrogEnergy2D_cfl_counterexample_unitSquare`, orthogonal Fourier projectors `lowModeProj` / `highModeProj` |
| `Papers.arxiv_2509_12220.NeuralLiftAndArchitectures` | `Papers/arxiv_2509_12220/NeuralLiftAndArchitectures.lean` | §II–III, §VI.A, App. B | Feedforward neural lift `annLift` with ReLU (`Real.relu`) and GELU (`Real.gelu`, `lipschitzWith_gelu`) Lipschitz bounds, EDSR residual scaling (`edsrResidualStep`), spectral convolution & 2D unitary DFT block (`spectralConvLayer`, `spectralConvSpatial2D`, `spectralBlock2D`), 2D pixel shuffle (`pixelShuffle2D`, `isometry_pixelShuffle2D_avgL1`) |
| `Papers.arxiv_2509_12220.SubgridVorticity` | `Papers/arxiv_2509_12220/SubgridVorticity.lean` | App. A | 2D periodic Biot–Savart vorticity advection (`biotSavart_divergence_free`), four-term subgrid expansions (`fourierHighProj_vorticityAdvection_four_term`, `fourierHighProj_viscous_vorticity_four_term`), and constructive three-term counterexample (`subgrid_vorticity_three_term_counterexample`) |
| `Papers.arxiv_2509_12220.MetricsAndNTK` | `Papers/arxiv_2509_12220/MetricsAndNTK.lean` | §IV.B, App. D, H | `relativeL2Error`, `ssim`, `spectralMSE`, `spatialSpectralMSE` & 2D unitary DFT Parseval bound, `gridPearsonCorr` (`ProbabilityTheory.pearsonCorr`), layer-restricted NTK (`layerNTK`: symmetry, PSD, PD iff linearly independent, rank-collapse `not_layerNTK_posDef_of_lt`, trace/eigenvalue sum, eigenvalue nonnegativity) |
| `Papers.arxiv_2509_12220.LocalErrorAnalysis` | `Papers/arxiv_2509_12220/LocalErrorAnalysis.lean` | §VI.A–C | Coarse timestep selection (`coarse_truncation_le_of_dt_le`), forward Euler consistency (`eulerPropagator`), one-step error decomposition (`stepError_le_stepErrorA_add`), localized $\nu$-substepped error reduction (`norm_substep_error_le`, `norm_substep_error_contractionSemigroup_le`, `exists_norm_substep_error_witness`) |
| `Papers.arxiv_2509_12220.RolloutStability` | `Papers/arxiv_2509_12220/RolloutStability.lean` | §VI.B–D | Difference-quotient Lipschitz characterizations, `lipschitzOnWith_effectivePropagator`, $n$-step global rollout error bounds (`relift_rollout_error_le_on`, `exact_sub_relift_rollout_le_on_of_fine_consistency`), contractive vs. expansive regimes, joint non-vacuity witness |
| `Papers.arxiv_2509_12220.Generalization` | `Papers/arxiv_2509_12220/Generalization.lean` | §VI, App. E | Per-instance loss `oneStepLoss`, `populationRisk`, `empiricalRisk`, unbiasedness, exact $1/m$ variance scaling, and uniform Rademacher symmetrization (`integral_genDeviation_le_two_mul_popRad`) |
| `Papers.arxiv_2509_12220.GeneralizationPAC` | `Papers/arxiv_2509_12220/GeneralizationPAC.lean` | §VI, App. E | McDiarmid bounded-differences concentration for risk deviation and empirical Rademacher complexity, parameter-space PAC bounds (`relift_one_step_generalization_bound`, `relift_one_step_generalization_bound_countable`), and intended-domain neural lift witness |
| `Papers.arxiv_2509_12220.VlasovPoisson` | `Papers/arxiv_2509_12220/VlasovPoisson.lean` | §VII | Multi-species collisionless Vlasov transport (`PaperLib.Analysis.KineticTransport.VlasovPoisson`), 1D Gauss's law & Fourier Poisson $1/|k|$ decay, velocity moments & positive-semidefinite pressure tensor + Maxwellian PD witness, Boltzmann entropy conservation |
| `Papers.arxiv_2509_12220.LaxWendroffAndPlasma` | `Papers/arxiv_2509_12220/LaxWendroffAndPlasma.lean` | App. F–G | Periodic second-order Lax–Wendroff mass conservation, quadratic exactness, `RiemannSolver` stencil bridge, discrete $L^2$ dissipation, sharp $|\nu| \le 1$ CFL stability, 1D1V initial distributions (`ionMaxwellBoltzmann`, `normalizedRandomCosineInit` + `vpPhaseSpaceBox` witness, `twoStreamInit`), plasma period ratio $T_i / T_e = \sqrt{m_i / m_e}$ |

## Source & Attribution

- **Paper Title:** RELift: Learned Coarse-to-Fine Propagators for Time-Dependent PDEs with
  Applications to Electron Dynamics
- **Authors:** Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu Ren, Alec Dektor, Michael W. Mahoney,
  Harish S. Bhat, and Chao Yang
- **Copyright:** Original paper copyright (c) 2026 the author(s)
- **arXiv URL & Revision:** <https://arxiv.org/abs/2509.12220> (`arXiv:2509.12220`, `2026-03-13`
  revision)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties (§5):** This adapted work is provided on an "as-is" basis without
  warranties or representations of any kind, express or implied (see Section 5 of the CC BY 4.0
  Legal Code).
- **Adaptation Notice:** This repository contains an AI-generated Lean 4 formalization adapting and
  translating the mathematical statements and proofs of `arXiv:2509.12220` into machine-checked
  Lean 4 code.
- **No Endorsement:** No endorsement, sponsorship, or approval by the original authors is implied.
