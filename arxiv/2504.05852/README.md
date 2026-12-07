# Formalization of `arXiv:2504.05852v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorem, algorithms, Navier–Stokes energy
and filtering identities, and evaluation metrics in Nikolaj T. Mücke and Benjamin Sanderse,
*Physics-aware generative models for turbulent fluid flows through energy-consistent stochastic
interpolants* (`arXiv:2504.05852v1`). All formalized theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2504_05852`.

## Source & Attribution

- **Title**: *Physics-aware generative models for turbulent fluid flows through energy-consistent stochastic interpolants*
- **Author(s)**: Nikolaj T. Mücke, Benjamin Sanderse
- **Copyright**: Copyright © 2025 Nikolaj T. Mücke, Benjamin Sanderse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05852 (`arXiv:2504.05852v1`); arXiv cs.CE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verified mathematical content**:
  - **Stochastic interpolants and generative SDEs** (`StochasticInterpolant.lean`): Gaussian Brownian
    scaling `W_τ = √τ z` (`hasLaw_sqrt_mul_stdGaussian`, `hasLaw_sqrt_smul_euclideanStdGaussian`),
    `L²(P)` Wiener moments, temporal boundary schedules, Fourier schedule parameterization
    (Equation (15)), endpoint and joint pair laws (Equation (8)), coordinate and vector
    multi-Brownian Itô SDEs (Equation (9)), Markov and history-conditioned generative SDEs
    (Equation (7), Section 4.1), continuous and empirical drift-matching losses (Equation (10),
    Algorithm 1), and conditional-expectation `L²` optimality.
  - **Energy evolution, schedule losses, and Appendix B** (`EnergyConsistency.lean`): Theorem 3.1
    (pathwise Itô evolution and expected energy-rate formula), gradient and Laplacian identities
    for kinetic energy (Appendix B), energy discrepancy and Benamou–Brenier transport losses
    (Equations (14), (16)–(18), Section 3.2), literal vs. squared interpolant loss minimization
    and linear-schedule failure (`literalInterpolantLoss_ge_linear`,
    `linear_schedule_fails_energy_conservation`), linear-schedule transport optimality, Algorithm 2
    optimization loop schedule invariance, a non-trivial `d = 2` filtered Wiener witness, and
    formally verified counterexamples and repairs for minor statement discrepancies (see
    `## Formalization Notes` below).
  - **Schedule optimization smoothness and Armijo / Newton descent**
    (`InterpolantOptimization.lean`): `C^∞` smoothness of `empiricalInterpolantObjective` with
    respect to Fourier coefficients `(c_α, c_β)` (`contDiff_empiricalInterpolantObjective`), Armijo
    backtracking line search (`exists_armijo_step`, `armijoDescentStep_le`, `armijoDescentStep_lt`),
    steepest-descent (`-∇L`) and positive-definite damped-Newton (`-H⁻¹ ∇L`) search directions,
    monotone/strict epoch descent for Algorithm 2 (`interpolantOptimizationLoop_armijo_antitone`,
    `interpolantOptimizationLoop_steepest_strict_of_fderiv_ne_zero`,
    `interpolantOptimizationLoop_newton_strict_of_posDef_fderiv_ne_zero`), and a `d = 2`
    strict-descent witness (Section 3.2 Algorithm 2 and Section 4.2).
  - **Divergence-consistency, Poisson projection, and evaluation metrics** (`DivergenceConsistency.lean`):
    discrete divergence-free subspaces, periodic 2D staggered MAC face-averaging filter commutation
    (Appendix A.2), closed-form and gauge-invariant two-step Poisson projection equivalence with
    Hilbert orthogonal projection (Appendix A.2), projected generative steps (Equations (19a)–(19b)),
    explicit Euler–Maruyama and stochastic Heun SDE steps (`eulerMaruyamaSDEStep`, `heunSDEStep`,
    Section 4.3), deterministic and stochastic Algorithm 3 trajectory rollouts
    (`generatedTrajectoryRollout`, `stochasticTrajectoryRollout`) with samplewise divergence-freeness
    and measurability, and Appendix C metrics (MSE, grid kinetic energy with `1 / h⁴` quadrature
    scaling relation `gridKineticEnergy_eq_inv_pow_four_mul_quadrature`, `ℓ¹` rate of change,
    population and empirical Wasserstein-1 distance on kinetic-energy laws, and Pearson correlation
    crossing with a fair Rademacher product witness).
  - **Incompressible Navier–Stokes energy balance and Kolmogorov flow** (`NavierStokesEnergy.lean`):
    regularity-bundled incompressible Navier–Stokes (`TauCeti.PDE.IsClassicalNavierStokesOn`),
    strain-rate diffusion, convective skew-symmetry, pressure-gradient orthogonality, and viscous
    dissipation symmetries yielding continuous kinetic energy evolution (Appendix A.1) and
    viscous/inviscid corollaries, plus the 2D Kolmogorov flow energy balance and stationary laminar
    shear witness via `TauCeti.PDE.planarShearVelocity` (Section 5.1).
  - **Convolutional filtering, commutator energy exchange, and forecasting chains**
    (`NavierStokesFiltering.lean`): spatial and space-time commutation of `MeasureTheory.convolution`
    with derivatives, divergence (Appendix A.2), gradient, and Laplacian, derivation of
    `IsFilteredNSSolution` for `L¹` convolutional filters (including periodic solutions) and
    `twoPointXFilter`, filtered kinetic energy balance and sign-indefiniteness of subgrid exchange
    (Appendix A.2), discrete DNS/closure defects, and conditional forecasting Markov chains via
    `TauCeti.Probability.markovChainLaw` (Section 2.1).
- **Experimental and implementation aspects out of scope for formal proof**: U-Net / ConvNeXt /
  Diffusion Transformer neural network architectures, AdamW numerical training runs, Julia DNS
  solver benchmarks in Section 5 / Table 1 / Appendix D, and the pre-trained neural perceptual
  metric LSiM.

## Formalization Notes

Three minor repairable statement discrepancies and one scaling-convention remark in
`arXiv:2504.05852v1` were documented during formalization (counterexamples and repairs proved in
`Papers.arxiv_2504_05852.EnergyConsistency` and `Papers.arxiv_2504_05852.DivergenceConsistency`
under standard Lean axioms); all downstream theorems, including Theorem 3.1, hold as stated and
are proved without modification.

1. **Missing drift-derivative cross terms in Appendix B dot-product expansion**
   (`sections/appendix_proof.tex:35-36`, `arXiv:2504.05852v1`):
   Expanding $\boldsymbol{I}_\tau \cdot \boldsymbol{R}_\tau$ for
   $\boldsymbol{I}_\tau = \alpha_\tau \boldsymbol{x}_0 + \beta_\tau \boldsymbol{x}_1 + \gamma_\tau \boldsymbol{W}_\tau$
   and
   $\boldsymbol{R}_\tau = \dot{\alpha}_\tau \boldsymbol{x}_0 + \dot{\beta}_\tau \boldsymbol{x}_1 + \dot{\gamma}_\tau \boldsymbol{W}_\tau$,
   the text prints only
   $\alpha_\tau \dot{\gamma}_\tau \langle \boldsymbol{x}_0, \boldsymbol{W}_\tau \rangle + \beta_\tau \dot{\gamma}_\tau \langle \boldsymbol{x}_1, \boldsymbol{W}_\tau \rangle$,
   omitting $\dot{\alpha}_\tau \gamma_\tau \langle \boldsymbol{x}_0, \boldsymbol{W}_\tau \rangle$
   and $\dot{\beta}_\tau \gamma_\tau \langle \boldsymbol{x}_1, \boldsymbol{W}_\tau \rangle$.
   `Papers.arxiv_2504_05852.exists_counterexample_appendixB_inner_expansion` constructs a
   2-dimensional filtered Wiener space with continuous independent Brownian paths,
   $\mathcal{F}_0$-measurable $L^2(P)$ endpoints, and the baseline quadratic schedule
   $(\alpha_\tau = 1 - \tau,\, \beta_\tau = \tau^2,\, \gamma_\tau = 0.1(1 - \tau))$ where the
   printed pointwise identity fails $P$-a.s. at $\tau = 1/2$.
   `Papers.arxiv_2504_05852.inner_stochasticInterpolant_interpolantDrift` proves the complete
   pointwise expansion; because $\boldsymbol{W}_\tau$ is centered and independent of
   $(\boldsymbol{x}_0, \boldsymbol{x}_1)$, the cross terms vanish in expectation and Theorem 3.1
   follows cleanly in
   `Papers.arxiv_2504_05852.integral_inner_stochasticInterpolant_interpolantDrift` and
   `Papers.arxiv_2504_05852.integral_interpolantEnergy_eq_add_intervalIntegral`.
2. **Linearly telescoping energy-consistency objective $L_{\text{energy}}$**
   (`sections/methodology.tex:40-52`, Equation (14), `arXiv:2504.05852v1`):
   Equation (14) integrates $H_\tau - k_\tau$ linearly without squaring or taking absolute values.
   Because $\mathbb{E}[H_\tau] = \frac{\mathrm{d}}{\mathrm{d}\tau}\mathbb{E}[\tfrac{1}{2}\|\boldsymbol{I}_\tau\|_2^2]$,
   for every $C^1$ schedule satisfying $\alpha_0 = \beta_1 = 1$, $\alpha_1 = \beta_0 = \gamma_1 = 0$,
   the integral telescopes to
   $\mathbb{E}[\tfrac{1}{2}\|\boldsymbol{x}_1\|_2^2] - \mathbb{E}[\tfrac{1}{2}\|\boldsymbol{x}_0\|_2^2] - \int_0^1 \mathbb{E}[k_\tau] \, \mathrm{d}\tau$
   (`Papers.arxiv_2504_05852.signedEnergyLoss_eq_endpoint_diff`), which is independent of the
   Fourier schedule coefficients (`Papers.arxiv_2504_05852.signedEnergyLoss_fourier_indep_coeffs`).
   Consequently, the literal combined loss `Papers.arxiv_2504_05852.literalInterpolantLoss`
   (Equations (14) and (17)) decomposes into that schedule-independent endpoint difference plus
   `transportCost` (`Papers.arxiv_2504_05852.literalInterpolantLoss_eq_endpoint_diff_add_transportCost`),
   is globally minimized by the linear schedule $(1 - \tau, \tau)$
   (`Papers.arxiv_2504_05852.literalInterpolantLoss_ge_linear`), and fails energy conservation on
   uncorrelated stationary $L^2$ endpoints (`Papers.arxiv_2504_05852.linear_schedule_fails_energy_conservation`,
   where expected energy drops to $1/2$ of its initial value at $\tau = 1/2$).
   `Papers.arxiv_2504_05852.quadratic_schedule_signedEnergyLoss_zero_and_energyConsistencyLoss_pos`
   exhibits a stationary $d = 2$ endpoint pair with $k = 0$ where the literal signed integral
   vanishes for the quadratic baseline while the squared rate-mismatch objective
   `Papers.arxiv_2504_05852.energyConsistencyLoss` is strictly positive;
   `Papers.arxiv_2504_05852.energyConsistencyLoss_eq_zero_iff` characterizes exact rate matching.
   Both the literal (`signedEnergyLoss`, `empiricalSignedEnergyLoss`, `literalInterpolantLoss`,
   `empiricalLiteralInterpolantLoss`) and squared (`energyConsistencyLoss`, `interpolantLoss`,
   `empiricalInterpolantLoss`) formulations are formalized.
3. **Argument order in the transport-cost definition $C_{\text{transport}}$**
   (`sections/methodology.tex:67-71`, Equation (16), vs. `sections/methodology.tex:84-87`,
   Equation (18), `arXiv:2504.05852v1`):
   Equation (16) writes $\boldsymbol{R}_\tau(\boldsymbol{x}_1, \boldsymbol{x}_0)$ with reversed
   endpoint arguments relative to $\boldsymbol{R}_\tau(\boldsymbol{x}_0, \boldsymbol{x}_1)$ in
   $L_{\text{transport}}$ (Equation (18), `sections/methodology.tex:85`) and Equation (9)
   (`sections/preliminaries.tex:63`).
   `Papers.arxiv_2504_05852.exists_counterexample_transportCost_arg_swap` shows that swapping
   endpoints strictly changes the integral under the quadratic baseline schedule.
   `Papers.arxiv_2504_05852.transportCost` uses the consistent order
   $\boldsymbol{R}_\tau(\boldsymbol{x}_0, \boldsymbol{x}_1)$ matching $L_{\text{transport}}$ and
   satisfies the Benamou–Brenier linear-schedule optimality theorems
   (`Papers.arxiv_2504_05852.transportCost_ge_linear`,
   `Papers.arxiv_2504_05852.transportCost_linear_eq`).
4. **Grid-size scaling in the Appendix C discrete kinetic energy metric**
   (`sections/appendix_metrics_and_qoi.tex:7-11` vs. `sections/methodology.tex:35` and
   `sections/appendix_NS.tex:47`, `arXiv:2504.05852v1`):
   Appendix C (`sections/appendix_metrics_and_qoi.tex:9`) prints
   $E(\bar{\boldsymbol{u}}_h^n) = \frac{1}{2 h^2} \|\bar{\boldsymbol{u}}_h^n\|_2^2$ where $h$ is
   described as the equidistant spatial grid size (whereas 2D cell-area quadrature scales as
   $\frac{h^2}{2} \|\bar{\boldsymbol{u}}_h^n\|_2^2$, or $\frac{1}{2 N^2}$ with $h = L / N$).
   `Papers.arxiv_2504_05852.gridKineticEnergy` implements the literal Appendix C formula
   `(1 / (2 * h ^ 2)) * ‖u‖ ^ 2`, and
   `Papers.arxiv_2504_05852.gridKineticEnergy_eq_inv_pow_four_mul_quadrature` verifies that for
   every $h \neq 0$ it differs from $(h^2 / 2)\|\boldsymbol{u}\|_2^2$ by the constant positive
   factor $1 / h^4$, consistent with the paper's observation (`sections/methodology.tex:35`,
   `sections/appendix_NS.tex:47`) that constant grid-size scaling does not affect the energy
   derivations or comparisons up to scalar multiplication.

## Modules

- [StochasticInterpolant.lean](Papers/arxiv_2504_05852/StochasticInterpolant.lean) — Section 2.2 (Equations (7)–(10)), Equation (15), Section 4.1, Algorithm 1.
- [EnergyConsistency.lean](Papers/arxiv_2504_05852/EnergyConsistency.lean) — Section 3.2 (Theorem 3.1, Equations (14), (16)–(18)), Appendix B, Algorithm 2, statement-discrepancy counterexamples and repairs.
- [InterpolantOptimization.lean](Papers/arxiv_2504_05852/InterpolantOptimization.lean) — Algorithm 2 (`sections/methodology.tex`) & Section 4.2 (`sections/implementation.tex`, line 36): `C^∞` smoothness, Armijo backtracking line search, steepest-descent and damped-Newton guarantees.
- [DivergenceConsistency.lean](Papers/arxiv_2504_05852/DivergenceConsistency.lean) — Section 3.3 (Equations (19a)–(19b)), Section 4.3 Heun SDE step, Appendix A.2 Poisson projection & staggered filter, Algorithm 3, Appendix C metrics.
- [NavierStokesEnergy.lean](Papers/arxiv_2504_05852/NavierStokesEnergy.lean) — Section 2.1 continuous PDE, Appendix A.1 kinetic energy balance, Section 5.1 Kolmogorov flow.
- [NavierStokesFiltering.lean](Papers/arxiv_2504_05852/NavierStokesFiltering.lean) — Appendix A.2 convolutional filtering & commutator balance, Section 2.1 discrete closure & conditional forecasting.
