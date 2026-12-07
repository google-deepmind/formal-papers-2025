# Formalization of `arXiv:2508.09455v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical, variational, and probabilistic framework of *Isochronal Phase Reduction and Speed Correction of a Pulse in a Stochastic Kinematic Model* (`arXiv:2508.09455v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

All entries below refer strictly to the compiled LaTeX source `main.tex` of `arXiv:2508.09455v1` (*Isochronal Phase Reduction and Speed Correction of a Pulse in a Stochastic Kinematic Model*, J. A. McGinnis, X. Li, T. Ogawa, Y. Mori). Each item is backed by a compiling Lean counterexample on genuine carriers satisfying the paper's standing assumptions and a proved amended statement under standard Lean axioms.

### 1. Extraneous `2πn` factor in the relaxation branch of `x(ξ, ρ)` (Section 2.2, line 660)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` lines 653–662)**: After translating out `θ`, line 654 gives the relaxation-region Fourier mode as
  $$\sin\!\left(\frac{2\pi n (\xi - x_{+,*})_L (L - 2\rho)}{L(L - 2\rho_*)} + \frac{2\pi n \rho}{L}\right),$$
  and writes this as $\sin(2\pi n\, x(\xi,\rho)/L)$ with $x(\xi,\rho)$ defined on line 660 for $\xi \in R_{(x_{-,*}, x_{+,*})}$ as
  $$\frac{2\pi n (\xi - x_{+,*})_L (L - 2\rho)}{L - 2\rho_*} + \rho.$$
- **Note**: The numerator of the first term on line 660 includes an extraneous factor $2\pi n$; substituting it into $\sin(2\pi n\, x(\xi,\rho)/L)$ multiplies the first term by $(2\pi n)^2 / L$ instead of $2\pi n / L$.
- **Counterexample**: `Papers.arxiv_2508_09455.line660_printed_shifted_coord_false` in [`TorusCoordinates.lean`](Papers/arxiv_2508_09455/TorusCoordinates.lean) (at $L = 10$, $x_{+,*} = 0$, $x_{-,*} = 6$, $\rho = \rho_* = 2$, $\xi = 2 \in R$, $n = 1$).
- **Amended formula**: Dropping the extraneous $2\pi n$ yields `shiftedInvCoord`, which satisfies `sin_fourierMode_shiftedInvCoord_relax` and `coe_shiftedInvCoord_add_eq_boundaryFixInv`.

### 2. Repeated `x_{-,*}` evaluation in the sine diffusion integral (Section 3.2, line 956)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` lines 953–958)**: The finite-horizon sine diffusion integral is printed as
  $$S_k(T_s) := \frac{a_k}{2} \int_0^{T_s} \Bigl(c'(\hat{w}(x_{+,*}))\, v_k^{(s)}(x_{-,*}) - c'(\hat{w}(x_{-,*}))\, v_k^{(s)}(x_{-,*})\Bigr)\, dt.$$
- **Note**: The first term evaluates $v_k^{(s)}$ at $x_{-,*}$ rather than $x_{+,*}$ (compare `\label{Theta_prime}` on lines 750–752 and the cosine integral on line 954). For the Keener speed function in Section 4, symmetry gives $c'(w_-) = c'(w_+)$ (`keenerSpeedDeriv_interfaceValMinus_eq_plus`), causing the printed sine integral to vanish identically for every $v_k^{(s)}$.
- **Counterexample**: `Papers.arxiv_2508_09455.printedDiffusionCoeffSin_keener_eq_zero` and `Papers.arxiv_2508_09455.line956_printed_sine_integral_false` in [`IsochronalPhase.lean`](Papers/arxiv_2508_09455/IsochronalPhase.lean) (instantiated directly on the Section 4 / Figure 1 benchmark stationary pulse at $L = 10$, $\alpha = 1/5$, $\gamma = 1/3$).
- **Amended formula**: Evaluating the first term at $v_k^{(s)}(x_{+,*})$ yields `diffusionCoeffSin`, which converges as $T_s \to \infty$ to the directional derivative integral (`tendsto_diffusionCoeffSin`).

### 3. Mixed `ν`–`μ` truncation inequality (Section 3.3, line 997)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` line 997)**: The truncation accuracy requirement for the drift $\mu(T_s, n)$ and diffusion amplitude $\nu(T_s, n)$ is printed as
  $$\lim_{m \to \infty}\lim_{T \to \infty}\lvert \mu(T_S, n) - \mu(T, m)\rvert < \sigma, \qquad \lim_{m \to \infty}\lim_{T \to \infty}\lvert \nu(T_S, n) - \mu(T, m)\rvert < \sigma.$$
- **Note**: The second inequality compares the truncated diffusion coefficient $\nu(T_S, n)$ against the exact drift $\mu(T, m)$ rather than $\nu(T, m)$ (cf. the prose explanation on line 998). Even with zero truncation error, the printed inequality fails whenever $|\nu - \mu| \ge \sigma$.
- **Counterexample**: `Papers.arxiv_2508_09455.line997_printed_cross_bound_false` in [`PhaseStatistics.lean`](Papers/arxiv_2508_09455/PhaseStatistics.lean) (instantiated on `reducedPhaseDrift` and `reducedPhaseVarCoeffSq` with $\mu = 0$, $\nu = 2$, $\sigma = 1/2$).
- **Formalized statement**: Replacing $\mu(T, m)$ by $\nu(T, m)$ in the second bound yields `reducedPhase_coeff_truncation_bounds`, establishing the $O(\sigma^3)$ drift and variance-rate truncation bounds.

### 4. Recovery of `u` from `f_cub(u) - w = 0` via `g_E`, `g_R` (Section 4, lines 1016 and 1034)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` lines 1014–1022 and 1034)**: Solving $f_{\text{cub}}(u) - w = 0$ is described as yielding $u = g_E(w) = 1 - (1 + \gamma)w$ in $E$ and $u = g_R(w) = -(1 + \gamma)w$ in $R$, and line 1034 repeats that $u$ can be recovered from $w$ via $u = g_E(w)$ and $u = g_R(w)$.
- **Note**: In Section 1 (lines 292–308), the algebraic roots of $f_{\text{cub}}(u) - w = 0$ are $\widetilde{g}_E(w) = 1 - w$ and $\widetilde{g}_R(w) = -w$ (as later written correctly in Section 4.4, lines 1214–1218), whereas $g_{E/R}(w) = \widetilde{g}_{E/R}(w) - \gamma w$ are the resulting reaction terms in the $w$-equation. Substituting $u = g_E(w)$ or $u = g_R(w)$ into $f_{\text{cub}}(u) - w$ leaves a residual $\gamma w \neq 0$ whenever $\gamma > 0$ and $w \neq 0$.
- **Counterexample**: `Papers.arxiv_2508_09455.mckeanNonlinearity_reactionE_sub`, `mckeanNonlinearity_reactionR_sub`, and `line1016_printed_u_recovery_false` in [`PiecewiseLinearPulse.lean`](Papers/arxiv_2508_09455/PiecewiseLinearPulse.lean) (at the benchmark parameters $\alpha = 1/5$, $\gamma = 1/3$, $w = 1/10$).
- **Amended formulas**: `voltageBranchE` ($1 - w$) and `voltageBranchR` ($-w$) solve $f_{\text{cub}}(u) - w = 0$ identically (`voltageBranchE_solves_mckean`, `voltageBranchR_solves_mckean`) and recover `reactionE`/`reactionR` via `reactionE_eq_voltageBranchE_sub` and `reactionR_eq_voltageBranchR_sub`.

### 5. Limit index `\epsilon_0 \to \infty` in the second symmetric difference (Appendix, line 1455)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` line 1455)**: The second directional derivative is printed as
  $$D_u^2 \phi(0, t, u_*)\{v_k\} = \lim_{\epsilon_0 \to \infty} \frac{\phi(t, u_* + \epsilon_0 v_k) - 2\phi(t, u_*) + \phi(t, u_* - \epsilon_0 v_k)}{\epsilon_0^2}.$$
- **Note**: The limit is printed as $\epsilon_0 \to \infty$ rather than $\epsilon_0 \to 0$ (contrast `\label{half}` on line 832). For any bounded smooth curve with nonzero second derivative at $0$, the $\epsilon_0 \to \infty$ limit vanishes while the $\epsilon_0 \to 0$ limit recovers the second derivative.
- **Counterexample**: `Papers.arxiv_2508_09455.line1455_printed_limit_atTop_false` in [`AppendixReduction.lean`](Papers/arxiv_2508_09455/AppendixReduction.lean) (on $C(\mathbb{R}/10\mathbb{Z}, \mathbb{R})$ with $\gamma(\varepsilon) \equiv (1 + \varepsilon^2)^{-1}$, where the $\varepsilon \to 0$ limit is $-2$ while the $\varepsilon \to \infty$ limit is $0$).
- **Formalized statement**: `tendsto_secondSymmDiff` and `tendsto_halfSecondSymmDiff` prove convergence as $\varepsilon \to 0$ ($\varepsilon \neq 0$) in any real normed space.

### 6. Missing `1/2` factor and square in the Appendix `ζ`-equation (Appendix, lines 1475 and 1484)

- **Compiled source (`arXiv:2508.09455v1`, `main.tex` lines 1475 and 1484)**: At order $O(\epsilon_0^2)$, the auxiliary ODE for $\zeta_\pm$ is printed as
  $$\frac{d\zeta_\pm}{dt} = h'(u_*(x_0))\,\nu_\pm(x_0) + h''(u_*(x_0))\,v(x_0),$$
  and line 1480 states that $(\nu_+, \zeta_+)$ and $(\nu_-, \zeta_-)$ solve the same equation.
- **Note**: Expanding $h(u_*(x_0) \pm \epsilon_0 v(x_0) + \epsilon_0^2 \nu_\pm(x_0))$ to second order yields $h'(u_*(x_0))\,\nu_\pm(x_0) + \frac{1}{2} h''(u_*(x_0))\,v(x_0)^2$. Omitting the factor $\frac{1}{2}$ and the exponent $2$ gives the wrong $O(\epsilon_0^2)$ coefficient and breaks invariance under $v \mapsto -v$ (contrast the correct quadratic term in the kinematic model on line 875).
- **Counterexamples**: `Papers.arxiv_2508_09455.line1475_printed_zeta_rhs_false` and `line1475_printed_zeta_rhs_breaks_sign_symmetry` in [`AppendixReduction.lean`](Papers/arxiv_2508_09455/AppendixReduction.lean) (on $C(\mathbb{R}/10\mathbb{Z}, \mathbb{R})$ with $h(r) = r^2$, $u_* = 0$, $v \equiv 3$, $\nu = 0$, where the exact $O(\varepsilon^2)$ coefficient is $9$ for both $s = \pm 1$, whereas the printed RHS yields $6$ for $+v$ and $-6$ for $-v$).
- **Formalized statement**: `half_iteratedDeriv_two_h_eval_secondOrderAnsatz` and `isSecondVariationSol_neg_iff` derive the exact $O(\varepsilon^2)$ coefficient $h'(u_*(x_0))\nu(x_0) + \frac{1}{2} h''(u_*(x_0)) v(x_0)^2$ and verify sign invariance under $(v, z) \mapsto (-v, -z)$.

## Source & Attribution

- **Title**: *Isochronal Phase Reduction and Speed Correction of a Pulse in a Stochastic Kinematic Model*
- **Author(s)**: Joshua A. McGinnis, Xinbo Li, Toshiyuki Ogawa, Yoichiro Mori
- **Copyright**: Copyright © 2025 Joshua A. McGinnis, Xinbo Li, Toshiyuki Ogawa, Yoichiro Mori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09455 (`arXiv:2508.09455v1`); DOI: https://doi.org/10.1137/25m1787720; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Limitations

This formalization verifies the analytical, variational, and probabilistic calculations of Sections 2–4 and the Appendix of `arXiv:2508.09455v1` under standard Lean axioms, built directly on canonical shared carriers (`AddCircle L`, `C(AddCircle L, ℝ)`, `IsPreBrownianReal`, `gaussianReal`, and `Real.gaussianLatticeSum`) inside `namespace Papers.arxiv_2508_09455`:

- **Formalized**:
  - Periodic spatially correlated Fourier Brownian forcing, positive semi-definite correlation kernel `C(x - y)`, orthogonal mode rotations and shift invariance in law, scalar and single-wavenumber (`a_5 = 1`) noise, and the normalized periodized Gaussian covariance `C_{ℓ, L}(x)`.
  - Torus modulo-`L` coordinates, open connected excited/relaxation arcs `E_{(x_-, x_+)}` and `R_{(x_-, x_+)}`, boundary-fixing homeomorphism `ξ(x, x_+, x_-)` and its spatial/time derivatives, midpoint-width bijection `(x_+, x_-) ↔ (θ, ρ)`, and transformed Fourier modes.
  - Deterministic lab-frame and comoving kinematic PDEs, stationary pulse manifold `𝒮`, pullback PDEs in both `(x_+, x_-)` and `(θ, ρ)` coordinates, stationarity and `θ`-decoupling on `𝒮`, and transformed noise shift invariance.
  - Isochronal phase map `π = θ + Θ`, 1st and 2nd directional derivatives under the improper integral sign, exact derivation of the linearized 1st-variation PDE and all 18 quadratic forcing terms of the 2nd-variation PDE, Algorithm Step 1–5 finite-horizon integrals and `T_s → ∞` convergence, and Gaussian law assembly for the reduced phase process `π_*`.
  - Spectral tail truncation bounds, empirical drift velocity `q(T)` Gaussian laws and predicted standard deviation, baseline discretization-drift cancellation, Monte Carlo sample-complexity equivalence, and global optimality of ordinary least-squares `a σ²` drift estimation.
  - Piecewise-linear McKean–Keener model: voltage recovery branches, multiplicative noise profile `e^{u(ξ)}`, Keener interface speed `c(w)` and closed-form inversion, existence and speed uniqueness of the continuous piecewise-exponential stationary pulse on `AddCircle L`, and end-to-end instantiation of all kinematic and variational PDE theorems at the Section 4 / Figure 1 benchmark (`L = 10`, `α = 1/5`, `γ = 1/3`).
  - Appendix abstract Banach-space isochronal reduction, Itô operator evaluation on `𝒮`, second symmetric difference limits, 1st- and 2nd-variation differential systems, and concrete `C(AddCircle L, ℝ)` instantiations.
- **Outside scope**:
  - The formal singular limit `ε → 0` from the stochastic FitzHugh–Nagumo SPDE to the stochastic kinematic model, which the paper itself notes (Section 1) has not been rigorously justified.
  - Pathwise SPDE well-posedness and exponential-time exit estimates for the full stochastic kinematic system.
  - The MATLAB RK4 / Euler–Maruyama numerical simulations, empirical tables, and figures in Sections 4.1–4.6.

Six compiled formula discrepancies identified in `arXiv:2508.09455v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper section (`arXiv:2508.09455v1`) | Lean module | Key results |
|:--- |:--- |:--- |
| Sec. 2 (noise expansion, correlation, normalization), Sec. 4.1, 4.3, 4.6 (`C_{ℓ,L}`) | [`SpatialNoise.lean`](Papers/arxiv_2508_09455/SpatialNoise.lean) | `spatialFourierCovariance`, `spatialNoiseTrunc_add_eq_rotated`, `hasLaw_spatialNoiseTrunc_shift`, `sin_cos_sq_eq_iff_shift_invariant_mode`, `periodizedGaussianCovariance` |
| Sec. 2, 2.1, 2.2 (torus arcs, boundary-fixing map, `(θ, ρ)`, transformed modes) | [`TorusCoordinates.lean`](Papers/arxiv_2508_09455/TorusCoordinates.lean) | `modL`, `excitedRegion`, `relaxRegion`, `boundaryFixHomeomorph`, `bijOn_boundaryFixMap_excited`, `midpointWidthEquiv`, `shiftedInvCoord`, `line660_printed_shifted_coord_false` |
| Sec. 2, 2.1, 2.2 (deterministic/comoving/transformed kinematic PDEs, `𝒮`, shifted noise) | [`KinematicPDE.lean`](Papers/arxiv_2508_09455/KinematicPDE.lean) | `IsKinematicPulseSol`, `IsComovingKinematicSol`, `IsStationaryPulseProfile`, `pullback_pde_midpoint_w`, `kinematicMidpointRhs_eq_zero_on_transformedPulseManifold`, `integral_spatialNoiseTrunc_boundaryFixInv_mul_at_ref` |
| Sec. 3, 3.2 (isochronal map `π = θ + Θ`, integral derivatives, Algorithm Steps 1–5) | [`IsochronalPhase.lean`](Papers/arxiv_2508_09455/IsochronalPhase.lean) | `kinematicIsochronalMap`, `hasDerivAt_kinematicPhaseShift_split`, `hasDerivAt_firstDeriv_kinematicPhaseShift_split`, `tendsto_assembledReducedPhaseDrift`, `hasLaw_assembledReducedPhaseProcess`, `line956_printed_sine_integral_false` |
| Sec. 3.1 (1st- and 18-term 2nd-variation PDEs) & Sec. 4 / Fig. 1 benchmark bridge | [`VariationalPDE.lean`](Papers/arxiv_2508_09455/VariationalPDE.lean) | `hasDerivAt_kinematicMidpointRhsW_firstVar`, `half_secondDeriv_kinematicMidpointRhsW`, `half_secondDeriv_kinematicMidpointRhsRho`, `benchmark_pulse_satisfies_kinematic_and_variational` |
| Sec. 3.2–3.3, 4, 4.1–4.2 (reduced phase SDE laws, truncation, `q(T)`, OLS `a σ²`) | [`PhaseStatistics.lean`](Papers/arxiv_2508_09455/PhaseStatistics.lean) | `hasLaw_reducedPhaseProcess`, `reducedPhase_coeff_truncation_bounds`, `line997_printed_cross_bound_false`, `hasLaw_empiricalDriftVelocity_reducedPhaseProcess`, `hasLaw_sampleAverageVelocity`, `variance_sampleAverageVelocity_lt_sq_iff`, `quadraticFitError_eq_leastSquares_iff` |
| Sec. 4, 4.4 (McKean–Keener piecewise-linear pulse & multiplicative noise `e^{u}`) | [`PiecewiseLinearPulse.lean`](Papers/arxiv_2508_09455/PiecewiseLinearPulse.lean) | `keenerSpeed`, `strictAntiOn_keenerSpeed`, `strictMonoOn_pulsePeriod`, `existsUnique_pulsePeriod_eq`, `exists_piecewiseLinear_stationaryPulse`, `exists_benchmark_stationaryPulse`, `multNoiseProfile_excited_gt_relax`, `line1016_printed_u_recovery_false` |
| Sec. 3 (Itô reduction on `𝒮`) & Appendix (abstract Banach-space reduction) | [`AppendixReduction.lean`](Papers/arxiv_2508_09455/AppendixReduction.lean) | `itoDriftOn_stationaryManifold`, `integral_bilinear_noise_expansion`, `hasDerivAt_isochronalShift`, `tendsto_secondSymmDiff`, `half_iteratedDeriv_two_comp_secondOrderAnsatz`, `half_iteratedDeriv_two_h_eval_secondOrderAnsatz`, `line1455_printed_limit_atTop_false`, `line1475_printed_zeta_rhs_false` |
| Umbrella export | [`../arxiv-2508.09455.lean`](Papers/arxiv_2508_09455/) | Re-exports all eight modules above |
