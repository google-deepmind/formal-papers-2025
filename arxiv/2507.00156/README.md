# Localized Evaluation and Fast Summation in Extrapolated Regularization for Stokes Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joseph Siebor and Svetlana Tlupova, *"Localized evaluation and fast summation in the extrapolated regularization method for integrals in Stokes flow"* (`arXiv:2507.00156v1`).

## Formalization Notes

- **Coordinate-cone bump parenthesization (Section 2.2)**: The display $\beta_i(\mathbf{n}) = b(\cos^{-1}|n_i|)/\theta)$ contains an extra closing parenthesis and is formalized as $\beta_i(\mathbf{n}) = b(\arccos|n_i| / \theta)$ in `coordBump`.
- **Smooth diagonal limits of regularized kernels (Section 2, Section 2.1, Section 3.2)**: The radial quotients $s_k(r/\delta)/r^{2k-1}$ and $s_k^\sharp(r/\delta)/r^{2k-1}$ ($k = 1, 2, 3$) have removable $0/0$ singularities at $r = 0$ and are defined globally via smooth even power-series extensions (`smoothRadial1`–`smoothRadial3`, `sharpRadial1`–`sharpRadial3`, and their $r/\delta > 6$ cutoffs) so that the regularized kernels and localized near-leaf evaluators take their exact analytical limits on the diagonal $y = x$.
- **Coarse-grid treecode parameter schedule and Table 2 degrees (Section 4.2, Section 4.3)**: Following `optimal_params` ($h = 1/64 \mapsto (N_0, p) = (2000, 6)$ with $h \to h/2 \mapsto (2 N_0, p + 2)$), the prose remark setting $(N_0, p) = (1000, 6)$ for coarser resolutions ($1/h \in \{16, 32\}$ in Table 2, i.e., $1/h < 64$ or $h > 1/64$) is formalized in `treecodeScheduleByLevel` indexed by dyadic level $m$ with $1/h = 2^m$. In the two-drop experiment reported in Table 2 (`table:2Surf`), the empirical runs at $1/h = 64, 128, 256$ use $p = 8, 10, 12$ (shifted up by $2$ relative to `optimal_params`); `hybridTwoDropOperator` takes the degree $p$ as an explicit parameter so both schedules apply directly.
- **Boundary and division guards**: Singular kernels, quadrature weights, MAC ratios, and benchmark densities include explicit positivity and domain guards ($y \ne x$ for singular off-diagonal formulas, $|n_i| > \cos\theta \ge 0$ on $\theta \in (0, \pi/2]$, $R = \|y - x_c\| > 0$ in `macAccepted`, and $1 - 3 x_1^2 / 4 \ge 1/4 > 0$ on the prolate spheroid).

- **Title**: *Localized evaluation and fast summation in the extrapolated regularization method for integrals in Stokes flow*
- **Authors**: Joseph Siebor, Svetlana Tlupova
- **Version**: `arXiv:2507.00156v1`

None.

## Source & Attribution

- **Title**: *Localized evaluation and fast summation in the extrapolated regularization method for integrals in Stokes flow*
- **Author(s)**: Joseph Siebor, Svetlana Tlupova
- **Copyright**: Copyright © 2025 Joseph Siebor and Svetlana Tlupova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00156 (`arXiv:2507.00156v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, analytical identities, error decompositions, fast-summation algorithms, and benchmark boundary integral formulations in Sections 1–4 of `arXiv:2507.00156v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

Empirical C++/Clang/OpenMP CPU wall-clock timings, hardware speedup ratios, and finite-precision GMRES iteration counts reported in Tables 1–2 and Figures 3–6 of Section 4 are numerical experiments rather than deductive mathematical claims; the mathematical objects, discrete error metrics, dyadic treecode parameter schedules, and two-drop interfacial Stokes integral equations underlying those benchmarks are formalized in `EndToEndKITC.lean`, `SpheroidBenchmark.lean`, and `StokesBenchmarks.lean`.

## Module Overview

| Module | Paper Sections & Labels | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_00156/StokesRegularization.lean` | Sec. 1 (`Stokes_SL`, `Stokes_DL`, `Stokeslet`, `Stresslet`), Sec. 2 (`Stokes_SL1`, `Stokes_DL1`, `Tsplit`) | 3D Stokeslet $S_{ij}$ and stresslet $T_{ijk}$ kernels, bridges to classical Stokes PDE velocity and Cauchy stress traction, source-variable divergence-free laws, local stresslet decomposition $T_{ijk} = T_{ijk}^{(1)} + T_{ijk}^{(2)}$ along $y = x_0 + b n_0$, layer potentials $u, v$, jump indicator $\chi_\Omega$, and singularity-subtracted layer integrals. |
| `Papers/arxiv_2507_00156/UnitSphereIntegrals.lean` | Sec. 2 (`Stokes_SL1`, `Stokes_DL1`) | Weakly singular integrability and exact closed-form surface integrals of Stokeslet and stresslet normal contractions on the unit sphere $\mathbb{S}^2$ at on-sphere targets via orthogonal reflection symmetry and polar coordinates. |
| `Papers/arxiv_2507_00156/SphereGaussLaw.lean` | Sec. 2 (`Stokes_SL1`, `Stokes_DL1`) | Canonical surface area measure and outward unit normal on 3D spheres `Metric.sphere x_c a`, unconditional Gauss-law identities $\int_{S^2} S_{ij} n_j \, dS = 0$ and $(8\pi)^{-1} \int_{S^2} T_{ijk} q_j n_k \, dS = \chi_{B(x_c, a)}(y) q_i$ across all $y \in \mathbb{R}^3$, and unconditional equivalence between unsubtracted and subtracted layer integrals across $\mathbb{R}^3$. |
| `Papers/arxiv_2507_00156/SmoothingFactors.lean` | Sec. 2 (`Stokes_SL2`, `Stokes_DL2`, `Sreg`, `Treg`, `s1`–`s3`), Sec. 2.1 (`subsec:eval_surf`) | Standard smoothing factors $s_1, s_2, s_3$, radial derivative ladder, diagonal-smooth regularized kernels $S_{ij}^\delta$ and $T_{ijk}^\delta$ with analytical limits at $y = x$ and $\delta \to 0^+$ convergence, fifth-order on-surface smoothing factors $s_1^\sharp, s_2^\sharp, s_3^\sharp$ and kernels, and all five vanishing radial moment integrals on $(0, \infty)$. |
| `Papers/arxiv_2507_00156/SurfaceQuadrature.lean` | Sec. 2.2 (`subsec:quadrature`, `quadrature`) | Smooth bump $b(r) = \exp(2 r^2 / (r^2 - 1))$ ($|r| < 1$), octahedral $C^\infty$ spherical partition of unity $\psi_1, \psi_2, \psi_3$ with sharp covering threshold $\theta > \arccos(1 / \sqrt{3})$, surface quadrature weights $w_i = (\psi_i / |n_i|) h^2$ and Monge area identity $\sum_i w_i |n_i| = h^2$, patch-filtering invariance, and sublinear $\delta = c h^q$ ($q < 1$) scaling. |
| `Papers/arxiv_2507_00156/ExtrapolatedRegularization.lean` | Sec. 2 (`extrap_eqn`, `I0`, `I2`), Sec. 3.2 (`subsec:loc_reg`, `fig:s1s2`), Sec. 3.3 (`subsec:loc_extrap`, `near_far`) | Error moment functions $I_0(\lambda)$ and $I_2(\lambda)$ with improper integral representations, universal strict positivity of the $3 \times 3$ extrapolation determinant across all $b \in \mathbb{R}$ and $0 < \rho_0 < \rho_1 < \rho_2$, closed-form surface weights $(15/2, -10, 7/2)$ at $\rho = (3, 4, 5)$, quantitative $O(\delta^5) / O(h^5)$ bounds, diagonal-smooth localized standard and fifth-order cutoff kernels, IEEE-754 double-precision ($< 2^{-53}$) tail bounds for $t \ge 6$, and near-far quadrature splitting with far-field reuse. |
| `Papers/arxiv_2507_00156/KernelTreecode.lean` | Sec. 3.4 (`subsec:treecode`, `MAC`, `particle-cluster`, `particle-cluster-KITC`, `mod_weights`) | Axis-aligned 3D cluster boxes, multipole acceptance criterion $r_c / R \le \theta$ and kernel bounds, mapped Chebyshev–Lobatto nodes and 3D Salzer barycentric Lagrange basis, KITC modified weights and polynomial exactness, 6-weight subtracted Stokeslet and 12-weight subtracted stresslet precomputation identities, and recursive octree MAC traversal. |
| `Papers/arxiv_2507_00156/EndToEndKITC.lean` | Sec. 3.1, Sec. 3.4 | End-to-end localized extrapolated KITC evaluators (reusing the KITC far-field sum across $\delta_m = \rho_m h$) and localized fifth-order on-surface KITC evaluators, algebraic equivalence to recursive octree traversal, unit-gain far-field perturbation identities, Chebyshev interpolation error bounds, unconditional sphere error decompositions across all $y \in \mathbb{R}^3$, and OpenMP target-loop partition invariance. |
| `Papers/arxiv_2507_00156/SpheroidBenchmark.lean` | Sec. 4.1 (`section:results`, `error_L2`), Sec. 4.2 (`optimal_params`) | Translating prolate spheroid $x_1^2 + 4 x_2^2 + 4 x_3^2 = 1$ geometry and analytical traction bounds, discrete RMS $L^2$ and maximum error norms, and optimal dyadic treecode parameter schedule. |
| `Papers/arxiv_2507_00156/StokesBenchmarks.lean` | Sec. 4.3 (`IE-2Surf`, `error_h`, `table:2Surf`) | Two nearly touching viscous drops in Stokes flow (gap $\sqrt{4 + 16^{-6}} - 2 < 10^{-7}$), variable surface tension and interfacial force jump, self- and cross-surface BIE subtraction and matched-viscosity reductions, full four-integral localized sharp/extrapolated-KITC hybrid operator and continuum error bound, empirical convergence order recovery, and off-surface and on-surface joint intended-domain octree-sphere non-vacuity witnesses. |
