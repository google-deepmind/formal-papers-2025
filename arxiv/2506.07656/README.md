# Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural Porous Materials (`arXiv:2506.07656v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, differential characterizations, numerical schemes, and calibration objectives from Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural Porous Materials* (`arXiv:2506.07656v1`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural Porous Materials* (`arXiv:2506.07656v1`, `BBDMP.tex`).

### 1. Saturated Vapor Density Polynomial Scaling in Section 3 (Equation (8))

- **Compiled source statement (`arXiv:2506.07656v1`, Section 3, Equation (8))**: The text defines the ambient moisture content at $T = 27^\circ\mathrm{C}$ and relative humidity $\mathrm{UR} = 80/100$ by
  $$\bar\theta = \alpha_T (\alpha_0 + \alpha_1 T + \alpha_2 T^2 + \alpha_3 T^3) \cdot \mathrm{UR} = 2.33 \cdot 10^{-5}$$
  with $\alpha_T = 10^{-6}$, $\alpha_0 = 5.02$, $\alpha_1 = 0.32$, $\alpha_2 = 8.18$, and $\alpha_3 = 3.12$.
- **Note**: Omitting the standard saturated-vapor-density decade factors $10^{-3}$ on $\alpha_2$ and $10^{-4}$ on $\alpha_3$ makes the literal polynomial evaluate to
  $$10^{-6} \cdot (5.02 + 0.32 \cdot 27 + 8.18 \cdot 27^2 + 3.12 \cdot 27^3) \cdot \frac{80}{100} = \frac{53910272}{1000000000} = 0.053910272 \neq 2.33 \cdot 10^{-5},$$
  which differs from the stated value $2.33 \cdot 10^{-5}$ by three orders of magnitude and exceeds the upper porosity bounds of wackestone ($0.25\%$) and Carrara marble ($4.00\%$). Restoring the decade factors $\tilde\alpha_2 = 8.18 \cdot 10^{-3}$ and $\tilde\alpha_3 = 3.12 \cdot 10^{-4}$ gives $2.06114528 \cdot 10^{-5} \in (2 \cdot 10^{-5}, 3 \cdot 10^{-5}) \subset (0, 0.05\%)$, matching the stated order of magnitude $2.33 \cdot 10^{-5}$.
- **Formalized counterexample and repair (`Papers/arxiv_2506_07656/AbsorptionModel.lean`)**:
  - `Papers.arxiv_2506_07656.printedSvdMoisturePoly_eq` and `Papers.arxiv_2506_07656.printedSvdMoisturePoly_ne_ambientMoistureBar` prove the exact rational evaluation and inequality against `ambientMoistureBar = 2.33 * 10 ^ (-5)`.
  - `Papers.arxiv_2506_07656.printedSvdMoisturePoly_gt_porosity_upper` proves that the unscaled value exceeds both `4 / 100` (Carrara marble upper bound) and `25 / 10000` (wackestone upper bound).
  - `Papers.arxiv_2506_07656.rescaledSvdMoisturePoly_mem_Ioo` verifies that the decade-rescaled polynomial lies in $(2 \cdot 10^{-5}, 3 \cdot 10^{-5})$ and strictly below `5 / 10000`.

### 2. Row Selector Vector in Section 4.1 (Equation (18))

- **Compiled source statement (`arXiv:2506.07656v1`, Section 4.1, Equation (18))**: For the state vector $\bm{F}_w^M(t; \bm{c}) = [f(t), f'(t)]^T$ solving the Cauchy problem (17), the unconstrained reconstruction objective is written as
  $$\bm{c}^* = \argmin_{\bm{c} \in \mathbb{R}^{M+1}} \left( \sum_{i=0}^{N_{data}} \left| Q_{data}^i - \bm{e}_1 \cdot \bm{F}_w^M(\tau_i; \bm{c}) \right|^2 + \lambda \|w_f^M(t; \bm{c})\|_{\mathbb{L}^2}^2 \right),$$
  with $\bm{e}_1 = [0, 1]$.
- **Note**: Taking the inner product of $[0, 1]$ with $[f(\tau_i), f'(\tau_i)]^T$ extracts the time derivative $f'(\tau_i)$ rather than the reconstructed absorbed fluid value $f(\tau_i) = [1, 0] \cdot \bm{F}_w^M(\tau_i; \bm{c})$ compared against $Q_{data}^i$ in Equation (14). On any noiseless affine imbibition curve $Q(t) = q_0 + v_0 t$ with $v_0 > 0$ and $q_0 \neq v_0$ (for example $q_0 = 0, v_0 > 0$), $Q$ lies in the smooth monotone space $\mathcal{F}$ and the objective using $[1, 0]$ attains zero at $\bm{c} = 0$, whereas the objective using $[0, 1]$ is bounded below by $(q_0 - v_0)^2 > 0$ across all $\bm{c} \in \mathbb{R}^{M+1}$.
- **Formalized counterexample and repair (`Papers/arxiv_2506_07656/MonotoneReconstruction.lean`)**:
  - `Papers.arxiv_2506_07656.erratum2_paperLegendreReconObjective_pos` proves that on any strictly increasing observation grid with $\tau_0 = 0$ and noiseless affine data $Q_{data}^i = q_0 + v_0 \tau_i$ ($v_0 > 0$, $q_0 \neq v_0$), the curve $t \mapsto q_0 + v_0 t$ belongs to `smoothMonotoneSpace endTime`, `repairedLegendreReconObjective` (using `firstBasisRowVec = ![1, 0]`) equals `0` at `c = 0`, and `paperLegendreReconObjective` (using `paperRowVecE1 = ![0, 1]`) satisfies $(q_0 - v_0)^2 \le \text{objective}(c)$ with $0 < (q_0 - v_0)^2$ for every `c : Fin (M + 1) → ℝ`.

## Source & Attribution

- **Title**: *Data-Informed Mathematical Characterization of Absorption Properties in Artificial and Natural Porous Materials*
- **Author(s)**: Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, Mario Pezzella
- **Copyright**: Copyright © 2025 Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, Mario Pezzella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07656 (`arXiv:2506.07656v1`); DOI: https://doi.org/10.1016/j.amc.2026.130132; *Applied Mathematics and Computation*, Volume 528, 1 November 2026, 130132
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and counterexamples in `Papers/arxiv_2506_07656/` are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

- **Formalized mathematical content**:
  - **Section 2 (`AbsorptionData.lean`)**: Capillary water absorption per unit area `absorbedWaterData`, specimen-averaging identity, literature and producer porosity intervals for Carrara marble, Tivoli travertine, wackestone, aerial mortars (`GS`, `GSN`, `GSP`), and hydraulic mortars (`OT1`--`OT4`), compactness/convexity/nonemptiness properties, and membership of the four mercury-intrusion porosities.
  - **Section 3 (`AbsorptionData.lean`, `AbsorptionModel.lean`)**: Dimensionless saturation `fluidSaturation`, one-dimensional Darcy volumetric flux `darcyVolumetricFlux`, derivation of Richards' equation from mass conservation in the gravity-free regime, compactly supported parabolic diffusivity `absorptionDeriv` and piecewise cubic Hermite absorption potential `cubicAbsorption` (support, strict concavity, midpoint peak and odd inflection symmetry, $C^1$ regularity, monotonicity, Lipschitz bound, joint continuity in parameters), observable absorbed fluid mass `totalAbsorbedFluid` and pore-capacity bounds, classical Richards solution predicate `IsRichardsSolution`, Dirichlet and Robin boundary conditions, boundary capillary flux balance, three explicit classical solution families (constant, sub-residual, and non-constant steady mobile profiles), and ambient moisture evaluation.
  - **Section 3.1 (`NumericalMethod.lean`)**: Uniform spatial and temporal grids, Method of Lines (MOL) second-order central finite-difference spatial operator and Heun predictor-corrector time stepping under discrete Dirichlet and Robin boundary conditions, discrete initial profile, steady-state and sub-residual invariance, composite trapezoidal quadrature `trapezoidalAbsorbedFluid` and equivalence with the endpoint-plus-interior-sum formula, CFL stability condition equivalence `dt ≤ n0 * dz^2 / D`, mean space-time error, and experimental convergence order.
  - **Section 4 (`SmoothMonotoneODE.lean`, `MonotoneReconstruction.lean`)**: Ramsay's space of smooth strictly increasing functions `smoothMonotoneSpace` on $[0, \mathsf{T}]$ and `smoothMonotoneWholeLine` on $\mathbb{R}$, strict monotonicity, affine and saturating-exponential imbibition witnesses, first-order linear differential system characterization (`exists_l2_weight_ode_system`, `exists_l2_weight_ode_system_wholeLine`), closed-form Cauchy trajectory `ramsayExactTrajectory`, uniqueness on $[0, \mathsf{T}]$, converse membership in `smoothMonotoneSpace`, shifted Legendre polynomials on $[0, \mathsf{T}]$, Rodrigues' formula, $L^2$ orthogonality and Parseval regularizer identity, continuity, quadratic coercivity, and global minimizer existence for the regularized least-squares reconstruction objective, and invertible nondimensional rescaling onto $[0, 1]$.
  - **Section 5 (`DynamicTimeWarping.lean`, `ParameterCalibration.lean`)**: Admissible warping paths, finite enumeration, Euclidean Dynamic Time Warping (DTW) distance `dtwError`, symmetry, endpoint bounds, joint continuity, Bellman dynamic programming equivalence (`sqrt_dtwBellmanSq_last_eq_dtwError`), temporal-shift invariance and triangle-inequality counterexample on `Fin 3 → ℝ`, Squared Relative Euclidean (SRE) error `sreError`, combined SRE-DTW trajectory loss, final-time threshold cost, coarse-phase weights and parameter box compactness/inclusion, recursive multigrid parameter boxes $\Omega^{(n)}$ with $\sigma_i^{(n)} = (2n)^{-1}$ (non-negativity preservation, monotone shrinking, diameter decay), and admissibility verification for calibrated material parameters.
- **Outside mathematical theorem scope**: Empirical laboratory measurements, runtime execution of external MATLAB solvers (`fmincon`, `ode45`, `particleswarm`), and empirical simulation figures/tables are not formalized as mathematical theorems.

## Module Map

- `Papers/arxiv_2506_07656.lean`: Root umbrella module importing all seven paper modules.
- `Papers/arxiv_2506_07656/AbsorptionData.lean`: Section 2 absorption data, porosity intervals, Darcy flux, and algebraic/geometric properties of `absorptionDeriv` and `cubicAbsorption`.
- `Papers/arxiv_2506_07656/AbsorptionModel.lean`: Section 3 $C^1$/Lipschitz/joint continuity of `cubicAbsorption`, Richards PDE, boundary conditions, classical solution families, and ambient moisture evaluation.
- `Papers/arxiv_2506_07656/NumericalMethod.lean`: Section 3.1 MOL Heun scheme, discrete boundary conditions, trapezoidal quadrature, CFL condition, and convergence order.
- `Papers/arxiv_2506_07656/SmoothMonotoneODE.lean`: Section 4 smooth monotone function spaces, Ramsay linear ODE system characterization, Cauchy trajectory uniqueness, and converse membership.
- `Papers/arxiv_2506_07656/MonotoneReconstruction.lean`: Section 4 shifted Legendre basis, Rodrigues' formula, Parseval regularizer identity, regularized reconstruction minimizer existence, and nondimensional $[0, 1]$ rescaling.
- `Papers/arxiv_2506_07656/DynamicTimeWarping.lean`: Section 5 admissible warping paths, Euclidean DTW distance, Bellman dynamic programming equivalence, and separation witnesses.
- `Papers/arxiv_2506_07656/ParameterCalibration.lean`: Section 5 SRE error, combined SRE-DTW and endpoint threshold objectives, coarse/fine multigrid parameter boxes, and calibrated parameter admissibility.
