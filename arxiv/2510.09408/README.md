# A Time-Space B-Spline Integrator for the Burgers' Equation (`arXiv:2510.09408`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical constructions, analytical test solutions, B-spline
discretization, and linear-algebraic solvability results from *A time-space B-spline integrator for
the Burgers' equation* by Idris Dag, Serkan Uğurluoğlu, and Nihat Adar.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source preprint
`spatimequadraticcubicbsplineburiterative.tex`
(`arXiv:2510.09408`, 2025-10-10) during formalization. Each item is accompanied by Lean
counterexamples on the formalization's spline, matrix, norm, and PDE carriers and by the
corresponding amended theorem in [`Errata.lean`](Papers/arxiv_2510_09408/Errata.lean).

### 1. Quadratic Temporal B-Spline Prefactor, Branch-3 Typo, and Table 1

- **Source location**: Section 2, Eq. (4) and Table 1 (`spatimequadraticcubicbsplineburiterative.tex`,
  lines 136–173).
- **Note**:
  1. Eq. (4) prints the overall prefactor as `1 / \Delta t` rather than `1 / \Delta t^2` (and writes
     `t^{i+2}` in place of `t^{j+2}` in the third piecewise branch). With `1 / \Delta t`, the basis
     function evaluates to `\Delta t` rather than `1` at `t^j` and `t^{j+1}`, violating the nodal
     expansion identity `U(x, t^j) = \delta^{j-1} + \delta^j` in Eq. (6) whenever `\Delta t \neq 1`.
  2. Table 1 shifts the column headers left by one grid step (`t^{j-2}, t^{j-1}, t^j, t^{j+1}`
     instead of `t^{j-1}, t^j, t^{j+1}, t^{j+2}`) and prints reversed derivative signs
     (`-2 / \Delta t` at the first active interior knot and `2 / \Delta t` at the second). Eq. (6)
     uses the true signs `(B^{j-1})'(t^j) = -2 / \Delta t` and `(B^j)'(t^j) = 2 / \Delta t`.
- **Formalization**:
  - Counterexamples: `erratum_eq4_prefactor_counterexample`,
    `erratum_eq4_prefactor_general_counterexample`, `erratum_eq4_eq6_counterexample`, and
    `erratum_table1_sign_shift_counterexample` in `Errata.lean`.
  - Amended statements: `quadBSpline_eq_piecewise` (`BSplineBases.lean`),
    `repaired_table1_values`, and `repaired_eq6_grid_identities` (`Errata.lean`).

### 2. Cubic Spatial B-Spline Third Branch, Table 2 Derivative Signs, and Eq. (8a) Index

- **Source location**: Section 2, Eq. (7), Table 2, and Eq. (8a)
  (`spatimequadraticcubicbsplineburiterative.tex`, lines 195–240).
- **Note**:
  1. The third piecewise branch of Eq. (7) (on `[x_i, x_{i+1}]`) writes `(x_{i-1} - x)` instead
     of `(x_{i+1} - x)`, creating a jump discontinuity at `x_{i+1}` (with left limit `31` and
     right limit `1` for unit spacing `h = 1`) instead of a `C^2` spline.
  2. Table 2 reverses the first-derivative signs of `B_i'`, printing `-3 / h` at `x_{i-1}` and
     `3 / h` at `x_{i+1}` instead of `3 / h` and `-3 / h`. Eqs. (8a) and (11) use the true
     derivative signs.
  3. Eq. (8a) prints `\delta_x(x_i, t^j) = (3 / h)(-\sigma_{i-1}^{j-1} + \sigma_{i+1}^j)`,
     indexing the first term at time level `j - 1` instead of `j` (later corrected in Eq. (11)).
- **Formalization**:
  - Counterexamples: `erratum_eq7_branch3_discontinuity`, `erratum_table2_deriv_sign_counterexample`,
    and `erratum_eq8a_index_counterexample` in `Errata.lean`.
  - Amended statements: `repaired_cubicBSpline_contDiff`, `repaired_table2_values`, and
    `repaired_eq8a_spatial_deriv` in `Errata.lean` (and `contDiff_two_cubicBSpline`,
    `cubicBSpline_eq_piecewise`, `deriv_cubicBSpline_gridPoint` in `BSplineBases.lean`).

### 3. Diffusion Prefactor in the Collocation Step Equation (Eq. (12))

- **Source location**: Section 2, Eq. (12) (`spatimequadraticcubicbsplineburiterative.tex`,
  lines 281–291; preceding line 277 also writes `n + 1` and `n + 3` for the spatial system size
  `m + 1` and `m + 3`).
- **Note**: Eq. (12) prints `- 3\upsilon \Delta t / (2h^2)` in the coefficients of
  `\sigma_{i-1}^j` and `\sigma_{i+1}^j` while printing `+ 6\upsilon \Delta t / h^2` on
  `\sigma_i^j`. Substituting Eq. (11) into `(\Delta t / 2)` times Eq. (8b) yields
  `- 3\nu \Delta t / h^2` on both off-diagonal neighbors (`- 3\nu \Delta t / h^2 + 6\nu \Delta t / h^2 - 3\nu \Delta t / h^2 = 0`).
  With the printed `2h^2` denominator, the off-diagonal and diagonal diffusion terms do not cancel
  on constant coefficient arrays `\sigma _ _ = c` when `\nu \neq 0`, causing nonzero residual even
  for constant steady states.
- **Formalization**:
  - Counterexample: `erratum_eq12_constant_steady_state_counterexample` in `Errata.lean`.
  - Amended statements: `repaired_eq12_const`, `repaired_eq12_iff_burgersResidual` (`Errata.lean`),
    and `timeCollocResidual_spaceSplineApprox_eq_zero_iff` (`CollocationScheme.lean`).

### 4. Dirichlet Boundary Equations (Eq. (13))

- **Source location**: Section 2, Eq. (13) (`spatimequadraticcubicbsplineburiterative.tex`,
  lines 295–300).
- **Note**: Evaluating the space-time approximation `U(x, t^j) = \delta(x, t^{j-1}) + \delta(x, t^j)`
  from Eqs. (5)–(6) and (8)–(11) at `x_0` and `x_m` gives
  `(\sigma_{-1}^{j-1} + 4\sigma_0^{j-1} + \sigma_1^{j-1}) + (\sigma_{-1}^j + 4\sigma_0^j + \sigma_1^j) = U_0`
  and
  `(\sigma_{m-1}^{j-1} + 4\sigma_m^{j-1} + \sigma_{m+1}^{j-1}) + (\sigma_{m-1}^j + 4\sigma_m^j + \sigma_{m+1}^j) = U_m`.
  Eq. (13) instead prints `\sigma_0^j + 4\sigma_1^j + \sigma_2^j = U_0` (shifted to the interior
  node `x_1`) and omits the `\delta^{j-1}` contribution at both endpoints.
- **Formalization**:
  - Counterexamples: `erratum_eq13_left_boundary_counterexample` and
    `erratum_eq13_missing_prev_step_counterexample` in `Errata.lean`.
  - Amended statements: `repaired_eq13_left_iff`, `repaired_eq13_right_iff` (`Errata.lean`), and
    `spaceTimeSplineApprox_left_boundary_iff`, `spaceTimeSplineApprox_right_boundary_iff`
    (`CollocationScheme.lean`).

### 5. Exact vs. Numerical Boundary Values in Test Problems (a) and (b)

- **Source location**: Section 2.1(a)–(b), Eqs. (15)–(16)
  (`spatimequadraticcubicbsplineburiterative.tex`, lines 339–349 and 409–422; line 418 also prints
  `\ref{13}` in place of `\ref{16}`).
- **Note**:
  1. For Test Problem (a), the text imposes `u(0, t) = u(1, t) = 0`. While `u(0, t) = 0` holds
     identically, the exact shock-like solution (15) satisfies `u(1, t) > 0` strictly for every
     `\nu > 0` and `t > 0` (exponentially small when `\nu \in \{0.01, 0.005\}`, though nonzero).
  2. For Test Problem (b) with `\alpha = 0.4`, `\mu = 0.6`, and `\gamma = 0.125`, the text imposes
     `u(0, t) = 1` and `u(1, t) = 0.2`. The exact travelling front (16) satisfies
     `0.2 < u(x, t) < 1` strictly for all `x, t \in \mathbb{R}`, attaining `1` and `0.2` as its
     far-field spatial limits `x \to -\infty` and `x \to +\infty` rather than at `x = 0` and `x = 1`.
- **Formalization**:
  - Counterexamples and asymptotic characterizations: `erratum_test_a_right_boundary`,
    `erratum_test_b_boundary_values`, and `erratum_test_b_asymptotic_limits` in `Errata.lean` (and
    `shockSolution_one_pos`, `frontSolution_benchmark_mem_Ioo`,
    `tendsto_frontSolution_benchmark_atBot`, `tendsto_frontSolution_benchmark_atTop` in
    `BurgersPDE.lean`).

### 6. Discrete $L_2$ Error Norm Formula

- **Source location**: Section 2.1 (`spatimequadraticcubicbsplineburiterative.tex`, lines 329–336).
- **Note**: The printed discrete `L_2` formula
  `|U - U_N|_2 = \sqrt{\sum_{i=}^n |U_i^j - (U_N)_i^j|}` omits the square on
  `|U_i^j - (U_N)_i^j|` (as well as the lower summation limit and spatial step factor `h`). Without
  squaring the pointwise differences, the expression scales like `\sqrt{|c|}` rather than `|c|`
  under scalar multiplication and is not homogeneous of degree `1`.
- **Formalization**:
  - Counterexample: `erratum_discrete_l2_norm_counterexample` in `Errata.lean`.
  - Amended definitions and homogeneity theorem: `discreteL2Norm`, `unweightedDiscreteL2Norm`
    (`BurgersPDE.lean`), and `repaired_discreteL2Norm_smul` (`Errata.lean`).

## Source & Attribution

- **Title**: *A time-space B-spline integrator for the Burgers' equation*
- **Author(s)**: Idris Dag, Serkan Uğurluoğlu, Nihat Adar
- **Copyright**: Copyright © 2025 Idris Dag, Serkan Uğurluoğlu, Nihat Adar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09408 (`arXiv:2510.09408v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2510_09408` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

Formalized mathematical content:
- **Continuous PDE, IBVP, and exact test solutions (`BurgersPDE.lean`)**: the 1D viscous Burgers'
  equation residual and classical solution predicate on `X × T`, boundary and initial predicates,
  discrete $L_\infty$ and $L_2$ error norms (with triangle and norm-comparison inequalities), and
  classical PDE proofs for both Test Problem (a) (`shockSolution`, via Cole–Hopf reduction to the
  1D heat equation) and Test Problem (b) (`frontSolution`, including travelling-wave shift, strict
  range bounds, and far-field spatial limits).
- **Time and space B-spline bases (`BSplineBases.lean`)**: uniform temporal and spatial grids,
  normalized quadratic temporal B-splines ($C^1$ regularity, Cox–de Boor `BSpline.zBasis` identity,
  repaired piecewise representation, nodal values/derivatives), normalized cubic spatial B-splines
  ($C^2$ regularity, Cox–de Boor identity, repaired piecewise representation, nodal values and
  first/second derivatives), and the tensor-style space-time expansion `spaceTimeSplineApprox`.
- **Collocation scheme, linearization, and relaxation (`CollocationScheme.lean`)**: reduction of
  the grid PDE residual to `timeCollocResidual`, repaired tridiagonal algebraic step equivalence,
  repaired Dirichlet boundary equations and ghost elimination, linearized tridiagonal step matrix
  with conditional strict row diagonal dominance, invertibility, and unique solvability under
  explicit cell-Péclet boundary bounds and interior step-size bounds, and iterative relaxation
  midpoint and strict contraction identities.
- **Initial-condition system and pipeline witness (`InitialCondition.lean`)**: boundary-eliminated
  initial-condition tridiagonal matrix `initSplineMatrix` with unconditional row dominance margin
  at least `2`, Varah $\ell_\infty$ inverse stability, unique initial spline coefficient recovery,
  and a concrete single-step intended-domain witness `exists_collocation_pipeline_witness` built on
  `shockSolution`.
- **Source discrepancies (`Errata.lean`, `## Formalization Notes`)**: Lean counterexamples on the genuine
  spline, matrix, norm, and PDE carriers paired with sharp amended statements for six
  mathematical discrepancies identified in the preprint.

Scope boundaries:
- Unique solvability of each linearized time step (`existsUnique_linearizedStep_coeffs`) is proved
  conditionally under explicit boundary cell-Péclet and interior step-size hypotheses, and
  instantiated concretely for one step on `shockSolution` (`exists_collocation_pipeline_witness`);
  no multi-step convergence proof for the nonlinear Picard-relaxed iteration is claimed.
- Floating-point numerical experiments, tables, and plots (Tables 4–5 and Figs. 1–9 in Section
  2.1) are not executed in Lean.

## Section-to-Module Mapping

| Preprint section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2510_09408.lean`](Papers/arxiv_2510_09408/) | Re-exports all paper modules |
| Section 1, Section 2.1 (norms & Eqs. 15–16) | [`BurgersPDE.lean`](Papers/arxiv_2510_09408/BurgersPDE.lean) | `burgersResidual`, `IsClassicalBurgersSolutionOn`, `discreteLInfNorm`, `discreteL2Norm`, `shockSolution`, `isClassicalBurgersSolutionOn_shockSolution`, `frontSolution`, `isClassicalBurgersSolutionOn_frontSolution` |
| Section 2 (Eqs. 4–9, 11; Tables 1–2) | [`BSplineBases.lean`](Papers/arxiv_2510_09408/BSplineBases.lean) | `gridPoint`, `quadBSpline`, `contDiff_one_quadBSpline`, `cubicBSpline`, `contDiff_two_cubicBSpline`, `timeSplineApprox`, `spaceSplineApprox`, `spaceTimeSplineApprox` |
| Section 2 (Eqs. 8b, 12–14) | [`CollocationScheme.lean`](Papers/arxiv_2510_09408/CollocationScheme.lean) | `timeCollocResidual`, `nodalSplineVal`, `linearizedStepMatrix`, `isStrictlyRowDiagDominant_linearizedStepMatrix`, `existsUnique_linearizedStep_coeffs`, `relaxStep`, `abs_relaxStep_sub_lt` |
| Section 2 (initial system) & pipeline witness | [`InitialCondition.lean`](Papers/arxiv_2510_09408/InitialCondition.lean) | `initSplineMatrix`, `two_le_rowDomMargin_initSplineMatrix`, `norm_inv_mulVec_initSplineMatrix_le`, `existsUnique_initSplineCoeffs`, `exists_collocation_pipeline_witness` |
| Section 2 & Section 2.1 discrepancies | [`Errata.lean`](Papers/arxiv_2510_09408/Errata.lean) | `erratum_eq4_prefactor_counterexample`, `erratum_table1_sign_shift_counterexample`, `erratum_eq7_branch3_discontinuity`, `erratum_table2_deriv_sign_counterexample`, `erratum_eq8a_index_counterexample`, `erratum_eq12_constant_steady_state_counterexample`, `erratum_eq13_left_boundary_counterexample`, `erratum_eq13_missing_prev_step_counterexample`, `erratum_test_a_right_boundary`, `erratum_test_b_boundary_values`, `erratum_discrete_l2_norm_counterexample` |
