# High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA Airfoil Profiles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, finite-difference and Cartesian ghost-cell
constructions, scale-invariant weighted least-squares boundary extrapolation operators, and smooth
and discontinuous asymptotic accuracy theorems from `arXiv:2501.17590v1`.

## Formalization Notes

The notes below record three statement discrepancies in Section 3 of the
compiled LaTeX source `BMZ18.tex` (`arXiv:2501.17590v1`, Antonio
Baeza, Pep Mulet, and David Zorío, *High Order Extrapolation Techniques for WENO Finite-Difference
Schemes Applied to NACA Airfoil Profiles*, DOI: `10.1007/978-3-319-63082-3_6`), where the six-page
conference chapter condenses the authors' full analysis in *Journal of Scientific Computing* **69**
(2016), 170–200 (Baeza, Mulet, and Zorío 2016). Each item pairs a compiling Lean 4 counterexample
to the literal printed wording with a proof of the repaired mathematical statement.

---

### 1. Substencil Interpolating Polynomial Degree and Node Indices

- **Source location**: `BMZ18.tex`, Section 3, lines 278–283
  (`arXiv:2501.17590v1`).
- **Printed statement**: Following the smoothness-indicator formula for each substencil
  `{x_k, ..., x_{k + r_0}}` (`0 ≤ k ≤ R - r_0`), lines 282–283 write:
  > *"where $p_k$ is the polynomial of degree at most $k$ such that $p_k(x_{i+j}) = u_{i+j}$ for
  > $0 \le j \le r_0$, $0 \le i \le R - r_0$."*
- **Note**: Two index/degree slips occur in this clause:
  1. Writing *"degree at most $k$"* instead of *"degree at most $r_0$"* restricts $p_0$ ($k = 0$)
     to constant polynomials, which cannot interpolate $r_0 + 1 \ge 2$ non-constant nodal values
     (and would vanish under all derivatives $\ell \ge 1$ in $I_0$).
  2. Writing $p_k(x_{i+j}) = u_{i+j}$ quantified over all $0 \le i \le R - r_0$ (rather than fixing
     $i = k$) forces a single polynomial $p_k$ to interpolate all $R + 1$ stencil nodes
     $x_0, \dots, x_R$, which has no solution of degree at most $r_0$ for generic smooth data when
     $r_0 < R$.
- **Lean counterexamples** (`Papers/arxiv_2501_17590/ExtrapolationOperators.lean`):
  - `Papers.arxiv_2501_17590.not_exists_degreeLE_zero_interp_linear`: on the Section 4 parameter
    triple `(R, r, r_0) = (8, 4, 2)` and any uniform stencil `x_j = x_0 + j h` (`0 < h`), smooth
    linear data `u_j = x_j` admits no polynomial in `Polynomial.degreeLE ℝ 0` interpolating
    `{x_0, x_1, x_2}`.
  - `Papers.arxiv_2501_17590.not_exists_degreeLE_two_interp_all_substencils`: on `(R, r, r_0) =
    (8, 4, 2)` and `0 < h`, smooth cubic data `u_m = x_m^3` admits no polynomial in
    `Polynomial.degreeLE ℝ 2` satisfying `p(x_{i+j}) = u_{i+j}` for all `0 ≤ i ≤ 6` and
    `0 ≤ j ≤ 2`.
- **Formalized statement**: Matching Section 2.2 of Baeza, Mulet, and Zorío (2016), for each
  `0 ≤ k ≤ R - r_0`, `p_k` (`Papers.arxiv_2501_17590.substencilPoly`) is the unique polynomial in
  `Polynomial.degreeLE ℝ r_0` satisfying `p_k(x_{k+j}) = u_{k+j}` for `0 ≤ j ≤ r_0`
  (`Papers.arxiv_2501_17590.existsUnique_substencilPoly`).

---

### 2. Regularity Order in the Smooth Global-Weight Asymptotic Law

- **Source location**: `BMZ18.tex`, Section 3, lines 296–298 and 302
  (`arXiv:2501.17590v1`).
- **Printed statement**: Lines 296–302 state that the global average weight $\omega$ satisfies
  $$\omega = 1 - \mathcal{O}(h^{2 c_s}) \quad \text{if the stencil is } C^{r_0} \text{ with a } s\text{-th order zero derivative}, \qquad c_s := \max\{r_0 - s, 0\}.$$
- **Note**: Obtaining $I_k - I_j = \mathcal{O}(h^{r_0 + s + 2})$ for $0 \le s < r_0$
  requires expanding $u$ to order $r_0$ with an $\mathcal{O}(h^{r_0 + 1})$ Lagrange interpolation
  remainder across the $(r_0 + 1)$-point substencils, which requires $C^{r_0 + 1}$ regularity
  (as stated in Proposition 1 of Baeza, Mulet, and Zorío 2016, *J. Sci. Comput.* **69**, p. 176;
  and $C^{s + 1}$ to resolve a nonzero $(s + 1)$-st derivative when $s \ge r_0$) rather than
  $C^{r_0}$ alone. Under $C^{r_0}$ regularity without bounded $(r_0 + 1)$-st derivatives, the
  substencil remainder can be $\Theta(h^{r_0 + \alpha})$ ($0 < \alpha < 1$), degrading $1 - \omega$
  to $\Theta(h^{2(r_0 - 1 + \alpha)})$.
- **Lean counterexample** (`Papers/arxiv_2501_17590/SmoothAsymptotics.lean`):
  - `Papers.arxiv_2501_17590.erratumSmoothCounterexample` defines $u(x) = x + x^2 \sqrt{|x|}$ on
    $\mathbb{R}$. On the Section 4 parameters `(R, r, r_0) = (8, 4, 2)` at $x_0 = 0$:
    - $u \in C^2(\mathbb{R}) = C^{r_0}(\mathbb{R})$ globally
      (`Papers.arxiv_2501_17590.contDiff_two_erratumSmoothCounterexample`),
    - $u'(0) = 1 \neq 0$ (`Papers.arxiv_2501_17590.deriv_erratumSmoothCounterexample_zero`), so
      $s = 0$, $c_0 = \max\{2 - 0, 0\} = 2$, and the claimed rate is $1 - \omega(h) =
      \mathcal{O}(h^4)$,
    - all smoothness indicators $I_k(h)$ are strictly positive for every $h > 0$
      (`Papers.arxiv_2501_17590.smoothnessIndicator_erratumSmoothCounterexample_pos`), yet
    - $I_1(h) - I_0(h) = (3 + 9\sqrt{3} - 12\sqrt{2}) h^{7/2} + \mathcal{O}(h^5)$, forcing
      $(1 - \omega(h)) / h^3 \ge 1 / 6272$ for small $h > 0$ and refuting
      $|\omega(h) - 1| = \mathcal{O}(h^4)$
      (`Papers.arxiv_2501_17590.not_exists_stencilGlobalWeight_erratumSmoothCounterexample_quartic_bound`).
- **Formalized statement**: Under $u \in C^{\max(r_0 + 1, s + 1)}$ (`C^{r_0 + 1}` whenever
  $s \le r_0$) with $u^{(1)}(x_0) = \dots = u^{(s)}(x_0) = 0$ and $u^{(s+1)}(x_0) \neq 0$, all
  $I_k(h)$ are strictly positive for small $h > 0$ and $1 - \omega(h) \le C h^{2 c_s}$
  (`Papers.arxiv_2501_17590.exists_smooth_stencilGlobalWeight_asymptotics`).

---

### 3. Stencil-Length Condition `2 r_0 ≤ R` and Non-Zero Denominator Guard for Discontinuous Decay

- **Source location**: `BMZ18.tex`, Section 3, lines 293–301
  (`arXiv:2501.17590v1`).
- **Printed statement**: Lines 293–300 define $\omega = (R - r_0 + 1)^2 / \bigl((\sum_k I_k)(\sum_k 1/I_k)\bigr)$ and state that
  $$\omega = \mathcal{O}(h^2) \quad \text{if the stencil contains a discontinuity,}$$
  under the Section 3 standing relation $r_0 \le r \le R$ (note that Figure 1 illustrates $R = 3$,
  whereas Section 4 uses $R = 8, r = 4, r_0 = 2$).
- **Note**: Two conditions govern this bound:
  1. **Stencil length ($2 r_0 \le R$)**: The harmonic-arithmetic decay $\omega \le (R - r_0 + 1)^2
     I_{k_{\mathrm{sm}}} / I_{k_{\mathrm{jump}}} = \mathcal{O}(h^2)$ requires at least one candidate
     substencil $\{x_{k_{\mathrm{sm}}}, \dots, x_{k_{\mathrm{sm}} + r_0}\}$ to lie inside a smooth
     region while another crosses the jump. When $r_0 \le R < 2 r_0$, the central cell
     $(x_{R - r_0}, x_{r_0})$ belongs to *every* substencil $\{x_k, \dots, x_{k + r_0}\}$ ($0 \le k
     \le R - r_0$), so a single interior jump in $(x_{R - r_0}, x_{r_0})$ makes every $I_k(h) =
     \Theta(1)$ and keeps $\omega(h)$ bounded away from zero as $h \to 0^+$.
  2. **Non-vanishing denominators ($I_k \neq 0$)**: Because the unregularized formula divides by
     each $I_k$, any flat substencil where $I_k = 0$ hits $1 / 0$ (and under totalized `0⁻¹ = 0`,
     drops the zero indicator from $\sum_k I_k^{-1}$ so $\omega(h)$ remains a positive $\Theta(1)$
     constant instead of decaying as $\mathcal{O}(h^2)$).
- **Lean counterexamples** (`Papers/arxiv_2501_17590/DiscontinuityAndAirfoil.lean`):
  - Combining Figure 1's $R = 3$ with $r = 2, r_0 = 2$ (`R < 2 r_0`), let
    $u(x) = x$ for $x < 0$ and $u(x) = x + 1$ for $x \ge 0$
    (`Papers.arxiv_2501_17590.erratumJumpCounterexample`), which is $C^\infty$ with derivative
    $1$ on $(-\infty, 0)$ and $[0, \infty)$ and has a unit jump at $0$
    (`Papers.arxiv_2501_17590.not_continuousAt_erratumJumpCounterexample_zero`). On the uniform
    stencil $x_j = (j - \tfrac{3}{2}) h$ ($h > 0$), $0 \in (x_1, x_2)$ lies strictly inside the
    stencil, $I_0(h) = h^2 + h + \tfrac{19}{12} > 0$, $I_1(h) = h^2 + 3h + \tfrac{43}{12} > 0$,
    and $\lim_{h \to 0^+} \omega(h) = \tfrac{817}{961} > 0$
    (`Papers.arxiv_2501_17590.tendsto_stencilGlobalWeight_erratumJump`), refuting
    $\omega(h) = \mathcal{O}(h^2)$
    (`Papers.arxiv_2501_17590.not_exists_stencilGlobalWeight_erratumJump_sq_bound`).
  - On $(R, r, r_0) = (8, 4, 2)$ and the piecewise-constant step profile $u(x) = 0$ ($x < 0$),
    $u(x) = 1$ ($x \ge 0$) at $\tau = 3/2$, $I_2(h) = 0$ for all $h > 0$ and Lean's totalized
    global weight equals a positive constant independent of $h$, refuting $\omega(h) \le C h^2$
    without $I_k \neq 0$ (`Papers.arxiv_2501_17590.not_exists_stencilGlobalWeight_step_sq_bound`).
- **Formalized statement**: Whenever $2 r_0 \le R$ (including Section 4's $R = 8, r_0 = 2$) and the
  unregularized denominators satisfy $I_k(h) \neq 0$, every isolated jump in $(x_0, x_R)$ between
  piecewise-$C^1$ branches satisfies $I_k(h) > 0$, $\omega(h) = \mathcal{O}(h^2)$, and
  $\mathcal{O}(h)$ non-oscillatory fallback to $u(x_*)$ without any first-derivative
  restriction (`Papers.arxiv_2501_17590.exists_stencilGlobalWeight_discontinuous_bound`,
  `Papers.arxiv_2501_17590.exists_weightedExtrapolation_firstOrder_fallback`). Moreover, if the
  branches have non-vanishing derivatives of *any* finite orders $s_L + 1, s_R + 1 \ge 1$ at $x_d$,
  then $I_k(h) > 0$ holds unconditionally for small $h > 0$
  (`Papers.arxiv_2501_17590.exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero`,
  `Papers.arxiv_2501_17590.exists_weightedExtrapolation_firstOrder_fallback_of_iteratedDeriv_ne_zero`).

## Source & Attribution

- **Title**: *High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA Airfoil Profiles*
- **Author(s)**: Antonio Baeza, Pep Mulet, David Zorío
- **Copyright**: Copyright © 2025 Antonio Baeza, Pep Mulet, David Zorío (retained under CC BY 4.0). Accepted-manuscript provenance note retained from `BMZ18.tex`: accepted for publication after peer review; Version of Record available at https://doi.org/10.1007/978-3-319-63082-3_6.
- **Source**: https://arxiv.org/abs/2501.17590 (`arXiv:2501.17590v1`, submitted 2025-01-29); DOI: https://doi.org/10.1007/978-3-319-63082-3_6; Baeza, A., Mulet, P., Zorío, D. (2017), *High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA Airfoil Profiles*, in *Numerical Mathematics and Advanced Applications — ENUMATH 2015*, Lecture Notes in Computational Science and Engineering, vol. 112, Springer.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_17590/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, and theorems across the six modules under
[`Papers/arxiv_2501_17590/`](Papers/arxiv_2501_17590/) are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero imported
megatheorems.

- **Covered mathematical content (Sections 2–5)**:
  - Multi-dimensional hyperbolic conservation laws $u_t + \nabla \cdot f(u) = 0$ on
    `EuclideanSpace ℝ (Fin d)` and one-dimensional cell-centered Shu–Osher conservative
    finite-difference discretization with third-order SSP Runge–Kutta time stepping, exact $2k$
    boundary ghost-cell count, fifth-order linear ideal-weight WENO5 consistency, full nonlinear
    Jiang–Shu WENO5 reconstruction (`weno5FluxPos`, `weno5FluxNeg`, `weno5SplitFlux`), and
    Donat–Marquina (1996) / Marquina–Mulet (2003) characteristic flux splitting on biorthogonal
    eigenframes (`donatMarquinaInterfaceFlux`, `donatMarquinaWeno5Flux`) with uniform compact
    $\mathcal{O}(h^5)$ truncation bounds on $C^6$ system fluxes (Section 2.1).
  - Two-dimensional Cartesian embedded-boundary meshing $\mathcal{D} = ((\bar{x} + h_x \mathbb{Z})
    \times (\bar{y} + h_y \mathbb{Z})) \cap \Omega$, width-$k$ ghost cells, metric-projection
    existence of closest boundary points $P_0 \in \partial \Omega$ and interior normals
    $\overrightarrow{n}(P) = \overrightarrow{P P_0}$, angle-driven selection between vertical and
    horizontal mesh lines, the full Section 2.2 Steps 1–3 Cartesian grid-to-normal-line
    interpolation and resampling pipeline (`cartesianGridPatchNode`, `cartesianGridToNormalValues`,
    `normalLineResampleValues`, `cartesianBoundaryExtrapolation`, `cartesianReflectingGhostVel`)
    with exact constant and 2D affine reproduction (`cartesianBoundaryExtrapolation_affine`), and
    two-dimensional compressible Euler reflecting slip-wall velocity reconstruction with
    kinetic-energy/pressure invariance and normal/tangent orientation invariance (Section 2.2).
  - Scale- and translation-invariant weighted boundary extrapolation on uniform $(R + 1)$-node
    stencils: closest-node index $j_0$, substencil Lagrange polynomials $p_k$ and Jiang–Shu-type
    smoothness indicators $I_k$, discrete Vandermonde least-squares polynomials $p$ of degree at
    most $r$ ($r \le R$) with $(r + 1)$-st order Taylor accuracy, the harmonic-arithmetic global
    average weight $\omega \in (0, 1]$, smooth asymptotic accuracy $\omega = 1 - \mathcal{O}(h^{2 c_s})$
    ($c_s = \max\{r_0 - s, 0\}$) and $\mathcal{O}(h^{\min(r + 1, 2 c_s + s + 1)})$ blended
    extrapolation error, and discontinuous weight suppression $\omega = \mathcal{O}(h^2)$ with
    $\mathcal{O}(h)$ non-oscillatory fallback when $2 r_0 \le R$ (Section 3).
  - Concrete instantiation of the Section 4 supersonic benchmark configuration: curved NACA0012
    airfoil profile and open exterior fluid domain $\Omega_{\mathrm{NACA0012}} \subset \mathbb{R}^2$,
    ghost-cell and closest-boundary-point witnesses, two-dimensional compressible Euler flow with
    adiabatic constant $\gamma = 7 / 5 = 1.4$ and Mach-2 freestream state, fifth-order $\mathcal{O}(h^5)$
    smooth accuracy, $\mathcal{O}(h^2)$ shock-weight decay, and 2D affine Cartesian Steps 1–3
    reproduction on $(R, r, r_0) = (8, 4, 2)$, and orientation-invariant reflecting-wall ghost
    velocity reconstruction (Sections 4–5).
- **Numerical simulation figures**: In Section 4, the empirical $T = 5$ CFD density and pressure
  contour plots referenced in Figure 2 are numerical simulation outputs rather than
  formal mathematical theorem statements and are outside formal proof scope.

## Section-to-Module Mapping

| Paper Section (`BMZ18.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1 1D Shu–Osher discretization, linear WENO5 consistency & RK3 | [`ShuOsherScheme.lean`](Papers/arxiv_2501_17590/ShuOsherScheme.lean) | `coordUpdate`, `cellCenter`, `ghostIndexSet1D`, `card_ghostIndexSet1D`, `shuOsherSpatialOp`, `sum_shuOsherSpatialOp_Ico`, `fluxSplitPos`, `fluxSplitNeg`, `weno5LinearSplitFlux`, `exists_weno5LinearFluxPos_truncation_bound_Icc`, `tvdrk3Step_shuOsherSampledOp_const` |
| §2.1 Nonlinear Jiang–Shu WENO5 & Donat–Marquina characteristic flux splitting | [`DonatMarquinaWeno5.lean`](Papers/arxiv_2501_17590/DonatMarquinaWeno5.lean) | `weno5FluxPos`, `weno5FluxNeg`, `weno5SplitFlux`, `exists_weno5FluxPos_truncation_bound_Icc`, `exists_weno5SplitFlux_truncation_bound_Icc`, `CharEigenframe`, `IsBiorthogonalFrame`, `donatMarquinaInterfaceFlux`, `donatMarquinaWeno5Flux`, `donatMarquinaWeno5Flux_const`, `exists_donatMarquinaWeno5Flux_truncation_bound_Icc` |
| §2.1–2.2 Conservation laws, 2D Cartesian meshing, Steps 1–3 pipeline & Euler reflecting BCs | [`MeshingAndScheme.lean`](Papers/arxiv_2501_17590/MeshingAndScheme.lean) | `fluxDivergence`, `IsConservationLawSolution`, `computationalDomain`, `IsGhostCell`, `exists_isClosestBoundaryPoint`, `useVerticalMeshLines`, `cartesianGridPatchNode`, `cartesianGridToNormalValues`, `normalLineResampleValues`, `cartesianBoundaryExtrapolation`, `cartesianBoundaryExtrapolation_affine`, `selectBoundaryExtrapolation`, `reflectingGhostVel`, `cartesianReflectingGhostVel`, `reflectingGhostVel_swap_points` |
| §1 & §3 Extrapolation operators, smoothness indicators, discrete least squares & global weights | [`ExtrapolationOperators.lean`](Papers/arxiv_2501_17590/ExtrapolationOperators.lean) | `uniformStencilNode`, `closestStencilIndex`, `substencilPoly`, `existsUnique_substencilPoly`, `smoothnessIndicator`, `smoothnessIndicator_eq_zero_one`, `exists_smoothnessIndicator_quadDiff_bounds`, `leastSquaresPoly`, `existsUnique_isLeastSquaresPoly`, `globalAverageWeight`, `stencilGlobalWeight`, `weightedExtrapolation` |
| §3–§5 Smooth accuracy, `ω = 1 - O(h^{2 c_s})`, fifth-order `(8, 4, 2)` rate & $C^{r_0}$ sharpness | [`SmoothAsymptotics.lean`](Papers/arxiv_2501_17590/SmoothAsymptotics.lean) | `leastSquaresLebesgueConst`, `exists_leastSquaresPoly_taylor_error_bound`, `exists_smooth_stencilGlobalWeight_asymptotics`, `exists_weightedExtrapolation_smooth_error_bound`, `exists_weightedExtrapolation_fifth_order_bound`, `erratumSmoothCounterexample` |
| §3–§5 Discontinuous `ω = O(h^2)` decay, `O(h)` fallback, `R < 2 r_0` / `I_k = 0` sharpness & §4 NACA0012 Mach-2 Euler | [`DiscontinuityAndAirfoil.lean`](Papers/arxiv_2501_17590/DiscontinuityAndAirfoil.lean) | `stencilGlobalWeight_le_of_lipschitz_and_jump`, `exists_stencilGlobalWeight_discontinuous_bound`, `exists_weightedExtrapolation_firstOrder_fallback`, `exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero`, `erratumJumpCounterexample`, `not_exists_stencilGlobalWeight_step_sq_bound`, `naca0012Body`, `naca0012Exterior`, `isGhostCell_nacaQuarterChord`, `machTwoEulerCons`, `nacaReflectingGhostVel`, `nacaBoundaryExtrapolation_weighted_affine` |
