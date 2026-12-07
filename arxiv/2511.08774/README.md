# Formalization of *A Particle method for stationary transport equations* (`arXiv:2511.08774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
of Rafael Bailo, Julie Binard, Pierre Degond, and Pascal Noble, *A Particle method for stationary
transport equations* (`arXiv:2511.08774v1`, `sample.tex`).

## Scope

- **Root module**: `Papers/arxiv_2511_08774.lean` (re-exporting all 17 leaf modules under
  `namespace Papers.arxiv_2511_08774`).
- **Mathematical coverage**: Formalizes all compiled mathematical definitions, assumptions, lemmas,
  propositions, theorems, corollaries, and proofs across Sections 1–4 and Appendix A of
  `arXiv:2511.08774v1`, including:
  - Characteristic flow geometry, positive invariance, non-intersection, representation formula,
    Liouville identity, change of variables, classical well-posedness, and Appendix A global
    completeness (`prop_ex_flow`, `prop_caract_domain`);
  - Smoothed particle convolution estimates (`lemma_diff_u_uh`), Raviart lattice quadrature
    (`th_quadrature_Raviard` via `PaperLib.NumericalAnalysis.Quadrature.LatticeSobolev`),
    particle ODE systems (`prop_syst_u_k`, `corr_syst_rho_k`), and a priori ODE bounds
    (`lemma_bound_wk_rhok`);
  - Fully discrete two-sided Euler scheme, uniform slab/tube-cover estimates (`lemma_x_ball`),
    quadrature error estimate `(eq_bound_Dx)`, Euler convergence (`lemma_euler_cv`), the sharpened
    main convergence theorems (`th_cv_scheme`, `th_cv_scheme_intro`), error splitting
    (`remark_terms_th`), and a concrete joint non-vacuity witness
    (`exists_th_cv_scheme_nonvacuous_witness`);
  - Two-dimensional numerical implementation (normalized cubic spline kernel, rectangular domain,
    cutoff indices, finite sum `(eq_numTest_u)`, 9-cell linked list), linear transport test cases
    (Tables `tab_param`/`tab_param_num`, exact flat solutions, `eq_error_constant_height`,
    `eq_error_constant_height2`, `z₁`/`z₂`/`z₃`), dry-area piecewise transport solutions, and the
    landscape evolution PDE models and time-lagged scheme (Tables
    `tab_param_landscape`/`tab_param_num_landscape`, inflow bound, equilibrium and step witnesses).
- **Numerical figures**: The experimental simulation plots in Sections 4.2 and 4.3 are empirical
  numerical runs of the scheme rather than theorem statements; all surrounding mathematical formulas,
  tables, PDE systems, exact solutions, convergence bounds, and analytic properties are formalized.
- **Formalization notes**: Six repairable literal-text discrepancies (seven counterexample theorems)
  are proved under standard Lean axioms together with adjusted formulations and all downstream
  theorems; see [Formalization Notes](#formalization-notes) for details.

## Formalization Notes

This section records the source-text discrepancies identified during the Lean 4 formalization of
Rafael Bailo, Julie Binard, Pierre Degond, and Pascal Noble, *A Particle method for stationary
transport equations* (`arXiv:2511.08774v1`, `sample.tex`). Each item is a repairable literal-text
discrepancy: we provide a compiling counterexample theorem in `namespace Papers.arxiv_2511_08774`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying all standing
hypotheses of the paper, together with the sharp adjusted definitions/hypotheses and full proofs of
all downstream theorems.

---

### 1. Backward Euler Recurrence for `ρ` and `ω` in `(eq_syst_part_discret)`

- **Source location**: Section 3.3, equations `(eq_syst_part_discret)`, `(eq_discret_w)`, and
  `(eq_discret_rho)` (`sample.tex:733-741`, `arXiv:2511.08774v1`).
- **Note**: The paper writes the same forward update formulas
  `x_k^{j+1} = x_k^j + Δs a(x_k^j)`, `ω_k^{j+1} = ω_k^j (1 + Δs (div a)(x_k^j))`, and
  `ρ_k^{j+1} = ρ_k^j - Δs a₀(x_k^j) ρ_k^j + Δs ω_k^j S(x_k^j)` for all indices `j ≥ n_ℓ`,
  including the negative-time indices `n_ℓ ≤ j < 0` backing up from `j = 0` into `(-ℓ, 0)`. For
  `j < 0`, advancing from `j + 1` down to `j` makes those equations implicit, and without a small
  step-size assumption the backward `j = -1 → 0` equation can have no solution even on `U = ℝ²`
  with smooth bounded `C^∞ ∩ W^{2,∞}` data:
  1. When `a₀ ≡ 1`, `S ≡ 0`, `Δs = 1`, `a ≡ (1, 0)`, and `g ≡ 1`, the `ρ` equation at `j = -1`
     gives `ρ_0^0 = ρ_0^{-1}(1 - 1·1) + 0 = 0`, contradicting `ρ_0^0 = Δs ε^{d-1} a₁(0, ξ₀) g(ξ₀) = 1`.
  2. When `a(x) = (1 - ½ sin(2(x₁ + 1)), 0)`, `a₀ ≡ 0`, `S ≡ 0`, `g ≡ 1`, and `Δs = 1`, the `x`
     equation forces `(x_0^{-1})₁ = -1`, so `1 + Δs (div a)(x_0^{-1}) = 1 - cos(0) = 0` and the `ω`
     equation forces `ω_0^0 = 0`, contradicting `ω_0^0 = 1 - ½ sin(2) > 0`.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_08774.erratum_eq_syst_part_discret_backward_rho`
    (`Papers/arxiv_2511_08774/DiscreteScheme.lean`)
  - `Papers.arxiv_2511_08774.erratum_eq_syst_part_discret_backward_w`
    (`Papers/arxiv_2511_08774/DiscreteScheme.lean`)
- **Repair formalized**: Define the two-sided explicit Euler trajectory
  `(eulerPos, eulerWeight, eulerRho)` stepping forward by `+Δs` for `j ≥ 0` and backward from `j`
  to `j - 1` by `-Δs` for `j ≤ 0`, matching both `x_k'(s) = a(x_k(s))`,
  `ω_k'(s) = (div a)(x_k(s)) ω_k(s)`, and `ρ_k'(s) = -a₀(x_k(s)) ρ_k(s) + S(x_k(s)) ω_k(s)`
  explicitly in both time directions (`DiscreteScheme.lean`, `EulerPosConvergence.lean`,
  `EulerConvergence.lean`).

---

### 2. Boundary Re-Entry / Regularity Tube Domain in Theorem `th_cv_scheme`

- **Source location**: Section 3.4, Theorem `th_cv_scheme`
  (`sample.tex:949-980`, `arXiv:2511.08774v1`).
- **Note**: Literally stated, Theorem `th_cv_scheme` assumes `HasRegData`,
  `a ∈ C^{d+1}(V)`, `a₀, S ∈ C^d(V)`, and `∇(Φ⁻¹) ∈ L^∞(V)` only on `V = Φ(Ω_ℓ)` (with no
  hypothesis preventing discrete Euler steps `x_k^j` with `j ≥ n_ℓ` from stepping outside `V` near
  the inflow boundary `Φ({-ℓ} × ℝ^{d-1})` and re-entering the support ball `B_d(x, δ)` around
  `x ∈ X` with unbounded or singular evaluations of `a`, `a₀`, `S` outside `V`).
- **Explicit counterexample**: On `d = 2`, `ℓ = 1`, `δ = 1/2`, `X = {(1, 0)}`, and radial cubic
  spline kernel `ζ = cubicSplineBase`, constructing `U = V = Φ(Ω_1) = {y | e^{-8} - 1 < y₁}`
  with smooth incoming velocity `a` on `V` and an exterior singularity at `y₁ < e^{-8} - 1` makes
  every literal hypothesis of `th_cv_scheme` hold on `V`, yet for arbitrarily small `h, ε, Δs`
  satisfying `Δs ≤ ε ≤ h`, a particle stepping from `x_k^{-N₀} ∉ V` re-enters `(1, 0)` with
  arbitrarily large discrete mass `ρ_k^{-N₀}`, falsifying any uniform bound
  `C₁ h² + C₂ (ε / h)² + C₃ (Δs / h)`.
- **Lean counterexample**:
  - `Papers.arxiv_2511_08774.erratum_th_cv_scheme_boundary_reentry`
    (`Papers/arxiv_2511_08774/ConvergenceErrata.lean`)
- **Repair formalized**: Require a slightly larger inflow tube `ℓ < ℓ'` with `Ω_{ℓ'} ⊆ Ω` on
  which the PDE holds and `a ∈ C^{d+1}(U)`, `a₀, S ∈ C^d(V')`, and `HasRegData V' a g a₀ S` hold
  on `V' = Φ(Ω_{ℓ'})`, together with `∇(Φ⁻¹) ∈ L^∞(V)` on `V = Φ(Ω_ℓ)` (`th_cv_scheme` and
  `th_cv_scheme_intro` in `Papers/arxiv_2511_08774/Convergence.lean`). Under `C₀ Δs ≤ h`, all
  discrete particles contributing near `X` remain inside `V'` and satisfy the error estimate, as
  also demonstrated by the joint non-vacuity witness `exists_th_cv_scheme_nonvacuous_witness`.

---

### 3. Literal Cubic Spline Kernel Formula in Section 4.1

- **Source location**: Section 4.1, `\paragraph{The kernel function $\zeta^h$}`
  (`sample.tex:1289-1298`, `arXiv:2511.08774v1`).
- **Note**: The printed 2D cubic spline formula sets `q = |x| / (4h)`, prefactor
  `10 / (7 π h²)`, and second branch `(1/4)(2 - q³)` for `1 ≤ q ≤ 2`. Taken literally, this
  function:
  1. is negative on `(2^(1/3), 2]` (e.g., at `‖x‖ = 6h`, where `q = 3/2` and `2 - (3/2)^3 = -11/8 < 0`),
  2. does not vanish outside `closedBall 0 h` (nonzero up to `‖x‖ = 8h`), and
  3. jumps from `-15 / (7 π h²)` to `0` at `‖x‖ = 8h`, so it is not continuous (let alone `C²(ℝ²)`)
     and does not integrate to `1`.
- **Lean counterexample**:
  - `Papers.arxiv_2511_08774.erratum_cubic_spline_literal`
    (`Papers/arxiv_2511_08774/CubicSplineKernel.lean`)
- **Repair formalized**: The standard normalized 2D Monaghan cubic B-spline
  (`cubicSplineBase`, `cubicSplineKernel` in `Papers/arxiv_2511_08774/CubicSplineKernel.lean`)
  with `q = 2‖x‖ / h` (smoothing length `h_sph = h / 2`), prefactor `40 / (7 π h²)`, and
  second branch `(1/4)(2 - q)³` on `1 ≤ q ≤ 2`, proved to satisfy `IsRadialKernel 2` (compact
  support in `closedBall 0 1`, non-negative, unit integral on `ℝ²`) and `ContDiff ℝ 2` on `ℝ²`.

---

### 4. Missing Absolute Values in Relative Error `(eq_l2_relative_error)`

- **Source location**: Section 4.2, equation `(eq_l2_relative_error)`
  (`sample.tex:1464-1468`, `arXiv:2511.08774v1`).
- **Note**: The display defines the `ℓ^∞` relative error as
  `max_{i,j} (ũ(i dx, j dy) - u(i dx, j dy)) / max_{i,j} u(i dx, j dy)` without absolute value
  bars around `ũ - u` (and `u`), which produces negative values whenever `ũ < u` everywhere on
  the grid (e.g., `-1/2` when `u ≡ 1` and `ũ ≡ 1/2`).
- **Lean counterexample**:
  - `Papers.arxiv_2511_08774.erratum_eq_l2_relative_error`
    (`Papers/arxiv_2511_08774/LinearTests.lean`)
- **Repair formalized**: `linfRelError` in `Papers/arxiv_2511_08774/LinearTests.lean` takes
  `|ũ - u|` in the numerator and `|u|` in the denominator, matching the true `ℓ^∞` relative error.

---

### 5. Monotonicity Claim for Longitudinal Perturbation `z₂(x, 0)`

- **Source location**: Section 4.2, prose immediately following Figure `fig_3` and `(eq_function_z2)`
  (`sample.tex:1628`, `arXiv:2511.08774v1`).
- **Note**: The text writes *"We can see that the function `x ↦ z₂(x, 0)` is strictly
  decreasing. Thus the vector field `a` does not vanish."* Because
  `z₂(x, y) = 20 u₀ cos(8π x / L_x)` is oscillatory, `x ↦ z₂(x, 0)` is not monotone on `[0, L_x]`:
  `z₂(1/8, 0) = -20 u₀ < 20 u₀ = z₂(1/4, 0)`. What Figure `fig_3_profile` (`profil_surface.png`)
  shows is the full bed height `x ↦ tan θ (L_x - x) + z₂(x, 0)`, whose derivative
  `-tan θ - (4π/25) sin(8π x)` is strictly negative everywhere.
- **Lean counterexample**:
  - `Papers.arxiv_2511_08774.erratum_z2_not_strictly_decreasing`
    (`Papers/arxiv_2511_08774/LinearTests.lean`)
- **Repair formalized**: `strictAntiOn_bottomSurface_z2` proves strict decrease of the full bottom
  surface profile `bottomSurfaceHeight paramTheta paramLx (surfaceZ2 paramLx paramU0) (coord2 x 0)`
  on `ℝ`, and `pos_a_x_z2` confirms `0 < a_x(x, y)` everywhere on `ℝ²`
  (`Papers/arxiv_2511_08774/LinearTests.lean`).

---

### 6. Dry-Area Definition `D_{\tilde{U}_ℓ}` in Section 4.2.2

- **Source location**: Section 4.2.2, Definition (`sample.tex:1663-1667`,
  `arXiv:2511.08774v1`).
- **Note**: The paper defines dry areas as connected components of
  `D_{\tilde{U}_ℓ} = \tilde{U}_ℓ \setminus \overline{Φ(Ω_ℓ)}`. Since `\tilde{U}_ℓ := Φ(Ω_ℓ)`
  (`sample.tex:220, 261`), `\tilde{U}_ℓ ⊆ \overline{Φ(Ω_ℓ)}` always holds, making this set
  difference identically empty. As illustrated in Figure `fig_caract_curves_dry` (`curve2.png`),
  dry areas are the connected components of the ambient domain `U` outside the closure of the
  characteristic tube image, `U \setminus \overline{Φ(Ω_ℓ)}`.
- **Lean counterexample**:
  - `Papers.arxiv_2511_08774.erratum_dry_area_tildeU_empty`
    (`Papers/arxiv_2511_08774/LandscapeModel.lean`)
- **Repair formalized**: `dryAreaUnion hd U a ℓ := U \ closure (charFlow hd U a '' omegaTube d ℓ)`
  and `IsDryArea`, together with `isOpen_dryAreaUnion`, `isOpen_of_isDryArea`, and the piecewise
  stationary transport solution theorem `charSolWithDryAreas_solves_transport` on
  `(Φ(Ω_ℓ)) ∪ D` (`Papers/arxiv_2511_08774/LandscapeModel.lean`).

## Source & Attribution

- **Title**: *A Particle method for stationary transport equations*
- **Author(s)**: Rafael Bailo, Julie Binard, Pierre Degond, Pascal Noble
- **Copyright**: Copyright © 2025 Rafael Bailo, Julie Binard, Pierre Degond, Pascal Noble (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08774 (`arXiv:2511.08774v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Scope | Key Declarations |
|:--- |:--- |:--- |
| `CharacteristicsFlow.lean` | §2 coordinate splitting, incoming flow, maximal flow, invariance, injectivity | `CoordinateSpace`, `HasIncomingBound`, `charDomain`, `charFlow`, `injOn_charFlow` |
| `CharacteristicsCalculus.lean` | §2 `def-u-char`, §3.1 Liouville Jacobian identity & `(eq_change_var)` | `charSolRep`, `sol_along_char_eq`, `det_fderiv_charFlow_eq_exp`, `integral_image_omegaTube_eq` |
| `Characteristics.lean` | §2 & App. A diffeomorphism, `prop_caract_domain`, `prop_ex_flow` | `charDiffeo`, `existsUnique_transport_sol_of_contDiffOn`, `prop_caract_domain`, `prop_ex_flow` |
| `SmoothedParticle.lean` | §3.1 kernel convolution `diff-u-uh`; §3.2 `th_quadrature_Raviard`, `prop_syst_u_k`, `corr_syst_rho_k` | `IsRadialKernel`, `lemma_diff_u_uh`, `th_quadrature_Raviard`, `prop_syst_u_k`, `corr_syst_rho_k` |
| `ParticleBounds.lean` | §3.2 Assumption `assump_reg` & Lemma `lemma_bound_wk_rhok` | `HasRegData`, `HasRegData.of_contDiffOn`, `lemma_bound_wk_rhok` |
| `DiscreteScheme.lean` | §3.3 semi-discrete & fully discrete schemes; backward Euler formalization notes | `discrApprox`, `eulerPos`, `eulerWeight`, `eulerRho`, `fullyDiscrApprox`, `IsEulerSystem`, `erratum_eq_syst_part_discret_backward_rho`, `erratum_eq_syst_part_discret_backward_w` |
| `CubicSplineKernel.lean` | §4.1 cubic spline kernel & literal-formula note | `monaghanLiteralCubicSpline`, `erratum_cubic_spline_literal`, `cubicSplineBase`, `cubicSplineKernel`, `isRadialKernel_cubicSplineBase`, `contDiff_cubicSplineKernel` |
| `SlabBounds.lean` | §3.3–3.4 uniform slab inverse-Jacobian estimates along characteristics | `norm_le_of_continuousOn_memLp_top`, `exists_inv_fderiv_charFlow_le` |
| `TubeCover.lean` | §3.4 ball-in-tube lemma, Lemma `lemma_x_ball`, compact tube-box cover | `exists_ball_subset_image_omegaTube`, `lemma_x_ball`, `exists_tube_box_cover_of_isCompact` |
| `QuadratureError.lean` | §3.4 quadrature error `(eq_bound_Dx)` & weight bound `(eq_Ds_rho2)` | `exists_quadrature_err_on_compact`, `exists_discrApprox_one_bound_on_compact` |
| `EulerPosConvergence.lean` | §3.3 discrete Gronwall bounds & position estimate `(eq_bound_x(s)-x^j)` | `discrete_gronwall_zero`, `discrete_gronwall_linear`, `lemma_euler_cv_pos` |
| `EulerConvergence.lean` | §3.3 full two-sided Euler convergence `lemma_euler_cv` | `lemma_euler_cv` |
| `ConvergenceErrata.lean` | §3.4 boundary-re-entry counterexample for literal `th_cv_scheme` | `erratum_th_cv_scheme_boundary_reentry` |
| `Convergence.lean` | §1 & §3.4 `remark_terms_th`, `th_cv_scheme`, `th_cv_scheme_intro`, non-vacuity witness | `remark_terms_th`, `th_cv_scheme`, `th_cv_scheme_intro`, `exists_th_cv_scheme_nonvacuous_witness` |
| `NumericalImplementation.lean` | §4.1 2D rectangle, boundaries, cutoffs, `(eq_numTest_u)`, 9-cell linked list | `omegaRect`, `cutoffIndexLeft`, `cutoffIndexRight`, `cutoffIndexExtRight`, `fullyDiscrApproxWith_eq_numTest_sum`, `nineNeighborCells`, `fullyDiscrApproxWith_eq_linkedCell_sum` |
| `LinearTests.lean` | §4.2 linear PDE, tables, error & `z₂` formalization notes, flat convergence, `z₁`/`z₂`/`z₃` | `IsLinearTransportSol`, `erratum_eq_l2_relative_error`, `linfRelError`, `flatSurface_const_sol`, `flatSurface_linear_sol`, `eq_error_constant_height`, `eq_error_constant_height2`, `erratum_z2_not_strictly_decreasing`, `strictAntiOn_bottomSurface_z2`, `pos_a_x_z2` |
| `LandscapeModel.lean` | §4.2.2 dry areas & §1/§4.3 landscape evolution PDEs, tables, witnesses | `erratum_dry_area_tildeU_empty`, `dryAreaUnion`, `charSolWithDryAreas_solves_transport`, `IsLandscapeSol`, `IsQuasiStationaryLandscapeSol`, `IsStationaryFluidSedimentSol`, `IsTimeLaggedLandscapeStep`, `landscape_init_velocity_hasIncomingBound`, `landscape_flat_equilibrium_sol`, `landscape_param_init_step_witness` |

## Upstream Dependencies

- `Mathlib` and `TauCeti` (vector calculus, maximal integral curves, Euclidean Haar measures)
- `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen` (`MeasureTheory.fderivDivergence`)
- `PaperLib.Analysis.ODE.{AutonomousFlow,Wronskian}`
- `PaperLib.NumericalAnalysis.Quadrature.{LatticePeriodic,LatticeCompact,LatticeSobolev}` (`Quadrature.raviart_latticeQuadrature_wkp_exists`)

## Formalization Context

All seven source-text discrepancies formalized in `namespace Papers.arxiv_2511_08774` are
documented in [Formalization Notes](#formalization-notes) with exact `sample.tex` citations, compiling counterexample
theorems, and adjusted formulations:

1. **Backward Euler `ρ` update** (`DiscreteScheme.lean`): `erratum_eq_syst_part_discret_backward_rho` (`sample.tex:737`) — repaired via two-sided `eulerRho`.
2. **Backward Euler `ω` update** (`DiscreteScheme.lean`): `erratum_eq_syst_part_discret_backward_w` (`sample.tex:736`) — repaired via two-sided `eulerWeight`.
3. **Literal `th_cv_scheme` boundary re-entry** (`ConvergenceErrata.lean`): `erratum_th_cv_scheme_boundary_reentry` (`sample.tex:949-980`) — repaired via tube extension `ℓ < ℓ'` in `Convergence.lean`.
4. **Literal cubic spline kernel** (`CubicSplineKernel.lean`): `erratum_cubic_spline_literal` (`sample.tex:1289-1298`) — repaired by `cubicSplineBase` / `cubicSplineKernel`.
5. **Relative error formula** (`LinearTests.lean`): `erratum_eq_l2_relative_error` (`sample.tex:1464-1468`) — repaired by `linfRelError`.
6. **Longitudinal perturbation `z₂` monotonicity** (`LinearTests.lean`): `erratum_z2_not_strictly_decreasing` (`sample.tex:1628`) — repaired by `strictAntiOn_bottomSurface_z2` and `pos_a_x_z2`.
7. **Dry-area set definition** (`LandscapeModel.lean`): `erratum_dry_area_tildeU_empty` (`sample.tex:1663-1667`) — repaired by `dryAreaUnion` and `IsDryArea`.
