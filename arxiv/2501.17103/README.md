# Boundary Extrapolation for Finite Difference Methods on Cartesian Meshes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, under **standard Lean axioms**: `propext`, `Classical.choice`, and `Quot.sound`) of the analytical definitions, algorithms, stability analyses, and convergence theorems in Antonio Baeza, Pep Mulet, and David Zorío, *High order boundary extrapolation technique for finite difference methods on complex domains with Cartesian meshes* (`arXiv:2501.17103v1`).

## Formalization Notes

All entries below document literal mathematical discrepancies found in the compiled TeX source `BMZ16a.tex` (`arXiv:2501.17103v1`) under the paper's standing assumptions. Each discrepancy is accompanied by a compiling Lean 4 counterexample on canonical mathematical objects and the amended statement formalized in the corresponding module.

### 1. Control Cell Upper `y`-Endpoint (`BMZ16a.tex`, line 165)

- **Compiled text**: Defines the control cell centered at `(x_r, y_s)` (`h_x, h_y > 0`, `r, s ∈ ℤ`) as `[x_r - h_x / 2, x_r + h_x / 2] × [y_s - h_y / 2, y_2 + h_y / 2]`.
- **Note**: The upper `y`-endpoint prints `y_2` instead of `y_s`. Whenever `s > 2` and `h_y > 0`, the upper endpoint satisfies `y_2 + h_y / 2 < y_s - h_y / 2`, rendering the vertical interval empty and excluding `(x_r, y_s)` from its own cell.
- **Counterexample and formalization**: [`CartesianMesh.meshCell2D_literal_y2_typo_counterexample`](Papers/arxiv_2501_17103/MeshingGeometry.lean#L172) exhibits `yBar = 0`, `h_y = 1`, `s = 4`, where `[4 - 1/2, 2 + 1/2] = ∅` and `y_4 ∉ [y_4 - 1/2, y_2 + 1/2]`. The corrected cell definition [`CartesianMesh.meshCell2D`](Papers/arxiv_2501_17103/MeshingGeometry.lean#L147) uses `[y_s - h_y / 2, y_s + h_y / 2]` and satisfies [`CartesianMesh.gridNode2D_mem_meshCell2D`](Papers/arxiv_2501_17103/MeshingGeometry.lean#L163) and the tiling theorem [`CartesianMesh.iUnion_meshCell2D`](Papers/arxiv_2501_17103/MeshingGeometry.lean#L188).

### 2. Sliding Cell-Average Difference Identity (`BMZ16a.tex`, line 178)

- **Compiled text**: Writes `f(u)_x(x, y, t) = (1 / h_x) (φ(x + h_x / 2, y, t) - φ(x + h_x / 2, y, t))` for the implicitly defined sliding cell average `φ`.
- **Note**: Both terms in the numerator evaluate `φ` at `x + h_x / 2`, making the literal right-hand side identically `0` regardless of `φ` and falsifying the differentiation identity whenever `f(u)_x ≠ 0`.
- **Counterexample and formalization**: [`ConservationLaw.slidingCellAverage_literal_typo_counterexample`](Papers/arxiv_2501_17103/ConservationSchemes.lean#L241) demonstrates on `φ(ξ) = ξ` and `h_x = 1` that `slidingCellAverage 1 id` has derivative `1 ≠ 0` at `x = 0`. The amended identity [`ConservationLaw.hasDerivAt_slidingCellAverage`](Papers/arxiv_2501_17103/ConservationSchemes.lean#L199) proves derivative `(1 / h_x) • (φ(x + h_x / 2) - φ(x - h_x / 2))`.

### 3. Stray Factor in the 2D Method-of-Lines Operator (`BMZ16a.tex`, line 259)

- **Compiled text**: Prints `L(u)_{i,j} = g ((fHat_{i+1/2,j} - fHat_{i-1/2,j}) / h_x) + (gHat_{i,j+1/2} - gHat_{i,j-1/2}) / h_y`.
- **Note**: An extra symbol `g` precedes the `x`-flux difference quotient (and in the `m`-equation setting `g(u) ∈ ℝ^m` cannot canonically multiply the vector quotient in `ℝ^m`). In the scalar `m = 1` case where multiplication is defined, including the factor `g(u)` alters `L(u)_{i,j} = f(u)_x + g(u)_y`.
- **Counterexample and formalization**: [`ConservationLaw.spatialMolOp2D_literal_g_typo_counterexample`](Papers/arxiv_2501_17103/ConservationSchemes.lean#L349) takes `f(u) = u`, `g(u) = 0`, `u(x, y) = x`, `h_x = h_y = 1`, where `(f(u))_x + (g(u))_y = 1` whereas the literal expression with prefactor `g(u(0,0)) = 0` yields `0`. The formalized operator [`ConservationLaw.spatialMolOp2D`](Papers/arxiv_2501_17103/ConservationSchemes.lean#L303) omits the stray factor and satisfies discrete 2D conservation ([`ConservationLaw.sum_spatialMolOp2D_Ico`](Papers/arxiv_2501_17103/ConservationSchemes.lean#L321)).

### 4. Donat–Marquina Discrete Sign-Change Coverage and Sharp Dissipation Bound (`BMZ16a.tex`, lines 303, 306–315)

- **Compiled text**: Defines `(f^{-,k}, f^{+,k})(v)` by the three cases `λ_k(f'(u)) > 0` on `M_{i+1/2}`, `λ_k(f'(u)) < 0` on `M_{i+1/2}`, and `∃ u ∈ M_{i+1/2}, λ_k(f'(u)) = 0`, under `α_{i+1/2}^k ≥ |λ_k(f'(u))|` on `M_{i+1/2}`, with `M_{i+1/2} = {u_i, u_{i+1}}` for Euler equations and claims `±λ_k((f^{±,k})'(u)) > 0` on `M_{i+1/2}`.
- **Discrepancies**:
  1. For the discrete two-point set `M_{i+1/2} = {u_i, u_{i+1}}` recommended on line 315, `λ_k(f'(u))` can be positive at one endpoint and negative at the other without vanishing at either point, so the literal third case (`∃ u ∈ M_{i+1/2}, λ_k(f'(u)) = 0`) leaves mixed-sign two-point sets uncovered.
  2. When `α_{i+1/2}^k = |λ_k(f'(u))|`, one split eigenvalue `(λ_k ± α_{i+1/2}^k) / 2` equals `0`, so the strict sign condition `±λ_k((f^{±,k})'(u)) > 0` requires `|λ_k(f'(u))| < α_{i+1/2}^k` (while `|λ_k(f'(u))| ≤ α_{i+1/2}^k` yields non-strict inequalities `≥ 0`).
- **Counterexample and formalization**: [`ConservationLaw.donatMarquina_twoPoint_signJump_no_zero`](Papers/arxiv_2501_17103/TimeSteppingAndSplitting.lean#L548) exhibits `M = {-1, 1}` with `eig_k(u) = u` where neither strict sign nor a zero in `M` holds; [`ConservationLaw.donatMarquina_mixed_iff_exists_zero`](Papers/arxiv_2501_17103/TimeSteppingAndSplitting.lean#L534) restores the intermediate-value equivalence on connected `M`. [`ConservationLaw.donatMarquina_eigenvalue_sharp_at_abs`](Papers/arxiv_2501_17103/TimeSteppingAndSplitting.lean#L588) proves non-strict signs hold and strict signs fail at `α = |λ|`, paired with the iff characterizations [`ConservationLaw.donatMarquina_eigenvalue_strict_signs_iff`](Papers/arxiv_2501_17103/TimeSteppingAndSplitting.lean#L578) and [`ConservationLaw.donatMarquina_eigenvalue_nonStrict_signs_iff`](Papers/arxiv_2501_17103/TimeSteppingAndSplitting.lean#L583).

### 5. Target Point in the ENO3 Discontinuity Example (`BMZ16a.tex`, line 599)

- **Compiled text**: Introduces `u = χ_{[1/2, +∞)}`, nodes `x_i = i - 1` (`1 ≤ i ≤ 5`), and extrapolation point `x^* = -1` (lines 589–591), then writes on line 599 that "the result of this extrapolation at `x^* = 1` is `1`, which corresponds to the other state of the discontinuity from where `x^*` is located."
- **Note**: Line 599 prints `x^* = 1` rather than `x^* = -1`. At `x = 1`, `u(1) = 1`, which agrees with the extrapolated constant polynomial `p_1(1) = 1` on the right side of the discontinuity, whereas the failure occurs at `x^* = -1` where `u(-1) = 0 ≠ 1 = p_1(-1)`.
- **Counterexample and formalization**: [`Extrapolation.eno3_motivation_literal_xstar_one_typo_counterexample`](Papers/arxiv_2501_17103/ThresholdExtrapolation.lean#L155) contrasts `p_1(1) = u(1) = 1` with `p_1(-1) = 1 ≠ 0 = u(-1)`, complementing [`Extrapolation.eno3_motivation_jump_failure`](Papers/arxiv_2501_17103/ThresholdExtrapolation.lean#L146).

### 6. Upper Index of the Inflow Normal-Line Stencil (`BMZ16a.tex`, lines 460–462 and 556–558)

- **Compiled text**: Defines the `R`-node normal-line stencil `N(x_*, y_*) = {N_1, ..., N_R}` (`BMZ16a.tex`, lines 419–420, 470, 565) and, when Dirichlet boundary data is prescribed at `N(x_*, y_*)` (or `N(x_*)` in 1D), defines `\eqref{eq:nodesinflow}` (`lines 460–462`) as `N(x_*, y_*) = {N(x_*, y_*), N'_2, ..., N'_{R+1}}` and `\eqref{eq:nodesinflow1d}` (`lines 556–558`) as `N(x_*) = {N(x_*), N'_2, ..., N'_{R+1}}`, stating "i.e., we drop `N'_1` from the list."
- **Note**: Dropping `N'_1` from `{N'_1, ..., N'_R}` and inserting `N(x_*, y_*)` while running the upper index to `N'_{R+1}` produces `1 + ((R + 1) - 2 + 1) = R + 1` distinct nodes (`6` nodes when `R = 5`) instead of `R` nodes. In Section 5.1.1 Example 3 (`BMZ16a.tex`, lines 1090–1091, `R = 5`), the text explicitly uses five nodes `{-1, N'_2, ..., N'_5}` stopping at `N'_R = N'_5`.
- **Counterexample and formalization**: [`CartesianMesh.normalNodesInflow2D_literal_succ_counterexample`](Papers/arxiv_2501_17103/NormalLineStencils.lean#L466) and [`CartesianMesh.normalNodesInflow1D_literal_succ_counterexample`](Papers/arxiv_2501_17103/NormalLineStencils.lean#L500) prove that `{p, N'_2, ..., N'_{R+1}}` equals `Finset.image (normalNodesInflow2D/1D ... (R + 1)) univ` of cardinality `R + 1 ≠ R`, while [`CartesianMesh.normalNodesInflow1D_ex3_literal_succ_counterexample`](Papers/arxiv_2501_17103/NormalLineStencils.lean#L531) instantiates Example 3 (`x_* = -1 - 7/8`, `p = -1`, `h_x = 1`, `R = 5`) to obtain `6 ≠ 5` nodes. The formalized definitions [`CartesianMesh.normalNodesInflow2D`](Papers/arxiv_2501_17103/NormalLineStencils.lean#L149) and [`CartesianMesh.normalNodesInflow1D`](Papers/arxiv_2501_17103/NormalLineStencils.lean#L352) represent the intended `R`-node stencil `{p, N'_2, ..., N'_R}` on `Fin R`, bridged directly to Example 3 in [`InflowStability.nodeRemovedFiveStencil_eq_normalNodesInflow1D`](Papers/arxiv_2501_17103/SmallCutExamples.lean#L492).

## Source & Attribution

- **Title**: *High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains with Cartesian Meshes*
- **Author(s)**: Antonio Baeza, Pep Mulet, David Zorío
- **Copyright**: Copyright © 2025 Antonio Baeza, Pep Mulet, David Zorío (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17103 (`arXiv:2501.17103v1`); Journal of Scientific Computing, DOI: https://doi.org/10.1007/s10915-015-0043-2 (compiled TeX source: `BMZ16a.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements, proofs, and companion notes have been translated and verified in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all definitions, constructions, lemmas, propositions, and theorems in Sections 2–5 and Appendices A–C of `BMZ16a.tex` (`arXiv:2501.17103v1`), including Cartesian meshing, ghost cells, normal-line stencil selection, Lipschitz intersection/normal root criteria (Appendix A), conservative method-of-lines operators, Shu–Osher RK3-TVD and Carpenter inflow time stepping, Donat–Marquina characteristic splitting, inflow linear Von Neumann stability and coupled discrete maximum principle (Appendix B), small-cut blowup and node-removal stabilization (Section 5.1.1 Examples 3–4), ENO3 jump failure and seven-step threshold extrapolation with `O(h^M)` smooth asymptotics and extremum counterexamples (Section 4), general `O(h^{\min(r, s-1)})` boundary accuracy and `O(h)` global `ℓ^∞` upwind convergence (Appendix C), and the exact solutions, Courant bounds, Burgers shock-formation time `2 / π`, and rotated solid-wall Euler flux identities for Section 5 benchmarks.
- **Outside theorem scope**: Empirical simulation runs, WENO5 floating-point outputs, runtime tables (Tables 1–3), density/Schlieren plots (Figures 3–18), and heuristic iterative Newton–Raphson/bisection solver loops (described prose-wise in Appendix A beyond the rigorous Lipschitz step-bound and intermediate-value root equation) are empirical/algorithmic artifacts rather than mathematical theorems; the underlying equations, initial/boundary conditions, Courant bounds, and error/stability theorems are formalized cleanly.

## Module Map

Root import module: [`Papers/arxiv_2501_17103.lean`](Papers/arxiv_2501_17103/) (`namespace Papers.arxiv_2501_17103`).

| Module | Subnamespace | Contents (`BMZ16a.tex`, `arXiv:2501.17103v1`) |
|:--- |:--- |:--- |
| `MeshingGeometry.lean` | `.CartesianMesh` | 2D Cartesian grid, control cells, ghost cells `GC_x`/`GC_y`, closest boundary normal orthogonality, reflective boundary frames, and outward rounding `E(x)` (Sections 2–3, `fig:Cxy`, `sec:motivation`). |
| `NormalLineStencils.lean` | `.CartesianMesh` | 2D/1D normal-line node selection (`E(v/h)` spacing), inflow `N(x_*)` vs outflow stencils, centered 1D vertical/horizontal interior stencils, Appendix A Lipschitz intersection step bounds and normal root function, and disk witness. |
| `ConservationSchemes.lean` | `.ConservationLaw` | 2D hyperbolic systems, Shu–Osher sliding cell average and FTC identity, 1D/2D conservative flux-difference operators and discrete Gauss–Green telescoping, and ghost-extrapolation perturbation order `min(r, s - 1)`. |
| `TimeSteppingAndSplitting.lean` | `.ConservationLaw` | Shu–Osher RK3-TVD equivalence with `shuOsherRK3Tableau` and TVD invariance, Carpenter inflow boundary stages (`O(Δt^4)` vs naive `O(Δt^3)`), and Donat–Marquina characteristic flux splitting. |
| `InflowStability.lean` | `.InflowStability` | Appendix B cut-grid linear Lagrange inflow extrapolation (`k ∈ (0, 1]`), reduced boundary update, CFL condition `Δt ≤ k h_x`, complex Von Neumann Fourier stability, and rollout discrete maximum principle. |
| `SmallCutExamples.lean` | `.InflowStability` | Section 5.1.1 Examples 3–4 (`k = 1 / 8` cut cell): un-dropped `(-31 / 5)^n` instability and `n = 8` blowup, five-node `-28` weight, reduced-`Δt` stabilization, and node-removal stabilization matching `normalNodesInflow1D`. |
| `ThresholdExtrapolation.lean` | `.Extrapolation` | Section 4.1 ENO3 discontinuity failure on `χ_{[1/2, +∞)}`, Section 4.2 seven-step threshold extrapolation, Jiang–Shu polynomial smoothness indicator, `M ≤ E(R / 2)` jump-avoidance overlap, degree-`< M` polynomial exactness, affine equivariance, and worked five-point jump example. |
| `ThresholdAsymptotics.lean` | `.Extrapolation` | Smooth `O(h^M)` Lagrange interpolation and derivative bounds, `E_h / D_h` threshold quotient convergence (`→ 1`), eventual full-stencil acceptance `I_δ = univ`, Example 2 `D(x_i)`-omission breakdown near extrema, two-stage 2D normal-line extrapolation, and rotated Euler wall extrapolation. |
| `ExtrapolationAccuracy.lean` | `.ExtrapolationAccuracy` | Appendix C Part 1: difference-flux Taylor jet equivalence, vectorial Faà di Bruno expansion, `n = 1` consistency characterization and Shu–Osher telescopic identity, and `s`-node boundary-extrapolated flux order `min(r, s - 1)`. |
| `UpwindGlobalAccuracy.lean` | `.ExtrapolationAccuracy` | Appendix C Part 2: integral-MVT error recurrence, Duhamel product formula, Lax convergence, discrete `L^1` order-`r` preservation, negative-binomial series lemma, nilpotent shift upwind expansion, and `ℓ^∞` `O(h)` global upwind convergence. |
| `BenchmarkEquations.lean` | `.BenchmarkPDE` | Section 5 analytical benchmarks: smooth/discontinuous 1D advection solutions, Example 1 `Δt = (2 / n)^{5/3}` Courant bound, Burgers pre-shock breaking time `2 / π > 0.3`, 1D/2D compressible Euler bridges (`CompressibleEuler.eulerFlux`), and rotated solid-wall reflective flux invariance. |
