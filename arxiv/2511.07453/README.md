# Formalization of `arXiv:2511.07453v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Guillermo Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *"Theoretical analysis of a two-dimensional bilayer convection-diffusion-reaction-source problem"* (`arXiv:2511.07453v1`, International Journal of Thermal Sciences 220 (2026), 110381).

## Source & Attribution

- **Title**: *Theoretical analysis of a two-dimensional bilayer convection-diffusion-reaction-source problem*
- **Author(s)**: Guillermo Federico Umbricht, Diana Rubio, Domingo Alberto Tarzia
- **Copyright**: Copyright © 2025 Guillermo Federico Umbricht, Diana Rubio, Domingo Alberto Tarzia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07453 (`arXiv:2511.07453v1`); DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381; International Journal of Thermal Sciences 220 (2026), 110381
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are formalized in `namespace Papers.arxiv_2511_07453`, exported by [`Papers/arxiv_2511_07453.lean`](Papers/arxiv_2511_07453/), and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero open-conjecture axioms, and zero `sorry`s.

- Every compiled mathematical model, transformation, spectral existence proof, orthogonality theorem, Duhamel modal solution, superposition theorem, consistency specialization, finite-difference equivalence, stability/truncation analysis, and Example 1 / Table 1–2 analytical property from `Paper_GUDRDT_5NOV2025.tex` (`arXiv:2511.07453v1`) is formalized.
- Five statement discrepancies in the compiled preprint—the factor `1/2` in `ξ` (Eq. (14)), the unstated lateral Biot compatibility condition `h_1 / κ_1 = h_2 / κ_2` for `u_2 = q u_1` (Eqs. (16)–(18)), the uncoupled layer-wise source projections Eqs. (27)–(28) and modal ODEs Eq. (30), the Section 5 boundary truncation order and 2D stability inequalities Eq. (55), and two typographical errors in Eqs. (35)–(36)—are formally refuted by explicit counterexamples on genuine physical parameters and replaced by repaired formulations in the downstream theorems; see [Formalization Notes](#formalization-notes).
- Numerical plots and MATLAB runtime benchmarks in Section 6 (Figs. 2–11) and prose-only conclusions in Section 7 are empirical/expository and carry no separate theorem obligations beyond the verified analytical source properties, capacity-quotient ordering/bounds, Note 3 invariance, and joint stability/solution witnesses in [`ExampleAndWitnesses.lean`](Papers/arxiv_2511_07453/ExampleAndWitnesses.lean).

## Module Map

| Module | Content | Source correspondence |
| :--- | :--- | :--- |
| [`BilayerProblem.lean`](Papers/arxiv_2511_07453/BilayerProblem.lean) | Planar boxes, `cdrsOp`, dimensional/dimensionless/shifted systems | Sec. 2 (Eqs. (1)–(6)), Sec. 3 (Eqs. (7)–(14)) |
| [`NondimEquivalence.lean`](Papers/arxiv_2511_07453/NondimEquivalence.lean) | Full nondimensionalization equivalence (`isDimlessBilayerSolution_iff`) | Sec. 3 (Eqs. (7)–(10)) |
| [`ShiftEquivalence.lean`](Papers/arxiv_2511_07453/ShiftEquivalence.lean) | Repaired moving-frame equivalence & Note 1 counterexample (`erratum_xi_paper_counterexample`) | Sec. 3 (Eqs. (11)–(14)) |
| [`LateralEigenmodes.lean`](Papers/arxiv_2511_07453/LateralEigenmodes.lean) | Lateral Biot compatibility, infinite `ε > 0` spectrum, & Note 2 counterexample | Sec. 3.2 (Eqs. (16)–(19)) |
| [`Eigenmodes.lean`](Papers/arxiv_2511_07453/Eigenmodes.lean) | Longitudinal modes `f₁, f₂`, interface traces, & homogeneous modal solution | Sec. 3.2 (Eq. (15), Eqs. (20)–(24)) |
| [`LongitudinalAsymptotics.lean`](Papers/arxiv_2511_07453/LongitudinalAsymptotics.lean) | Characteristic root asymptotics and perfect-contact (`μ̄ = 0`) spectrum | Sec. 3.2 (Eqs. (23)–(24)) |
| [`LongitudinalSpectrum.lean`](Papers/arxiv_2511_07453/LongitudinalSpectrum.lean) | General (`μ̄ = 0` and `μ̄ ≠ 0`) infinite longitudinal spectrum | Sec. 3.2 (Eqs. (23)–(24)) |
| [`Orthogonality.lean`](Papers/arxiv_2511_07453/Orthogonality.lean) | Interface determinant positivity & Appendix A Sturm–Liouville orthogonality | Sec. 3 (Eq. (31)), Appendix A (Eqs. (57)–(67)) |
| [`ModalDuhamel.lean`](Papers/arxiv_2511_07453/ModalDuhamel.lean) | Coupled/uncoupled projections, Duhamel `modalTimeCoeff`, & single-mode solution | Sec. 3.3 (Eqs. (27)–(31)) |
| [`SuperpositionSeries.lean`](Papers/arxiv_2511_07453/SuperpositionSeries.lean) | Finite-sum and `tsum` superposition & dimensional `IsBilayerCDRSSolution` lifting | Sec. 3.2–3.3 (Eq. (15), Eq. (25)) |
| [`NonhomogSeries.lean`](Papers/arxiv_2511_07453/NonhomogSeries.lean) | Orthogonality coefficient extraction & Note 3 counterexamples | Sec. 3.3 (Eqs. (27)–(31)) |
| [`Consistency.lean`](Papers/arxiv_2511_07453/Consistency.lean) | Krishnan–Jain adiabatic specialization & Note 5 counterexamples | Sec. 4 (Eqs. (32)–(39)) |
| [`NumericalScheme.lean`](Papers/arxiv_2511_07453/NumericalScheme.lean) | Uniform 3D grids, discrete FDM system, & algebraic update equivalence | Sec. 5 (Eqs. (40)–(54)) |
| [`NumericalStability.lean`](Papers/arxiv_2511_07453/NumericalStability.lean) | Truncation error, Note 4 counterexamples, & 2D von Neumann/CFL bounds | Sec. 5 (Eq. (55)) |
| [`ExampleAndWitnesses.lean`](Papers/arxiv_2511_07453/ExampleAndWitnesses.lean) | Table 1–2 materials, Example 1 (Eq. (56)), Note 3, & joint witnesses | Sec. 6 (Tables 1–2, Example 1, Note 3) |

## Verification

Verified on a single frozen `HEAD` commit via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2511_07453`, and `lake exe axioms --module Papers.arxiv_2511_07453`.

## Formalization Notes

This section documents mathematical and typographical discrepancies observed in the compiled TeX source of `arXiv:2511.07453v1` (`Paper_GUDRDT_5NOV2025.tex`), together with the corresponding Lean 4 counterexamples and repaired formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Exponential Shift Factor `ξ` in Eq. (14)

- **Source location**: `Paper_GUDRDT_5NOV2025.tex:476` (Eq. (14), `arXiv:2511.07453v1`).
- **Discrepancy**: The paper writes `ξ = \exp(\frac{1}{2} \bar{x}_1 (\chi_1^{\bar{x}} - \chi_2^{\bar{x}}))` for the interface exponential factor induced by `\theta_m(\bar{x}, \bar{y}, \tau) = \exp(\bchi_m \cdot (\bar{x}, \bar{y})) \Theta_m(\bar{x}, \bar{y}, \tau)` (Eq. (11)). Substituting Eq. (11) into the interface jump condition `\theta_2 = \theta_1 + \bar{R} \partial_{\bar{x}} \theta_1` at `\bar{x} = \bar{x}_1` (using `\chi_1^{\bar{y}} = \chi_2^{\bar{y}}` from `Pe_1^{\bar{y}} = \bar{\alpha} Pe_2^{\bar{y}}`) produces `\exp(\bar{x}_1 (\chi_1^{\bar{x}} - \chi_2^{\bar{x}}))` without the `1/2` factor.
- **Counterexample**: `Papers.arxiv_2511_07453.erratum_xi_paper_counterexample` (`Papers/arxiv_2511_07453/ShiftEquivalence.lean`) constructs genuine physical parameters (`x_1 = 1/2`, `x_2 = 1`, `w = 1`, `\beta_1 = (2, 0)`, `\beta_2 = (0, 0)`, `R = 0`) and an explicit `IsDimlessBilayerSolution` violating the shifted interface jump relation under `ξPaper`.
- **Repair**: `mkShiftedCoefficients` (`Papers/arxiv_2511_07453/BilayerProblem.lean`) defines `xi := Real.exp (d.x1Bar * (chi1 0 - chi2 0))`, under which `Papers.arxiv_2511_07453.isShiftedBilayerSolution_iff` proves full equivalence between the dimensionless and shifted systems.

### 2. Lateral Proportionality Assumption `u₂ = q u₁` in Eqs. (17)–(18)

- **Source location**: `Paper_GUDRDT_5NOV2025.tex:501–535` (Eqs. (16)–(18), `arXiv:2511.07453v1`).
- **Discrepancy**: Line 517 asserts that the interface conditions in Eq. (13) imply the existence of a nonzero constant `q` with `u_2(\bar{y}) = q u_1(\bar{y})` on `(0, \bar{w})`. Because `u_1` and `u_2` obey the lateral Robin conditions `u_m'(0) = \bar{Bi}_{m,0} u_m(0)` and `u_m'(\bar{w}) = \bar{Bi}_{m,\bar{w}} u_m(\bar{w})`, proportionality `u_2 = q u_1` requires `\bar{Bi}_{1,0} = \bar{Bi}_{2,0}` and `\bar{Bi}_{1,\bar{w}} = \bar{Bi}_{2,\bar{w}}`. Under `Pe_1^{\bar{y}} = \bar{\alpha} Pe_2^{\bar{y}}`, this equality holds if and only if `h_1 / \kappa_1 = h_2 / \kappa_2` (`Bi_1 = \bar{\kappa} Bi_2`), proved in `Papers.arxiv_2511_07453.equal_lateral_biot_iff` and `Papers.arxiv_2511_07453.hasCompatibleLateralBiot_iff_dim`.
- **Counterexample**: `Papers.arxiv_2511_07453.erratum_proportionality_counterexample` (`Papers/arxiv_2511_07453/LateralEigenmodes.lean`) constructs genuine parameters (`\kappa_1 = 1`, `\kappa_2 = 2`, `h_1 = h_2 = 1`, `\beta = 0`) where `h_1 / \kappa_1 \ne h_2 / \kappa_2`, showing that for every `q \ne 0`, `uMode` fails `u_2 = q u_1` and any `C^2` ODE solution satisfying the boundary conditions and `u_2 = q u_1` vanishes identically.
- **Repair**: Separation of variables, Appendix A orthogonality, and homogeneous/nonhomogeneous modal solutions explicitly assume `hasCompatibleLateralBiot d` (`h_1 / \kappa_1 = h_2 / \kappa_2`).

### 3. Uncoupled Layer-Wise Source Projections Eqs. (27)–(28) and Modal ODEs Eq. (30)

- **Source location**: `Paper_GUDRDT_5NOV2025.tex:587–647` (Eqs. (27)–(30), `arXiv:2511.07453v1`).
- **Discrepancy**: In Section 3.3, Eqs. (27)–(28) project `\widehat{s}_1` and `\widehat{s}_2` onto each layer separately without the bilayer orthogonality weight `(\varphi \phi - \eta \mu)/\bar{\alpha}`, and Eq. (30) evolves separate layer-wise temporal functions `\bar{A}_{n,p}(\tau)` and `\bar{B}_{n,p}(\tau)` from the shared initial coefficient `K_{n,p}`. In general:
  1. Single-layer projections fail bilayer eigenmode orthogonality (Eq. (67) couples both layers).
  2. When `S_{1,n,p}(\tau) \ne S_{2,n,p}(\tau)` (for example `ŝ₁ ≠ 0, ŝ₂ = 0`), `\bar{A}_{n,p}(\tau) \ne \bar{B}_{n,p}(\tau)` for `\tau > 0`, which violates the interface jump condition `\Theta_2 = \phi \Theta_1 + \mu \partial_{\bar{x}} \Theta_1` in Eq. (13).
- **Counterexamples**:
  - `Papers.arxiv_2511_07453.erratum_nonhomog_uncoupled_source_fails` (`Papers/arxiv_2511_07453/NonhomogSeries.lean`): on genuine physical parameters (`x_1 = 1/2`, `x_2 = 1`, `w = 1`, `\alpha_m = \kappa_m = 1`, `\beta = 0`, `R = 0`, `h = 0`), a pure mode-2 source has coupled projection `modalSourceCoeff = 0` on mode 1, whereas `paperSourceCoeff1 ≠ 0` (`4 / (3\pi)`).
  - `Papers.arxiv_2511_07453.erratum_solEDO_interface_mismatch` (`Papers/arxiv_2511_07453/NonhomogSeries.lean`): with `K = 0` and smooth source `\widehat{s}_1 = \cos(2\pi x)\cos(\pi y)`, `\widehat{s}_2 = 0`, Eq. (30) yields `\bar{A}(\tau) > 0` and `\bar{B}(\tau) = 0`, contradicting `IsShiftedBilayerSolution` at `(\bar{x}_1, 1/3, \tau)` for all `\tau > 0`.
- **Repair**: `modalSourceCoeff` (`Papers/arxiv_2511_07453/ModalDuhamel.lean`) projects `(\widehat{s}_1, \widehat{s}_2)` using the coupled `bilayerInner` product, producing a single Duhamel modal amplitude `modalTimeCoeff` (`\bar{A}_{n,p} = \bar{B}_{n,p}`) verified by `Papers.arxiv_2511_07453.nonhomogMode_isShiftedBilayerSolution`, `Papers.arxiv_2511_07453.nonhomogModes_sum_isShiftedBilayerSolution`, and `Papers.arxiv_2511_07453.isShiftedBilayerSolution_tsum`.

### 4. Finite-Difference Boundary Accuracy and 2D Stability Conditions Eq. (55)

- **Source location**: `Paper_GUDRDT_5NOV2025.tex:744, 913–922` (Eq. (55), `arXiv:2511.07453v1`).
- **Discrepancy**:
  1. **Boundary/interface accuracy** (lines 744, 922): the paper states second-order spatial accuracy overall while specifying two-point one-sided forward/backward differences at domain boundaries and the interface. Two-point one-sided differences have `O(\Delta x)` truncation error (`forwardDiff_sub_deriv_isBigO`, `backwardDiff_sub_deriv_isBigO`) rather than `O(\Delta x^2)`.
  2. **Stability criteria** (Eq. (55), lines 915–918): the decoupled 1D bounds `c_x^2 < 2 r_x < 1` and `c_y^2 < 2 r_y < 1` are insufficient for 2D von Neumann stability of the explicit 5-point stencil Eq. (45) for two reasons: in 1D advection-diffusion, stability requires `c_x^2 \le \frac{1}{2} r_x` (not `c_x^2 < 2 r_x`), and in 2D the diffusion and Courant numbers couple additively (`r_x + r_y \le \frac{1}{2}` and `c_x^2 / r_x + c_y^2 / r_y \le \frac{1}{2}`).
- **Counterexamples**:
  - `Papers.arxiv_2511_07453.erratum_boundary_not_second_order` (`Papers/arxiv_2511_07453/NumericalStability.lean`): on `f(x) = x^2` at `x = 0`, the forward-difference truncation error equals `\Delta x` and is not `O(\Delta x^2)`.
  - `Papers.arxiv_2511_07453.erratum_cond_est_advection_unstable` (`Papers/arxiv_2511_07453/NumericalStability.lean`): with `\nu = 0`, `\beta^y = 0`, `r_x = 1/4`, `c_x = 1/2`, Eq. (55) holds (`1/4 < 1/2 < 1`), yet `\|G(\pi/2, 0)\| = \sqrt{5}/2 > 1`.
  - `Papers.arxiv_2511_07453.erratum_cond_est_2d_diffusion_unstable` (`Papers/arxiv_2511_07453/NumericalStability.lean`): with `\nu = 0`, `\beta = 0`, `r_x = r_y = 2/5`, Eq. (55) holds (`4/5 < 1`), yet `\|G(\pi, \pi)\| = 11/5 > 1`.
- **Repair**: `Papers.arxiv_2511_07453.interior_cdrs_truncation_isBigO` proves `O(\Delta t) + O(\Delta x^2) + O(\Delta y^2)` interior accuracy, and `Papers.arxiv_2511_07453.vonNeumann_stable_iff`, `vonNeumann_reaction_bound`, and `zeta_weights_nonneg_of_cfl` establish the sharp 2D stability and CFL positivity conditions.

### 5. Typographical Discrepancies in Reduced Coefficients Eqs. (35)–(36)

- **Source location**: `Paper_GUDRDT_5NOV2025.tex:690–704` (Eqs. (35)–(36), `arXiv:2511.07453v1`).
- **Discrepancy**: In Section 4 (Krishnan–Jain specialization), Eq. (35) retains a multiplying factor `\omega_{1,n,p}` on `\bar{\phi} (\bar{Bi}_A / \omega_{1,n,p})`, and Eq. (36) omits the factor `\bar{\phi}` multiplying `\cos(\omega_{1,n,p} \bar{x}_1)`.
- **Counterexamples**:
  - `Papers.arxiv_2511_07453.erratum_an_simp_counterexample` (`Papers/arxiv_2511_07453/Consistency.lean`) shows `a2CoeffPaperSimp` differs from both `a2CoeffPaper` (Eq. (21)) and `a2Coeff` on genuine Krishnan–Jain parameters (`2 - 2/\pi \ne 1`).
  - `Papers.arxiv_2511_07453.erratum_bn_simp_counterexample` (`Papers/arxiv_2511_07453/Consistency.lean`) shows `b2CoeffPaperSimp` agrees when `q = 1` (`b2CoeffPaperSimp_eq_of_q_one`) but disagrees when `q = 2` (`1/\pi + 1/4 \ne 1/\pi`).
- **Repair**: `krishnanJain_a2CoeffPaper_eq` and `krishnanJain_b2Coeff_eq` (`Papers/arxiv_2511_07453/Consistency.lean`) formalize the exact specializations of Eqs. (21)–(22).

### Minor Notation Notes

- **Physical determinant condition** (`Paper_GUDRDT_5NOV2025.tex:583–585`, Eq. (14), Appendix A): Positivity of the layer-1 orthogonality weight `(\varphi \phi - \eta \mu)/\bar{\alpha}` and unbounded positive longitudinal spectrum rely on `1 + R \beta_1^x / \alpha_1 > 0` (`Papers.arxiv_2511_07453.shifted_det_pos_dim`, `exists_infinite_pos_longitudinalEigenvalues_physical` in `Papers/arxiv_2511_07453/Orthogonality.lean`).
- **Section 4 indexing** (`Paper_GUDRDT_5NOV2025.tex:675, 732`): Eq. (33) prints `n\pi/\bar{w}` in the formula for `\epsilon_p` and implicitly omits the constant `p = 0` adiabatic mode `u_0(\bar{y}) = 1` (`\epsilon_0 = 0`, verified in `krishnanJain_const_uMode_solves`); Eq. (39) writes `u_{2,p}` in the second numerator integral and `u_p` in the remaining three (consistent with `u_{1,p} = u_{2,p} = u_p`).
- **Section 5 time-index range** (`Paper_GUDRDT_5NOV2025.tex:804, 809`): Eq. (45) prints `k = 2, \dots, n_{t_\infty}` for `T_{i,j,k+1}` despite Eq. (48) initializing `k = 1`; the formalization uses `0`-based indices `0 \le k < G.nt` (`Papers/arxiv_2511_07453/NumericalScheme.lean`).
- **Example 1 domain notation & Table 2 rounding** (`Paper_GUDRDT_5NOV2025.tex:958, 1207`): line 958 writes `(x, t) \in [x_1, x_2] \times [0, w] \times [0, t_\infty]` instead of `(x, y, t)`; Table 1 prints `\alpha (\times 10^4)` for `\alpha = \text{entry} \times 10^{-4}`, Table 2 prints `|\kappa_1/\alpha_1 - \kappa_2/\alpha_2| (\times 10^{-4})` for values in `10^4\ \mathrm{J/(m^3\,^\circ C)}`, and the `Pb-Ni` entry `249.2753... \times 10^4` is truncated to `249.27` rather than `249.28` (`table2_quotient_bounds` in `Papers/arxiv_2511_07453/ExampleAndWitnesses.lean`).
