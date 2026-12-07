# Numerical Analysis of Scattering on Combinatorial Graphs (`arXiv:2508.20781v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Moysey Brio and Jean-Guy Caputo, *"Numerical analysis of scattering on combinatorial graphs"* (`arXiv:2508.20781v1`, `bc.tex`, written in English).

## Formalization Notes

All entries below reference compiled source lines in `bc.tex` (`arXiv:2508.20781v1`). Every discrepancy has an explicit counterexample theorem and, where applicable, a sharp corrected theorem proved in `namespace Papers.arxiv_2508_20781` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Sign of the Source Term in Time-Harmonic Wave Separation (`bc.tex:122, 128, 130`)

- **Source statement**: Separating `u(t) = e^{i k t} ψ` in `\ddot{u} - L u = F(x, t)` (`\eqref{gwave}`) is written to yield `L ψ + k^2 ψ = F_k` (`\eqref{ghelm}`).
- **Mathematical note**: Since `(d^2/dt^2)(e^{i k t} ψ) = -k^2 e^{i k t} ψ`, one obtains `u'' - L u = -e^{i k t} (L ψ + k^2 ψ)`. Consequently, `L ψ + k^2 ψ = +F_k` corresponds to `u'' - L u = -e^{i k t} F_k` (or `u'' - L u = +e^{i k t} F_k` separates to `L ψ + k^2 ψ = -F_k`).
- **Counterexample**: `Papers.arxiv_2508_20781.waveEquation_plus_rhs_false` (`ResonanceAndErrata.lean`) exhibits `G = ⊥` on `Fin 1` at `k = 1, ψ = 1, F = 1, t = 0` satisfying `L ψ + k^2 ψ = F` while `u'' - L u ≠ e^{i k t} F`.
- **Formalization**: `Papers.arxiv_2508_20781.waveEquation_harmonic_iff` and `Papers.arxiv_2508_20781.waveEquation_zero_harmonic_iff` (`WaveDispersion.lean`).

### 2. Phase Sign in Neumann Boundary Reflection (`bc.tex:283`)

- **Source statement**: Under `ψ_0 = a + b` and `ψ_1 = e^{-i α(k)} a + e^{i α(k)} b` (`\eqref{1dwaves}`, `bc.tex:271-272`), the Neumann boundary condition `ψ_0 = ψ_1` is written as `b = ((e^{i α(k)} - 1) / (1 - e^{-i α(k)})) a = e^{i α(k)} a`.
- **Mathematical note**: Equating `a + b = e^{-i α(k)} a + e^{i α(k)} b` gives `(1 - e^{i α(k)}) b = (e^{-i α(k)} - 1) a`, which solves to `b = e^{-i α(k)} a` for `0 < k ≤ 2` (negative phase `-α(k)`).
- **Counterexample**: `Papers.arxiv_2508_20781.neumann_paper_formula_false` (`WaveDispersion.lean`) refutes `ψ_0 = ψ_1` for `b = e^{i α(k)} a` at `k = 1 ∈ (0, 2)` and `a = 1`.
- **Formalization**: `Papers.arxiv_2508_20781.neumann_reflection_iff` (`WaveDispersion.lean`).

### 3. Graph Resonance (`F` Singular) Without Dirichlet Reflection (`bc.tex:428-433`)

- **Source statement**: When `F = -(v^2 L_0 - \tilde{D} + k^2 I_n)` is singular for `k ∈ (0, 2)`, `\eqref{eqn:system1}` is stated to imply `ψ_0 = 0`, giving perfect Dirichlet reflection `b = -a`.
- **Mathematical note**: For a singular symmetric `F` with `φ_0 ∈ ker F`, Fredholm orthogonality only forces `(W^T φ_0) · ψ_0 = 0`. With two or more leads, `ψ_0` can be nonzero and orthogonal to `W^T φ_0`.
- **Counterexample**: `Papers.arxiv_2508_20781.graphResonance_dirichlet_false` (`ResonanceAndErrata.lean`) shows on `K_3` with two leads (`v = 1`) at `k = √(2 - √2) ∈ (0, 2)` that `F` is singular with kernel vector `(1, √2, 1)^T`, yet the unique `scatSys` solution has `b_0 = triangleA k ≠ 0`, `ψ_0 ≠ 0`, and `b ≠ -a`.
- **Adjusted formulations**: `Papers.arxiv_2508_20781.interiorMatrix_singular_fredholm_orthog` (general Fredholm orthogonality `(W^T φ_0) · ψ_0 = 0`) and `Papers.arxiv_2508_20781.singleLead_graphResonance_dirichlet` (`ψ_0 = 0` and `b = -a` hold unconditionally in the single-lead case `[Subsingleton L]` when `φ_0` is nonzero at the attachment vertex) (`ResonanceAndErrata.lean`).

### 4. Internal Laplacian Eigenvalues Without Perfect or Neumann Reflection (`bc.tex:435-441`)

- **Source statement**: Having an eigenvalue `k^2` of the internal graph Laplacian (`(v^2 L_0 + k^2 I_n) φ = 0`) is stated to result in perfect reflection under Neumann boundary conditions.
- **Mathematical note**: An internal eigenmode alone does not force perfect reflection for general incident waves unless either the scattering solution's interior vector `φ` itself lies in `ker(v^2 L_0 + k^2 I_n)`, or an internal eigenvector vanishes at all non-input lead attachment vertices while remaining nonzero at the input vertex.
- **Counterexample**: `Papers.arxiv_2508_20781.internalResonance_perfectReflection_false` (`ResonanceAndErrata.lean`) exhibits `K_2` with two leads (`id` attachment, `v = 1`, `k = √2 ∈ (0, 2)`): `k^2 = 2` is an eigenvalue of `-K_2.lapMatrix ℝ` with eigenvector `(1, -1)^T`, yet `F` is invertible and `a = (1, 0)^T` transmits completely (`b_0 = 0`, `‖b_1‖ = 1`, `ψ_0 ≠ ψ_1`).
- **Adjusted formulations**: `Papers.arxiv_2508_20781.internalSolution_neumann_interface_reflection` (`ResonanceAndErrata.lean`, proving `W^T φ = a + b`, `b = e^{i α(k)} a`, and `‖b_l‖ = ‖a_l‖` when the scattering interior vector `φ` satisfies `(v^2 L_0 + k^2 I_n) φ = 0`) and `Papers.arxiv_2508_20781.internalEigen_totalReflection_of_vanishing` (`OptimizationAndGrid.lean`, proving total reflection when an internal eigenvector vanishes on all non-input leads).

### 5. Linear Rather Than Exponential Growth of Endpoint Secular Solutions (`bc.tex:443-447`)

- **Source statement**: At `k = 0` and `k = 2`, the general lead solution `ψ_j = a (±1)^j + b j (±1)^j` with `b ≠ 0` is stated to exhibit "spatial exponential growth away from the graph along the leads".
- **Mathematical note**: When `b ≠ 0`, `‖ψ_j‖ = ‖a + b j‖` grows strictly linearly in `|j|`, satisfying `‖ψ_j‖ ≤ (‖a‖ + ‖b‖)(1 + |j|)` and never exceeding `c r^n` for any `c > 0` and `r > 1`.
- **Counterexample and sharp growth statement**: `Papers.arxiv_2508_20781.endpoint_chain_general_sol` (`ResonanceAndErrata.lean`).

### 6. Compatibility of Singular `k = 2` Systems (`bc.tex:451-455`)

- **Source statement**: At `k = 2` with `ψ_0 = 1`, when `-4` lies in the spectrum of `v^2 L_0 - \tilde{D}`, `\eqref{eqn:system1}` is stated to be incompatible because `ψ_j` is nonzero.
- **Mathematical note**: By the Fredholm alternative, `\eqref{eqn:system1}` is compatible precisely when `W ψ_0` is orthogonal to `ker F`, which can hold even when `ψ_0 ≠ 0`.
- **Counterexample**: `Papers.arxiv_2508_20781.endpoint_kTwo_singular_compatible_counterexample` (`ResonanceAndErrata.lean`) proves on `K_3` (`triangleAttach`, `v = 1`, `k = 2`) that `-4` is an eigenvalue of `L_0 - \tilde{D}` with kernel vector `(1, 0, -1)^T` of `F`, yet `\eqref{eqn:system1}` with `ψ_0 = (1, 1)^T` IS solved by `φ = (-1, 1, -1)^T`.

### 7. Non-Zero Interior Solution When `F` Is Invertible at `k = 2` (`bc.tex:455-456`)

- **Source statement**: At `k = 2`, when `F` is invertible, the text states that `\eqref{eqn:system1}` may be solved with `φ = 0`.
- **Mathematical note**: Substituting `φ = 0` leaves `W ψ_0 = 0`, which is false whenever lead attachment is injective and `ψ_0 ≠ 0` (in particular for `ψ_0 = 1` on any graph with at least one lead).
- **Counterexample**: `Papers.arxiv_2508_20781.endpoint_kTwo_zero_phi_ne_zero` and `Papers.arxiv_2508_20781.endpoint_kTwo_invertible_zero_phi_false` (`ResonanceAndErrata.lean`), including an explicit invertible-`F` instance on `K_2`.
- **Formalization**: `Papers.arxiv_2508_20781.endpoint_kTwo_invertible_unique_sol` (`ResonanceAndErrata.lean`, proving `φ = F⁻¹ W ψ_0` is the unique solution and is nonzero).

### 8. Inverted Middle Signs in the `ω_i^2 = 5` Eigenvector of Fig. 6 (`bc.tex:524-533`, `eig.eps`)

- **Source statement**: Box `5` of Fig. 6 (`eig.eps.png`) draws vertex components `(-1, 1, 2, -2, 1, -1)^T` (with `+2` at top middle vertex `3` and `-2` at bottom middle vertex `4`) for the eigenvalue `5` eigenvector of `gsqaa`.
- **Mathematical note**: The signs at vertices `3` and `4` are swapped; the true eigenvalue-`5` eigenvector of `gsqaaGraph.lapMatrix ℝ` is `(-1, 1, -2, 2, 1, -1)^T`.
- **Counterexample**: `Papers.arxiv_2508_20781.eig_fig_five_vector_false` (`GraphSymmetries.lean`).
- **Formalization**: `Papers.arxiv_2508_20781.gsqaa_lapMatrix_eigenpairs` (`GraphSymmetries.lean`).

### 9. `gsqaa` Vertex-3 Scattering Coefficients at `k^2 = 3`, `v = 1` (`bc.tex:543-545`)

- **Source statement**: For `v = 1` with the top lead at vertex `3` (0-indexed `2`), the text states `b = c = 0` and `a ≈ 1` at `k = √3` (`k^2 = 3`), corresponding to the left `λ = 3` eigenvector in Fig. 6.
- **Mathematical note**: Although the middle panel of Fig. 5 (`con235.eps.png`) shows a near-unit transmission peak (`|a|^2 ≈ 0.93`) at a shifted wavenumber near `k ≈ 1.56`, at exact `k = √3` the amplitudes satisfy `|a|^2 = 1/9`, `|b|^2 = 7/9`, and `|c|^2 = 1/9` (`|a| = 1/3`, `b ≠ 0`, `c ≠ 0`).
- **Counterexample**: `Papers.arxiv_2508_20781.gsqaa_vertex3_kSqrt3_false` (`GraphSymmetries.lean`).

### 10. Propagating-Band Wavenumber Bound (`bc.tex:546-547`)

- **Source statement**: The text writes that `k^2 = 5` cannot be reached because `k^2 ≤ 2`.
- **Mathematical note**: On `0 ≤ k ≤ 2`, the sharp bound is `0 ≤ k^2 ≤ 4` (which still excludes `k^2 = 5`), whereas `k = √3 ∈ [0, 2]` gives `k^2 = 3 > 2`.
- **Counterexample**: `Papers.arxiv_2508_20781.propagatingBand_sq_le_two_false` (`OptimizationAndGrid.lean`).
- **Formalization**: `Papers.arxiv_2508_20781.propagatingBand_sq_bounds` (`OptimizationAndGrid.lean`).

### 11. Global Minimum Claims for `|a|` at Vertex 3 (`bc.tex:592`)

- **Source statement**: For a lead connected to vertex `3`, the text states that `|a|` attains a minimum at `k = √2` for `v = 1` and at `k = √2 / 2` for `v = 0.5`.
- **Mathematical note**: While Fig. 7 (`c1c05w025con235.eps.png`) exhibits nearby local dips, neither point minimizes `|a|` on `(0, 2)`: for `v = 1`, `|a(√2)|^2 = 2/9 > 1/9 = |a(√3)|^2`; for `v = 0.5`, `|a(√2 / 2)|^2 = 7/18 > 201/1813 = |a(1)|^2`.
- **Counterexamples**: `Papers.arxiv_2508_20781.gsqaa_vOne_vertex3_kSqrt2_not_min` (`OptimizationAndGrid.lean`) and `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex3_sqrtTwoDivTwo_not_min` (`GraphSymmetries.lean`).

### 12. Non-Vanishing Reflection `|b| ≠ 0` at `gsqaa` Vertex 5, `v = 0.5` (`bc.tex:599`)

- **Source statement**: For `v = 0.5` and top lead at vertex `5` (0-indexed `4`), the text states that near `k ≈ 1`, `|b| = 0`.
- **Mathematical note**: At `k = 1`, `|b|^2 = 37/511 > 0`, and in fact `b_1 ≠ 0` holds globally across every `k ∈ (0, 2]` for `scatSys` and every `k ∈ (0, 2)` for `scatteringMatrix`.
- **Counterexamples**: `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_solutions`, `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_scatSys_b_ne_zero`, and `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_b_ne_zero` (`G14AndImpedance.lean`).

## Source & Attribution

- **Title**: *Numerical analysis of scattering on combinatorial graphs*
- **Author(s)**: Moysey Brio, Jean-Guy Caputo
- **Copyright**: Copyright © 2025 Moysey Brio, Jean-Guy Caputo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20781 (`arXiv:2508.20781v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

All declarations in `Papers.arxiv_2508_20781` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, algebraic reductions, spectral and unitarity theorems, resonance and band-endpoint analyses, symmetry invariants, worked graph models (`K_3`, `gsqaa`, `g3`, `g14`), and forced/source-detection theory in `bc.tex`:

- **Section 2 (Wave Equation, Dispersion, and Scattering Formalism)**: separation of `u(t) = e^{i k t} ψ` (`harmonicWave`, `waveEquation_harmonic_iff`), 1D chain dispersion relation `dispersionAlpha k = 2 * arcsin(k / 2)` (`chainHelmholtz_dispersionAlpha`), Dirichlet and sharp Neumann lead boundary reflections (`dirichlet_reflection_iff`, `neumann_reflection_iff`), lead incidence matrix `leadMatrix` (`W^T W = 1`, `W W^T = \tilde{D}`), equivalence between the coupled interior/lead Helmholtz system and `scatSys` (`coupledSystem_iff_scatSys`), scattering matrix `S = -H^{-1} H^*`, invertibility of `H` on `(0, 2)` away from interior resonances (`isUnit_scatteringDenom`), unitarity (`scatteringMatrix_mem_unitaryGroup`), energy conservation (`scatteringMatrix_energy_conservation`), reciprocity (`scatteringMatrix_isSymm`, `scatteringMatrix_isSymm_all`), the `k = 0` constant mode (`kZero_constant_solution`), impedance rescaling (`scatSys_impedance_rescaling`), the complete closed-form solution and spectral analysis on `K_3` (`triangle_solves_scatSys`, `triangle_energy_conservation`, `triangle_total_reflection_sqrt_three`, `triangle_kZero_and_kTwo_transparency`), and explicit counterexamples and adjusted formulations for the sign, boundary-reflection, resonance, and `k = 2` endpoint discrepancies (`## Formalization Notes`).
- **Section 3 (Symmetry, Impedance, and Total Transmission)**: general graph-isomorphism covariance of `L_0`, `W`, `H`, `S`, and `T_j` (`scatteringMatrix_iso_apply`, `totalTransmission_iso_eq`), the 6-vertex broken-symmetry graph `gsqaaGraph` and its Laplacian spectrum (`gsqaa_lapMatrix_eigenpairs`), `2 ↔ 5` automorphism symmetry (`gsqaa_trans_two_eq_five`), impedance scaling of internal eigenvectors (`internalEigen_impedance_scaling`, `internalEigen_totalReflection_of_vanishing`), exact algebraic evaluations and refutations on `gsqaa` at `v = 1` and `v = 1/2`, the interval-integral total transmission functional `totalTransmission` (`totalTransmission_intervalIntegrable`, `totalTransmission_le_two`), the `3 × 3` grid `g3Graph` and its `2 ↔ 3`, `4 ↔ 6`, `7 ↔ 9` symmetry (`g3_scattering_symm`, `g3_totalTransmission_symm`), and the 14-vertex graph `g14Graph` with universal `T_j ≤ 2` bounds and exact rational evaluations at `k ∈ {1, √2, √3}` (`v = 1`) and `k = 1` (`v = 1/4`).
- **Section 4 (Source Detection)**: the forced interior/lead system (`ForcedSatisfiesCoupledSystem`, `forcedCoupledSystem_iff_scatSys`), the unconditional exact energy-balance identity `sin α(k) * (∑ |b|^2 - ∑ |a|^2) = Im(φ^* F_k)` (`forcedScattering_energy_balance`), linear superposition away from resonances (`forcedScattering_superposition`), Gaussian point-defect off-peak bounds (`defectSource_offPeak_lt`, `forcedDefect_deviation_bound`), reflection symmetry on `g3` (`g3_forcedDefect_refl_symm`), the `k = 1` bound-state Fredholm incompatibility (`g3_kOne_boundState`, `g3_kOne_defect_incompatible`), exact `con2k` sign reversal between `k_d = 1/2` and `k_d = 3/2` (`g3_con2k_sign_reversal`), and exact `conk1` vertex-position separation (`g3_conk1_position_variation`).

The numerical quadrature table (`Table 1`, `bc.tex:640-656`) and MATLAB figure displays (`abk3`, `con235`, `c1c05w025con235`, `ca`, `w1w06g14`, `histTRANSg14`, `con2k`, `conk1`) are formalized via the underlying continuous integral functional `totalTransmission`, exact symmetry and upper-bound theorems, and exact symbolic/rational evaluations at canonical wavenumbers. Purely typographical/caption nuances in `bc.tex`—namely `\operatorname{Im}` in place of the identity matrix `I_m` (`bc.tex:412-413`), referring to `k` instead of `k^2` as the Laplacian eigenvalue (`bc.tex:436`), writing `w=1, 1/4` instead of `v=1, 1/4` in the caption of Fig. 11 (`bc.tex:676`), and `right`/`left` versus `top`/`bottom` orientation notes for Fig. 12 (`bc.tex:681, 689`, where `histTRANSg14.eps` places `v = 1` on the left with peak `T_3 ≈ 1.00` and `v = 1/4` on the right with peak `T_5 ≈ 0.23` on the `[0, 1]` axis vs `0 ≤ T_j ≤ 2`)—do not affect the mathematical formulation.

Several mathematical statement discrepancies found during formalization have verified formal counterexamples and adjusted formulations documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2508_20781.lean`](Papers/arxiv_2508_20781/) | Public umbrella importing all nine formalization modules |
| [`WaveDispersion.lean`](Papers/arxiv_2508_20781/WaveDispersion.lean) | Time-harmonic wave separation, 1D chain dispersion `dispersionAlpha`, Dirichlet and sharp Neumann reflection laws, and Neumann phase refutation |
| [`ScatteringFormalism.lean`](Papers/arxiv_2508_20781/ScatteringFormalism.lean) | Lead matrix `W`, decomposed Helmholtz operator, `scatSys` block system, scattering matrix `S`, unitarity, energy conservation, reciprocity, `k = 0` mode, impedance rescaling |
| [`TriangleExample.lean`](Papers/arxiv_2508_20781/TriangleExample.lean) | `K_3` two-lead system `sysEX ↔ scatSys`, closed-form solution, energy conservation, `k = √3` total reflection, `k = 0, 2` transparency, limits, and 1D endpoint kernels |
| [`ResonanceAndErrata.lean`](Papers/arxiv_2508_20781/ResonanceAndErrata.lean) | Singularity locus of `H` and `S`, positive-RHS wave-equation counterexample, graph resonance and internal resonance refutations with Fredholm/interface repairs, and `k = 0, 2` endpoint results |
| [`GraphSymmetries.lean`](Papers/arxiv_2508_20781/GraphSymmetries.lean) | Graph isomorphism covariance of `S`, `gsqaaGraph` spectrum, Fig. 6 (`eig.eps`) `λ = 5` refutation, `2 ↔ 5` symmetry, and Section 3.1/3.2 exact calculations and refutations |
| [`OptimizationAndGrid.lean`](Papers/arxiv_2508_20781/OptimizationAndGrid.lean) | Sharp propagating-band bound `k^2 ≤ 4`, impedance scaling of internal eigenvalues, `T_j` functional and isomorphism invariance, and `g3` reflection symmetry |
| [`G14AndImpedance.lean`](Papers/arxiv_2508_20781/G14AndImpedance.lean) | `gsqaa` `v = 1/2` solutions and global `b ≠ 0` refutation at vertex 5, `T_j ≤ 2` bounds, `2 × 2` resolvent formula, and `g14` exact scattering evaluations |
| [`DefectDetection.lean`](Papers/arxiv_2508_20781/DefectDetection.lean) | Forced coupled system, exact energy-balance identity, superposition formula, Gaussian `defectSource` deviation bound, and `g3` defect reflection symmetry |
| [`DefectGridNumerics.lean`](Papers/arxiv_2508_20781/DefectGridNumerics.lean) | `g3` `k = 1` bound-state Fredholm incompatibility and exact `con2k` and `conk1` Gaussian point-defect evaluations |

## Verification

Build and check the complete formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2508_20781'
lake exe axioms --module 'Papers.arxiv_2508_20781'
```
