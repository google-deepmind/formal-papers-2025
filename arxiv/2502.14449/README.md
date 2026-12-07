# Bohmian Mechanics fails to compute multi-time correlations (`arXiv:2502.14449v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bohmian Mechanics fails to compute multi-time correlations*
- **Author(s)**: Robert C. Helling
- **Copyright**: Copyright © 2025 Robert C. Helling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14449 (`arXiv:2502.14449v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, constructions, calculations, and theorems in `GHZbohm.tex` (lines `1–806`, terminating at `\end{document}`, `arXiv:2502.14449v2`). Trailing uncompiled notes after `\end{document}` (lines `807–857`) are outside the compiled paper scope and are not formalized. The empirical 1,000-sample Mathematica Monte Carlo simulation generating the orange trajectory curves in Figs. 4–5 (`L483–490`) is a numerical simulation rather than a deductive theorem; the corresponding analytical equal-time prediction (`integral_boxCube_sign_bohmDensity`), constructive non-nodal Bohmian equivariance on `[a, b] ⊂ (0, π / 9)` (`bohm_equivariance_boxGHZWavefunTime_equal_time`, `bohm_equivariance_boxGHZWavefunTime_sign_equal_time`, and `bohm_equivariance_boxGHZWavefunTime_witness` on `[π/36, π/18]`), and multi-time trajectory no-go theorem (`no_classical_trajectory_model_boxGHZ`) are proved analytically in full.

Every theorem and lemma in `Papers.arxiv_2502_14449` is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open conjectures. Five mathematical discrepancies identified during formalization (regarding the mass/time convention in Figs. 4–5 and the Appendix, the `←` sign in the qubit FR basis, the initial spatial FR probability `p₄`, the classical lower bound `3c - 2` for three `+c` `XYY` correlations, and the classical realizability of the spatial FR probabilities at `c = 8/(3π)`) are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source Section (`GHZbohm.tex`) | Module (`Papers.arxiv_2502_14449`) | Key Formalized Results |
| :--- | :--- | :--- |
| Abstract & Section 1 (`L39–123`) | [`WaysOut.lean`](Papers/arxiv_2502_14449/WaysOut.lean), [`BohmianNoGo.lean`](Papers/arxiv_2502_14449/BohmianNoGo.lean) | Multi-time position non-commutativity (`threeBoxOp_sigmaAtWith_zero_not_commute`), multi-time no-go (`no_classical_trajectory_model_boxGHZ`), and collapse update (`weighted_collapsedBoxGHZ_reproduces_twoTime`). |
| Section 2: Setting the stage (`L125–289`) | [`StageAndQubitGHZ.lean`](Papers/arxiv_2502_14449/StageAndQubitGHZ.lean) | Schrödinger continuity & PDE-derived Bohmian equivariance (`isClassicalContinuityEquation_bohmDensity`, `bohmDensity_eq_pullback_det_of_isClassicalSchrodingerSolution`, `bohm_equivariance_integral_on_open`, `bohm_equivariance_integral_subset`, `bohm_equivariance_integral_image`, `planeWave_bohm_equivariance_witness`, `planeWave_bohm_equivariance_proper_subset_witness`), algebraic GHZ contradiction (`ghz_deduce_X_eq_YY`, `ghz_Xprod_eq_sq_and_one`, `ghz_no_local_realistic_assignment`), and Pauli GHZ realization (`pauliXXX_qubitGHZState`, `pauliXYY_qubitGHZState`, `complexExpectation_single_pauli_qubitGHZState`, `complexExpectation_two_pauli_qubitGHZState`). |
| Section 3: The Bohmian GHZ (`L326–381`) | [`BoxSystem.lean`](Papers/arxiv_2502_14449/BoxSystem.lean), [`BoxObservables.lean`](Papers/arxiv_2502_14449/BoxObservables.lean) | 1D Dirichlet particle-in-a-box on `[-π/2, π/2]` (`dirichletWavefun`, `dirichletEnergy`, `dirichletBoxBasis`), Schrödinger evolution `dirichletEvolution`, position-sign observable `sigmaOp`, Heisenberg evolution `sigmaAtWith`, sector matrix `heisenbergSubspaceMatrix_eq`, subspace leakage/non-unitarity (`heisenbergSubspaceMatrix_not_unitary`, `sigmaOp_groundState_not_mem_span`), and full-space non-commutativity (`sigmaAtWith_zero_not_commute`). |
| Section 3: 3-Particle Box GHZ & Correlations (`L382–490`) | [`BohmianGHZ.lean`](Papers/arxiv_2502_14449/BohmianGHZ.lean), [`WaysOut.lean`](Papers/arxiv_2502_14449/WaysOut.lean) | `boxGHZState`, Fubini $L^2$ realization (`threeBoxFubini_boxGHZState_ae`), 3D Schrödinger PDE (`isClassicalSchrodingerSolution_boxGHZWavefunTimeWith`), non-stationarity (`boxGHZWavefunTime_nonstationary`), non-local guiding velocity (`boxGHZWavefunTime_guiding_nonlocal`), exact triple correlations (`inner_boxGHZState_sigmaAtWith_triple`, `inner_boxGHZState_sigmaAtWith_xyy`), equal-time `boxCube` agreement (`integral_boxCube_sign_bohmDensity`), and initial octant concentration (`boxGHZState_negative_parity_octants_prob_gt_half`). |
| Section 3: Constructive Flow, Mermin No-Go & Sharp Bound (`L452–515`) | [`BohmianNoGo.lean`](Papers/arxiv_2502_14449/BohmianNoGo.lean) | Constructive guiding flow on `[a, b] ⊂ (0, π / 9)` (`boxGHZGuideField`, `boxGHZFlow`, `isCharFlowOn_boxGHZFlow`, `boxGHZFlow_cocycle`, `bohmVelocity_boxGHZWavefunTime_eq`), non-nodal Bohmian equivariance (`bohm_equivariance_boxGHZWavefunTime_equal_time`, `bohm_equivariance_boxGHZWavefunTime_sign_equal_time`, `bohm_equivariance_boxGHZWavefunTime_witness`), Mermin trajectory no-go (`no_classical_trajectory_model_boxGHZ`), and sharp bound `3c - 2 < 0` (`erratum_4_sharp_classical_lower_bound`, `erratum_4_three_xyy_correlations_do_not_force_pos_xxx`). |
| Section 4: Ways out (`L516–662`) & Figs. 4–5 (`L474–500`) | [`WaysOut.lean`](Papers/arxiv_2502_14449/WaysOut.lean) | First-particle half-interval collapse (`collapseFirstOp`, `collapsedBoxGHZ`, `weighted_collapsedBoxGHZ_reproduces_twoTime`, `collapsedBoxGHZ_schrodinger_evolved_correlation`), non-feedback (`distinct_trajectories_guided_by_same_schrodinger_wavefun`, `isClassicalContinuityEquation_boxGHZWavefunTime_core`, constructive two-trajectory ODE witness `boxGHZWavefunTime_two_trajectories_same_wavefun` on `[π/36, π/12]`), Fig. 4–5 `m = 1` check (`erratum_1_boxGHZ_m_half_vs_one_at_pi_div_three`), Gelfand–Riesz representation (`stateSpace_exists_probabilityMeasure_on_characterSpace`, `singleTimeOctantHomWith`, `boxGHZState_singleTime_probabilityMeasure`), and multi-time `C*`-algebra obstruction (`no_commutative_subalgebra_contains_multiTime`). |
| Appendix: Frauchinger–Renner states (`L669–798`) | [`FrauchingerRenner.lean`](Papers/arxiv_2502_14449/FrauchingerRenner.lean) | Two-qubit FR reconciliation & `←` fix (`frQubitState_four_forms_eq`, `erratum_2_frLeftPaper_discrepancies`), qubit no-go (`prob_frRight_frRight_frQubitState`, `qubitFR_quantum_vs_classical_no_go`), two-box spatial FR probabilities (`inner_frBoxState_eight_sigma_expectations`, `inner_frBoxState_p1`, `inner_frBoxState_p2`, `inner_frBoxState_p3`, `inner_frBoxState_p4`), `(m = 1/2, t = π/3)` and `1/12` checks (`erratum_1_appendix_m_half_pi_div_three`, `erratum_3_spatial_fr_initial_right_half_ne_one_twelfth`), and spatial union-bound classical realizability (`spatialFR_union_margin_eq`, `spatialFR_union_bound_holds`, `frClassicalMeasure_reproduces_probs`, `frClassicalMeasure_reproduces_expectations`). |

## Upstream Carrier Reuse

- **Qubit spaces & Pauli operators**: `QuantumInformation.QubitSpace`, `ket`, `IsNormalizedState`, `complexExpectation`, `expectationValue`, `pauliXOp`, `pauliYOp`, `pauliZOp`, `commutatorOp`, `singleQubitSpaceEquiv` (`PaperLib.LinearAlgebra.QuantumInformation.*`).
- **Box $L^2$ & completed Hilbert tensor products**: `MeasureTheory.Lp`, `HilbertTensor`, `HilbertTensor.tmul`, `HilbertTensor.mapL`, `HilbertTensor.fubiniIsometry`, `HilbertTensor.fubiniThreeIsometry`, `HilbertBasis`, `AddCircle.haarAddCircle`.
- **Bohmian continuity PDE & nonautonomous flows**: `TauCeti.PDE.IsClassicalContinuityEquation`, `TauCeti.PDE.IsCharFlowOn`, `TauCeti.PDE.charDensity`, `TauCeti.PDE.integral_mul_charDensity_eq`, `TauCeti.PDE.det_fderiv_charFlow_eq_exp_integral_spatialDiv` (`PaperLib.Analysis.PDE.ContinuityTransport`), `ODE.nonautFlow`, `ODE.contDiff_nonautFlow_path` (`PaperLib.Analysis.ODE.NonautonomousFlow`), and `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` (`TauCeti.Analysis.ODE.ScalarLinear`).
- **Commutative $C^*$-algebras & Borel states**: `CommCStarAlgebra`, `WeakDual.characterSpace`, `gelfandStarTransform`, `TauCeti.stateSpace`, `RealRMK.rieszMeasure`.
- **Subspace non-unitarity**: `Matrix.unitaryGroup`, `Matrix.mem_unitaryGroup_iff`, `Submodule.mem_span_pair`.

## Formalization Notes

All source references below point strictly to the compiled body of `GHZbohm.tex` (lines `1–806`, terminating at `\end{document}`, `arXiv:2502.14449v2`).

### 1. Mass Parameter and Time Scale in Figs. 4–5 and the Appendix

- **Source location (`arXiv:2502.14449v2`)**: `GHZbohm.tex`, Section 3 (`L329`: `H = -d²/dx²`, `m_i = 1/2`), Figs. 4–5 (`L474–500`, `GHZequaltimes.pdf`, `GHZtwotimes.pdf`), and Appendix (`L737`, `L753`, `L763`).
- **Discrepancy**: With mass `m = 1/2` (`L329`), the eigenenergies are `E_g = 1`, `E_e = 4`, so `ΔE = 3` and the quadrature time `π / (2 ΔE)` equals `π/6`. However, the blue curves plotted over `t ∈ [0, π/3]` in Fig. 4 (`-cos((9/2) t) (8/(3π))³`, with zeros at `π/9` and `π/3` and peak at `2π/9`) and Fig. 5 (`-cos(3t) (8/(3π))³`, with zero at `π/6` and peak at `π/3`), as well as the Appendix expectations evaluated at `t = π/3` (`L737, L753, L763`), correspond to `ΔE = 3/2`, i.e. mass `m = 1` (`t = π / (2 ΔE) = π/3`), rather than `m = 1/2`.
- **Compiling Lean disproofs**:
  - `erratum_1_boxGHZ_m_half_vs_one_at_pi_div_three` (`Papers/arxiv_2502_14449/WaysOut.lean`) contrasts the `m = 1` values plotted at `t ∈ {π/9, π/6, 2π/9, π/3}` against the `m = 1/2` predictions at the same times.
  - `erratum_1_appendix_m_half_pi_div_three` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) proves that evaluating `L737, L753, L763` literally at `m = 1/2` and `t = π/3` yields `1/4 - 8/(9π) + 32/(27π²)` and `1/4 + 8/(9π) + 32/(27π²)`, strictly distinct from the stated values `1/4 - 2/(9π) - 32/(27π²)` and `1/4 - 4/(9π) - 16/(27π²)`.
- **Repaired statements**: `sigmaAtWith m t` and `inner_boxGHZState_sigmaAtWith_triple` (`BoxObservables.lean`, `BohmianGHZ.lean`), together with `inner_frBoxState_p1`, `inner_frBoxState_p2`, and `inner_frBoxState_p3` (`FrauchingerRenner.lean`), keep the mass `m ≠ 0` explicit and evaluate at `t = π m / 3` (`ΔE_m t = π/2`).

### 2. Sign Convention for `←` in the Qubit Frauchinger–Renner Basis

- **Source location (`arXiv:2502.14449v2`)**: `GHZbohm.tex`, Appendix, `L676–677` vs. `L684, L687, L690, L693`.
- **Discrepancy**: `L676–677` defines `← = (↓ - ↑) / √2`, which disagrees in relative sign with the four algebraic expressions for `Ψ_FR` in `L684, L687, L690, L693`. Replacing `←` by `(↑ - ↓) / √2` makes all four lines coincide vectorially (`L684 = L687 = L690 = L693`).
- **Compiling Lean disproof**: `erratum_2_frLeftPaper_discrepancies` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) proves that under `frLeftPaper = (↓ - ↑) / √2`, none of lines 1, 3, or 4 (`frQubitStateLine1`, `frQubitStateLine3`, `frQubitStateLine4`) equals line 2 (`frQubitStateLine2`).
- **Repaired statement**: `frQubitState_four_forms_eq` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) proves exact equality of all four forms using `frLeftFixed = (↑ - ↓) / √2`.

### 3. Initial Right-Half Probability `p₄` in the Spatial Frauchinger–Renner System

- **Source location (`arXiv:2502.14449v2`)**: `GHZbohm.tex`, Appendix, `L773`.
- **Discrepancy**: `L773` states that with probability `1/12` both box particles are initially in the right halves of their intervals (`P^+_0 ⊗ P^+_0`). While `1/12` is the qubit (`c = 1`) probability `|⟪→ ⊗ →, Ψ_FR⟫|²`, the spatial box position-sign operator has overlap `c = 8/(3π) < 1`, so the true initial probability is `1/4 - c/3 + c²/6 = 1/4 - 8/(9π) + 32/(27π²) ≈ 0.08714 ≠ 1/12`.
- **Compiling Lean disproof**: `erratum_3_spatial_fr_initial_right_half_ne_one_twelfth` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) proves `(⟪frBoxState, twoBoxOp (halfProjPosWith m 0) (halfProjPosWith m 0) frBoxState⟫_ℂ).re ≠ 1/12`.
- **Repaired statement**: `inner_frBoxState_p4` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) establishes the exact value `1/4 - 8/(9π) + 32/(27π²)`.

### 4. Classical Lower Bound on `𝔼[X_a X_b X_c]` from Three `+c` `XYY` Correlations

- **Source location (`arXiv:2502.14449v2`)**: `GHZbohm.tex`, Section 3, `L458–463`.
- **Discrepancy**: From the three `XYY` correlations equal to `c = (8/(3π))³`, `L458–463` concludes that in a realistic model the product `X_a X_b X_c` is "more likely positive" (`𝔼[X_a X_b X_c] > 0`). By Mermin's inequality `𝔼[X_a Y_b Y_c + Y_a X_b Y_c + Y_a Y_b X_c - X_a X_b X_c] ≤ 2`, the sharp classical lower bound is `𝔼[X_a X_b X_c] ≥ 3c - 2`. At `c = (8/(3π))³`, `3c - 2 ≈ -0.165 < 0`, so positive `XYY` correlations of strength `c` do not force `𝔼[X_a X_b X_c] ≥ 0`. Nevertheless, `4c > 2` (equivalently `3c - 2 > -c`), so the quantum correlation `-c` remains impossible for any classical trajectory model.
- **Compiling Lean counterexample**: `erratum_4_three_xyy_correlations_do_not_force_pos_xxx` (`Papers/arxiv_2502_14449/BohmianNoGo.lean`) constructs an explicit 32-point probability space on `Bool × Bool × Bool × Fin 4` with `±1`-valued observables whose 1-body and 2-body expectations all vanish, whose three `XYY` expectations all equal `c = (8/(3π))³`, and whose `XXX` expectation is `3c - 2 < 0`.
- **Repaired statements**: `erratum_4_sharp_classical_lower_bound` and `no_classical_trajectory_model_boxGHZ` (using `four_mul_boxGHZ_coeff_gt_two` in `Papers/arxiv_2502_14449/BohmianNoGo.lean`).

### 5. Union-Bound Threshold and Classical Realizability of the Spatial FR Probabilities

- **Source location (`arXiv:2502.14449v2`)**: `GHZbohm.tex`, Appendix, `L770–778` and `L795–797`.
- **Discrepancy**: `L770–778` argues that combining the three small spatial FR probabilities (`p₁ ≈ 0.0591`, `p₂ ≈ 0.0484`, `p₃ ≈ 0.0591`) yields a contradiction with `p₄` as in the qubit case `(0, 0, 0, 1/12)`. As a function of the fidelity factor `c`, the union-bound margin `(p₁ + p₂ + p₃) - p₄` equals `1/2 - (7/12) c²`, which is negative only when `c² > 6/7` (`c > √(6/7) ≈ 0.9258`). At `c = 8/(3π) ≈ 0.8488`, the spatial quantum probabilities satisfy `p₄ < p₁ + p₂ + p₃` (`margin ≈ 0.0795 > 0`), and a joint classical probability distribution exists reproducing all four spatial FR probabilities and all eight one- and two-time `σ` expectations. (Unlike the GHZ no-go theorem in Section 3, the spatial FR probabilities do not violate the four-event union bound.)
- **Compiling Lean counterexamples / classical realization**:
  - `spatialFR_union_bound_holds` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) proves `0 < p₁ + p₂ + p₃ - p₄` for the quantum spatial FR probabilities at `c = 8/(3π)`.
  - `frClassicalMeasure_reproduces_probs` and `frClassicalMeasure_reproduces_expectations` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) construct an explicit 16-point probability measure `frClassicalMeasure` on `Bool × Bool × Bool × Bool` matching all four spatial FR probabilities `(p₁, p₂, p₃, p₄)` and all eight one- and two-time expectations.
- **Repaired threshold statements**: `spatialFR_union_margin_eq`, `spatialFR_union_margin_lt_zero_iff`, and `qubitFR_quantum_vs_classical_no_go` (`Papers/arxiv_2502_14449/FrauchingerRenner.lean`) characterize the exact threshold `6/7 < c²` and confirm the classical no-go theorem in the qubit (`c = 1`) regime.
