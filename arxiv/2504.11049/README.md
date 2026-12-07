# Formalization of `arXiv:2504.11049`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A quantum algorithm for estimating the determinant* by Vittorio Giovannetti, Seth Lloyd, and Lorenzo Maccone (`arXiv:2504.11049v2`), covering the spectral rescaling and Popoviciu variance analysis (Appendix A), sparse Hamiltonian simulation and quantum phase estimation resource accounting (Appendix B), coupled QPE and Monte Carlo finite-sample error budget and complexity guarantees (main text and Appendix C), adaptive doubling-restart overhead and binary-truncation bias (Appendix D), and spectral-sum applications to thermal partition functions and von Neumann entropy.

## Source & Attribution

- **Title**: *A quantum algorithm for estimating the determinant*
- **Author(s)**: Vittorio Giovannetti, Seth Lloyd, Lorenzo Maccone
- **Copyright**: Copyright © 2025 Vittorio Giovannetti, Seth Lloyd, Lorenzo Maccone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11049 (`arXiv:2504.11049v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2504_11049` and are re-exported by `Papers/arxiv_2504_11049.lean`:

- `Papers/arxiv_2504_11049/Defs.lean`: matrix sparsity (`IsSparse`), max-entry norm (`maxEntryNorm`), Gershgorin/norm-vs-eigenvalue bounds, spectral functionals (`spectralSum`, `spectralMean`, `spectralVariance`, `spectralStdDev`, `logDet`, `logSpecMean`, `logSpecVar`, `logSpecStdDev`), log-determinant determinant identities (`log_re_det_eq_logDet`, `log_det_eq_logDet_real`), condition number (`conditionNumber`), and spectrum rescaling (`HasRescaledSpectrum`, `rescaleMatrix`).
- `Papers/arxiv_2504_11049/SpectralBounds.lean`: exact Popoviciu defect identity (`popoviciu_defect_eq`), variance/standard-deviation upper bounds with equality characterization, tight bounds on `|μ|` and `Δ` for rescaled spectra, the complexity-ratio bound `Δ^2 / |μ|^3 ≤ (log κ)^2 / (4 (log 2)^3)`, and explicit extremal rescaled matrices achieving equality.
- `Papers/arxiv_2504_11049/QuantumPhaseEstimation.lean`: exact Hamiltonian evolution `exp(i t A)`, controlled evolution, QPE unitary built directly on `Cslib.Quantum.qft`, exact output density matrix on `n⁻¹ I ⊗ |0⟩⟨0|`, derivation of the spectral-mixture measurement distribution `P(k) = n⁻¹ ∑_j P_QPE(k | λ_j)`, exact dyadic recovery, `4 / π^2` peak lower bound, inverse-square tail bound, and a kinematic model of the continuous-variable von Neumann pointer shift (`vonNeumannPointerShift`).
- `Papers/arxiv_2504_11049/ErrorBudget.lean`: finite-sample Monte Carlo estimator and i.i.d. expectation/MSE analysis via `Cslib.Probability.PMF` and `CslibFrontier.Probability.IID`, coupled QPE + Monte Carlo error decomposition `Δα_err ≤ Δα_qpe + Δα_mc`, Appendix C exact relative-error and Chebyshev bounds, Appendix D downward-truncation bias direction, and comparison of main-text Eq. (2) against Appendix C Eq. (C19).
- `Papers/arxiv_2504_11049/ComplexityAndApps.lean`: algebraic oracle cost model for Appendix B sparse Hamiltonian simulation and QPE resource accounting, end-to-end parameter existence and complexity bounds (Eqs. (1), (3), and (C22)), Appendix D doubling-restart overhead, general differentiable spectral-sum error bounds (Eq. (4)), thermal partition function `Z(β) = Re(Tr(exp(-β H)))`, von Neumann entropy bridged to `Cslib.Quantum.vonNeumannEntropy`, and concrete non-degenerate witnesses.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2504_11049.*`) |
| --- | --- |
| Sparsity & max-entry norm (`main.tex:66, 448-451`) | `IsSparse`, `maxEntryNorm`, `maxEntryNorm_le_of_abs_eigenvalues_le`, `abs_eigenvalue_le_sparsity_mul_maxEntryNorm` |
| Log-determinant identity $\alpha = \ln \det A = \sum_j \ln \lambda_j$ (Appendix A, Eq. (A1), `main.tex:60, 361-372`) | `logDet`, `det_eq_ofReal_prod_eigenvalues`, `re_det_eq_prod_eigenvalues`, `log_re_det_eq_logDet`, `log_det_eq_logDet_real` |
| Spectral rescaling $\lambda_j \in [1/(2\kappa), 1/2]$ and $\det$ shift (Appendix A, Eqs. (A4)–(A6), `main.tex:68-69, 373-383`) | `HasRescaledSpectrum`, `HasRescaledSpectrum.conditionNumber_le`, `HasRescaledSpectrum.maxEntryNorm_le_half`, `rescaleMatrix`, `hasRescaledSpectrum_rescaleMatrix`, `logDet_eq_logDet_rescaleMatrix_add` |
| Popoviciu variance bound & extremal saturation (Appendix A, Eq. (A7), `main.tex:384-389`) | `popoviciu_defect_eq`, `spectralVariance_le_sq_of_bounded`, `spectralVariance_eq_sq_of_bounded_iff`, `abs_logSpecMean_mem_Icc`, `logSpecStdDev_le_log_kappa_div_two`, `logSpecVar_div_abs_logSpecMean_cube_le`, `logSpecStdDev_eq_log_kappa_div_two_iff`, `exists_extremal_rescaled_matrix` |
| QPE unitary, maximally mixed state input, and spectral-mixture probabilities (`main.tex:93-107, 130-156`) | `hamiltonianEvolution`, `controlledEvolution`, `qpeUnitary`, `qpeUnitary_eigenstate_apply`, `qpeCondPMF`, `qpeOutputDensityMatrix`, `qpe_partialTraceLeft_diag_eq_spectral_mixture`, `qpeProb_dyadic`, `qpeProb_ge_four_div_pi_sq`, `qpeProb_le_inv_four_sq` |
| Continuous-variable von Neumann pointer shift (`main.tex:160-175`) | `vonNeumannPointerShift`, `vonNeumannPointerShift_zero`, `vonNeumannPointerShift_add` |
| Ideal Monte Carlo estimator, unbiasedness, RMSE & Chebyshev bound (Appendix C, Eqs. (C2)–(C6), `main.tex:517-555`) | `idealStringPMF`, `idealLogDetEst`, `idealLogDetEst_eq_sum_count`, `pmfExpect_idealLogDetEst`, `pmfRmse_idealLogDetEst`, `chebyshev_idealLogDetEst`, `relError_idealLogDetEst` |
| Coupled QPE + Monte Carlo error budget (Appendix C, Eqs. (C7)–(C19), `main.tex:567-705`) | `noisyStringPMF`, `noisyLogDetEst`, `noisyLogDetEst_eq_sum_count`, `pmfExpect_noisyLogDetEst`, `pmfRmse_le_add`, `abs_log_sub_log_le_rescaled`, `abs_noisyLogDetEst_sub_idealLogDetEst_le`, `qpeRmse_logDet_le`, `totalRmse_logDet_le`, `relError_logDet_le`, `relError_logDet_le_eps`, `chebyshev_relError_logDet_le_eps` |
| Appendix B resource accounting & cost domination (Appendix B, Eqs. (B1)–(B11), `main.tex:413-511`) | `berryTau`, `berryQueryCost`, `berryTwoQubitCost`, `oracleSimTimeCost`, `globalSimCost`, `qpeStepCost`, `logDetTotalCost`, `oracleSimTimeCost_le`, `globalSimCost_le_of_queryCost_le`, `berryTwoQubitCost_le_of_rescaled`, `nat_mul_log_le_two_pow`, `logDetTotalCost_le_of_rescaled` |
| End-to-end accuracy & complexity scaling (Eqs. (1), (3), and (C22), `main.tex:73-75, 190-207, 698-718`) | `real_N_mc_mul_N_qpe_eq`, `exists_params_relError_and_cost_le` |
| Appendix D doubling-restart overhead & downward-truncation bias (`main.tex:730-744`) | `doubling_schedule_overhead_lt`, `noisyLogDetEst_le_idealLogDetEst_of_le`, `abs_logDet_le_abs_expect_noisyLogDetEst_of_le` |
| General differentiable spectral-sum bound (Eq. (4), `main.tex:238-250`) | `avg_abs_deriv_le_max`, `relError_spectralSum_le_of_deriv_le`, `relError_spectralSum_le_of_nonneg` |
| Thermal partition function $Z(\beta) = \mathrm{Tr}(e^{-\beta H})$ (`main.tex:39-40, 226-230`) | `partitionFunction`, `partitionFunction_pos`, `partitionFunction_eq_re_trace_exp`, `relError_partitionFunction_le` |
| Von Neumann entropy $S(\rho) = -\sum_j p_j \ln p_j$ (`main.tex:41-43, 231-236`) | `vonNeumannEntropyNat`, `vonNeumannEntropyNat_eq_log_two_mul_cslib`, `vonNeumannEntropyNat_nonneg`, `relError_vonNeumannEntropyNat_le` |
| Non-degenerate end-to-end witnesses (non-diagonal $2$-sparse $A$ wired to `qpeCondPMF`, plus partition-function & entropy witnesses) | `nonDiagonalWitnessMatrix`, `end_to_end_qpe_logDet_witness`, `joint_complexity_and_apps_witness` |

## Upstream Libraries Reused

- **Mathlib**: Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`, `Matrix.PosDef`), matrix exponential (`NormedSpace.exp`, `Matrix.exp_conj`, `Matrix.exp_diagonal`), mean value theorem (`Convex.norm_image_sub_le_of_norm_deriv_le`), and real/complex logarithms (`Real.log`, `Real.negMulLog`).
- **CSLib (`Cslib`)**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Quantum.qft`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.ket`, and `Cslib.Quantum.vonNeumannEntropy`.
- **CSLib Frontier (`CslibFrontier`)**: `CslibFrontier.Probability.{IID,Product,PMF.Expect}`, `CslibFrontier.Foundations.Quantum.{Fourier,DensityMatrix,Measurement,DensityMatrix.Holevo}`, and `CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker`.

## Formalization Notes

1. **Main-text linearized error bound Eq. (2) vs. Appendix C exact bound Eq. (C19) (`main.tex:184-189` vs. `main.tex:685-705`, `arXiv:2504.11049v2`)**:
   In the main text (`main.tex:184-189`), the relative QPE contribution to the log-determinant error is written using the first-order linearized estimate `2κ / (2^m |μ|)`, omitting the denominator `(1 - 2κ / 2^m)` that arises when an eigenvalue is perturbed downward (`λ_j^(k) = λ_j - δ` with `δ = 2^{-m}` under the two-sided accuracy bound Eq. (C7), `main.tex:567`). In Appendix C (`main.tex:685-705`), the authors derive the exact bound `2κ 2^{-m} / ((1 - 2κ 2^{-m}) |μ|)` (Eq. (C19)) and choose `2^m ≥ 2κ (2 / (|μ| ε) + 1)` (`main.tex:701`), which restores the full target-`ε` guarantee and all downstream complexity bounds. In `ErrorBudget.lean`, we formalize all three facts:
   - `relError_logDet_le` and `relError_logDet_le_eps` prove Appendix C's exact bound Eq. (C19) and target-`ε` guarantee unconditionally;
   - `relError_logDet_le_linearized_of_ge` proves that Eq. (2) holds literally when QPE perturbations are one-sided upward (`λ_j ≤ λ_j^(k) ≤ λ_j + δ`);
   - `linearized_pri_counterexample` proves that under two-sided Eq. (C7) perturbations on the positive definite matrix `A = (1/2) I_2` (`κ = 1`, `m = 2`, `N = 1`, `λ_j^(k) = 1/4`), the actual relative error strictly exceeds the linearized main-text bound `2κ 2^{-m} / |μ|` while obeying Appendix C's exact bound `2κ 2^{-m} / ((1 - 2κ 2^{-m}) |μ|)`.
2. **Integer parameter rounding in `exists_params_relError_and_cost_le`**:
   The asymptotic derivation in `main.tex:700-715` treats `N = (2 Δ / (|μ| ε))^2` and `2^m = 2κ (2 / (|μ| ε) + 1)` as continuous real quantities. To obtain integer `N ≥ 1` and `m : ℕ` whose product `N * 2^m` stays within a constant factor of the real expression (via `⌈r⌉ ≤ 2 r` for `r ≥ 1`), `exists_params_relError_and_cost_le` explicitly records the non-degenerate sampling-regime conditions `|μ| ε ≤ 2` and `|μ| ε ≤ 2 Δ`. In the degenerate regime `2 Δ < |μ| ε` (for instance `Δ = 0` when all eigenvalues coincide), `N = 1` already suffices for the Monte Carlo term in `relError_logDet_le_eps`.
3. **Sparse Hamiltonian simulation oracle cost model (`ComplexityAndApps.lean`)**:
   Following Appendix B of the paper (which cites Berry et al.), the sparse Hamiltonian simulation query and two-qubit gate counts (`berryQueryCost`, `berryTwoQubitCost`, `oracleSimTimeCost`, `globalSimCost`, `logDetTotalCost`) are modeled algebraically as an oracle cost model rather than constructing the sparse simulation circuit itself. Accordingly, `qpeUnitary` in `QuantumPhaseEstimation.lean` uses exact Hamiltonian evolution `exp(i t A)`, and the Hamiltonian-simulation approximation error `η` is tracked in the resource-accounting inequalities without being propagated into `qpeUnitary`.
4. **Kinematic model of the continuous-variable von Neumann pointer shift (`QuantumPhaseEstimation.lean`)**:
   `vonNeumannPointerShift` models the continuous-variable pointer-variable analogy from the main text (`main.tex:129-136`) kinematically via the translated wavepacket `ψ_j φ(x - λ_j t)` and its one-parameter group law (`vonNeumannPointerShift_zero`, `vonNeumannPointerShift_add`), rather than constructing the unbounded operator `exp(-i t A ⊗ P)` on `L^2(ℝ)`.
