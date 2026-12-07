# Formalization of `arXiv:2501.00909v1`: RIS-Aided Integrated Sensing and Communication Systems under Dual-polarized Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *RIS-Aided Integrated Sensing and Communication Systems under Dual-polarized Channels*
- **Author(s)**: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan Yu, Yasheng Jin, Jiangzhou Wang
- **Copyright**: Copyright © 2025 Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan Yu, Yasheng Jin, Jiangzhou Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00909 (`arXiv:2501.00909v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical system model, optimization reformulations, algorithm convergence/optimality properties, complexity scaling, and analytical channel/quantization/beampattern models from `isac_polarization.tex` (`arXiv:2501.00909v1`), Sections II–V. All definitions, theorems, repairs, and counterexamples compile with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Empirical Monte Carlo plots and benchmark curves reported in Section V (Figs. 3–9) are numerical simulation experiments rather than mathematical theorems; the analytical formulas defining those simulation scenarios (path loss, XPD-to-coupling conversion, single-polarized comparison rates, discrete `M`-bit quantization, and dual-polarized transmit beampatterns) are formalized in `AlgorithmsAndAnalysis.lean`.

Several typographical and index-order discrepancies in the preprint—such as the horizontal selection matrix $\mathbf{E}_2$ (`isac_polarization.tex:339`, label `EvEh`), the quadratic block-Hadamard matrix $\mathbf{\Xi}$ (`isac_polarization.tex:520–528`, label `eq:46`), omitted selection matrices and $h(\mu_1)$ in Section IV-C, and the stale iterate $\mathbf{\Phi}^{(n)}$ in Step 6 of Algorithm 3—are verified via explicit counterexamples and cleanly repaired; see `## Formalization Notes` below.

## Module Structure

- [`../arxiv-2501.00909.lean`](Papers/arxiv_2501_00909/) — Top-level module re-exporting all six submodules under `Papers.arxiv_2501_00909`.
- [`Defs.lean`](Papers/arxiv_2501_00909/Defs.lean) — Dual-polarized block matrices (`dpBlockMatrix`, `dpRisMatrix`), polarization selection matrices (`vertSelect`, `horizSelect`), ULA steering and target responses (`steeringVec`, `targetResponse`), Rician and cascaded RIS channels (`ricianDpChannelG`, `ricianDpChannelHr`, `effectiveChannel`), power/rate/SNR metrics (`totalTransmitPower`, `sumRateNat`, `sumRateBit`, `radarSnr₁`, `radarSnr₂`), and problem `(P1)` feasibility (`IsP1Feasible`).
- [`SystemModel.lean`](Papers/arxiv_2501_00909/SystemModel.lean) — Gaussian symbol/channel expectation derivations via `TauCeti.Probability.properComplexGaussianMeasure` (`transmitPower_eq_integral_properComplexGaussian`, `dpDirectChannel_xpd_eq`, `dpDirectChannel_xpc_eq_zero`, `radarSnr₁_eq_integral_properComplexGaussian`, `radarSnr₂_eq_integral_properComplexGaussian`), MVDR Rayleigh quotient optimality (`radarRayleigh_le`, `radarRayleigh_opt_eq`), `E₂` counterexamples (`isac_polarization.tex:339`), and a nontrivial `(P1)` feasibility witness (`exists_p1_feasible_nontrivial`).
- [`WmmseReformulation.lean`](Papers/arxiv_2501_00909/WmmseReformulation.lean) — MSE matrix expectation identity (`mseMatrix_eq_integral_properComplexGaussian`), closed-form MMSE filter `optFilter` and Woodbury identity (`mseMatrix_optFilter_eq_woodbury_inv`, `optFilter_trace_optimal`), Stein's-loss weight `optWeight` (`wmmseUserObj_eq_sub_logDetDiv`), and WMMSE–sum-rate equivalence (`wmmseSumRateObj_opt_eq_sumRateNat`, `wmmseSumRateObj_eq_sumRateNat_iff`, `wmmseMinObj_opt_eq_sub_sumRateNat`).
- [`PhaseShiftMM.lean`](Papers/arxiv_2501_00909/PhaseShiftMM.lean) — Trace expansion of the phase-shift objective (`phaseRawObj_eq_trace_form`), linear trace vectorization (`trace_dpRisMatrix_mul_eq`), disproof of the literal `Ξ` formula (`literalXi_counterexample`, `isac_polarization.tex:520–528`) alongside the repaired PSD factorization (`repairedXi_posSemidef`, `trace_mul_dpRisMatrix_eq_repairedXi`), quadratic majorization (`lemma1_majorization`), closed-form unit-modulus update (`mmPhaseUpdate`, `mmSurrogate_maximizer`), and monotonic MM descent (`phaseRawObj_mmPhaseUpdate_le`).
- [`PrecodingPenalty.lean`](Papers/arxiv_2501_00909/PrecodingPenalty.lean) — Penalty objective and closed-form precoder optimality (`calFSol_global_min`), power-splitting `{X_k}` KKT strong duality and bisection contraction (`calXSol_global_min`, `bisectTauStep_invariant`), unified sensing QCQP dual unboundedness and strong duality for `{Y_k, Z_k}` covering both $M > 0$ and the $M = 0$ sphere case (`calY_global_min_of_M_pos`, `calY_global_min_of_M_zero`, `calZ_global_min_of_M_pos`, `calZ_global_min_of_M_zero`), and the `literalH` counterexample (`literalH_errata_counterexample`).
- [`AlgorithmsAndAnalysis.lean`](Papers/arxiv_2501_00909/AlgorithmsAndAnalysis.lean) — Cross-section WMMSE link identities (`wmmseMinObj_eq_phaseRawObj_add_const`, `wmmseMinObj_eq_precodingWmmseObj_add_const`), PDD inner feasibility/descent (`pddInit_invariant`, `pddInnerStep_feasible_and_descent`) and outer penalty asymptotics (`pddOuterPenalty_tendsto_zero`, `pddPenaltyWeight_tendsto_atTop`), AO monotonicity (`aoUWPhiStep_sumRate_monotone`, `aoOuterStep_sumRate_monotone`), Algorithm 3 step-6 counterexample (`overallAlg_step6_errata_counterexample`), complexity dimension analysis (`xi_card_cube_and_sq`, `complexityPhasePaper_lt_exact`), and Section V formulas (`pathLossDb_antitone`, `xpd_of_xpdDbToBeta`, `dp_blockDiag_sumRateNat_eq_sp_sum`, `exists_quantizedPhase_argmin`, `totalBeampattern_le_mul_normSq`).

## Formalization Notes

All references below cite compiled locations in `isac_polarization.tex` (`arXiv:2501.00909v1`).

1. **Horizontal selection matrix `E₂` (`isac_polarization.tex:339`, label `EvEh`)**:
   The text prints `E₁ = [I_{N_t} 0_{N_t}]`, `E₂ = [0_{N_t} 1_{N_t}]`, where `1_{N_t}` denotes the `N_t × 1` all-ones vector (line 164), giving `N_t + 1 ≠ 2 * N_t` columns (`literalHorizSelect_dim_mismatch`); even if interpreted as the `N_t × N_t` all-ones matrix (`literalHorizSelectMat`), `E₂ E₂ᴴ = I_{N_t}` and `E₁ᴴ E₁ + E₂ᴴ E₂ = I_{2N_t}` fail for `N_t ≥ 2` (`literalHorizSelectMat_counterexample`). Formalized using `horizSelect N_t = [0_{N_t}, I_{N_t}]`.
2. **Sum-rate logarithm base (`isac_polarization.tex:322–324`, label `sumrate`)**:
   Line 322 states the sum rate is "in nat/s/Hz", whereas the display prints `\log_2` (and drops the subscript `k` on `\sigma^2` in `J_k`, restored in line 415). Formalized as both `sumRateNat` (used in WMMSE equivalence and `W_k^{opt}`) and `sumRateBit` (`sumRateBit_eq_sumRateNat_div_log_two`).
3. **Sensing SNR step (a) notation (`isac_polarization.tex:366–367`)**:
   Prints `\sigma_1^2` for `\sigma_r^2` and `x₁ᴴ V₁ᴴ V₁ x` for `x₁ᴴ V₁ᴴ V₁ x₁`; formalized with `σ_r` and `x₁` (`radarSnr₁_eq_integral_properComplexGaussian`).
4. **Receive filter dimension (`isac_polarization.tex:404`, labels `eq:13`–`eq:14`, `eq:17`)**:
   Text writes `U_k ∈ ℂ^{2×1}`, whereas the receive filter, MSE, and WMMSE expressions require `U_k ∈ ℂ^{2×2}` (`mseMatrix`, `optFilter`).
5. **Phase-shift expansion typos (`isac_polarization.tex:465, 488, 492`, labels `eq:41`, `eq:43`, `eq:44`)**:
   Line 465 omits `ᴴ` on the second `Φ`, line 488 prints `k = i` in the lower summation index for `const₁`, and line 492 writes `N_kᴴ = G N_k W_k U_kᴴ H_{ru,k}` instead of `G F_k W_k U_kᴴ H_{r,k}`. Repaired in `phaseCoeffNkH` and `trace_phaseRawObj_eq`.
6. **Quadratic block-Hadamard matrix `Ξ` (`isac_polarization.tex:520–528`, label `eq:46`)**:
   The literal indexing `Ξ_{i,j} = F_{j₂,i₁} ⊙ C_{i₂,j₁}` (`literalXi`) is generally non-Hermitian and violates `tr(F Φ C Φᴴ) = φᴴ Ξ φ` even for `L = 1` diagonal PSD `F, C` (`literalXi_counterexample`). The exact identity holds for `Ξ_{(i₁,i₂),(j₁,j₂)} = F_{i₁,j₁} ⊙ C_{j₂,i₂}ᵀ` (`repairedXi`, `repairedXi_posSemidef`, `trace_mul_dpRisMatrix_eq_repairedXi`). Also Lemma 1 (line 558, label `lemmaphi`) prints `φᴴ Υ₁ φ` on the LHS for `φᴴ Ξ φ`.
7. **Omitted selection matrices and Hessian dimension in Section IV-C (`isac_polarization.tex:593–669`)**:
   Auxiliary constraints `Y_k = V₁ F_k`, `Z_k = V₂ F_k` omit `E₁`, `E₂` (`V₁ E₁ F_k`, `V₂ E₂ F_k`), and line 663 prints `I_{N_t}` instead of `I_{2N_t}` in `A_k` (`calFA_def`, `calFSol_global_min`).
8. **Sensing dual formula `h(μ₁)` (`isac_polarization.tex:777–816`, lines 781–786, label `h_u`)**:
   Text writes `Δ({Y_k}, V₁) = ∑_k V₁ Y_k Y_kᴴ V₁ᴴ` (`literalDelta`) and sums `i = 1..N_t` (`literalH`), whereas `∑_k ‖Y_k(μ₁)‖_F² = ∑_k ‖V₁ E₁ F_k‖_F² / (1 - μ₁)²` (`sensingAuxH`, disproved in `literalH_errata_counterexample`). Moreover, when `M = ∑_k ‖V₁ E₁ F_k‖_F² = 0` and `γ₁_th σ_r² > 0`, no root `μ₁ ∈ [0, 1)` exists and the global minima lie on the Frobenius sphere `∑_k ‖Y_k‖_F² = γ₁_th σ_r²` (`calY_global_min_of_M_zero`, `calZ_global_min_of_M_zero`).
9. **Algorithm 3 Step 6 stale phase matrix (`isac_polarization.tex:828`, Algorithm 3, label `overallAlg`)**:
   Step 6 updates `F^{(n+1)}` using `Φ^{(n)}` rather than `Φ^{(n+1)}` updated in Step 5; using `Φ^{(n)}` can strictly decrease the true sum rate (`overallAlg_step6_errata_counterexample`), whereas updating `F^{(n+1)}` under `Φ^{(n+1)}` preserves feasibility and monotonic non-decrease (`aoOuterStep_sumRate_monotone`).
10. **Phase-update complexity dimension (`isac_polarization.tex:842`)**:
    Section IV-D prints `8 L³ + 4 T_MM L²` (consistent with `2L`-dimensional `Φ`), whereas `Ξ` has size `4L × 4L`, giving `(4L)³ = 64 L³` and `T_MM (4L)² = 16 T_MM L²` (`xi_card_cube_and_sq`, `complexityPhasePaper_lt_exact`).
11. **Section V textual minor notes (`isac_polarization.tex:866, 907`)**:
    Simulation coordinate text (line 866) swaps target angles `-20°`/`40°` relative to Fig. 2, and line 907 swaps `V₁ F_k`, `V₂ F_k` across `X_k, Y_k, Z_k`.
