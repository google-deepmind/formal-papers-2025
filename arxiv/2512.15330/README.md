# Practical Challenges in Executing Shor's Algorithm on Existing Quantum Platforms (`arXiv:2512.15330`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, statistical signal-certification framework, and decoherence analysis in *Practical Challenges in Executing Shor's Algorithm on Existing Quantum Platforms* (`arXiv:2512.15330`).

## Source & Attribution

- **Title**: *Practical Challenges in Executing Shor's Algorithm on Existing Quantum Platforms*
- **Author(s)**: Paul Bagourd, Julian Jang-Jaccard, Vincent Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel
- **Copyright**: Copyright © 2025 Paul Bagourd, Julian Jang-Jaccard, Vincent Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15330 (`arXiv:2512.15330`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, derivations, inequalities, statistical hypothesis tests, experimental PASS/FAIL certifications, and decoherence analyses appearing in Sections 3.1, 4.1–4.3, and Appendix A (`main.tex`) of `arXiv:2512.15330`. Descriptive technology surveys, hardware roadmaps, and raw QPU execution logs/histograms (§2, §3.2, §4.2–4.3 empirical hardware plots, §5–7) are non-mathematical survey and experimental-reporting material outside formal proof scope.

All proofs are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2512_15330`, building directly on canonical upstream carriers from `Mathlib`, `TauCeti`, and `CslibFrontier` (`Cslib.Quantum.qft`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.ket`, `Cslib.Quantum.onFirst`, `TauCeti.fejerKernel`, `Real.convergent`, `ProbabilityTheory.binomial`, `Stirling`, and `Asymptotics.IsBigO`).

## Modules

| Module | Source sections | Main results |
| :--- | :--- | :--- |
| `Papers.arxiv_2512_15330.OrderFinding` | §3.1, §4.2, §4.3, App. A.2 | Modular-multiplication unitary `modMulUnitary`, orthonormal eigenbasis `modMulEigenstate`, classical factoring step `shor_factor_of_even_order`, odd-composite bound `ν_N ≥ 1 - 2^{-(m-1)} ≥ 1/2` (`classicalStepProb_ge_half`), and concrete order/factor checks for `N = 15, 21, 35` |
| `Papers.arxiv_2512_15330.AcceptanceWindows` | §4.1 (`eq:t_choice`), §4.3, App. A.2–A.3 | Precision bound `sq_le_two_pow_of_two_mul_ceil_logb_le`, Legendre CF recovery `cf_recovers_order_of_coprime`, nearest-bin window membership `nearestInt_mem_cfWindow_of_sq_lt`, pairwise disjointness, Lebesgue baseline `volume_cfContRegion_div_eq_inv`, and discrete inclusive baselines `experimental_baselines` |
| `Papers.arxiv_2512_15330.IdealQPE` | §4.2, App. A.2, App. A.5 | Parallel QPE circuit `qpeCircuitState`, Fejér/Dirichlet kernel `qpeKernelProb_eq_fejerKernel` & `qpeKernelProb_eq_sin_div`, uniform mixture `qpeOrderFindingProb_eq_avg`, universal `4/π²` peak bound `four_div_pi_sq_le_qpeKernelProb_of_abs_le_half`, `ideal_qpe_acceptance_prob_ge`, and `ideal_shor_perRunSuccess_ge` |
| `Papers.arxiv_2512_15330.RuntimeScaling` | §4.1 (`eq:expected_time`), App. A.2–A.3, App. A.5–A.6 | Geometric expectation `expectedRepetitions_eq_inv`, runtime `expectedRuntime_eq_div`, flat-spectrum failure `flat_spectrum_fails_polylog_threshold`, ideal bound `ideal_expectedRuntime_isBigO`, and polylogarithmic experimental scaling `experimental_expectedRuntime_isBigO` (`k = 0, 1, 2`) |
| `Papers.arxiv_2512_15330.BinomialCertification` | §4.3, App. A.4 | Exact `ProbabilityTheory.binomial` tail `binomialPValue_eq_probabilityTheory_binomial`, monotonicity, exact Type-I error bound `binomialTest_typeI_error_le`, Chernoff upper bound, Stirling–KL lower bound, and formal PASS/FAIL certifications `experiment_N15_passes`, `experiment_N21_passes`, `experiment_N35_a8_passes`, `experiment_N35_a4_fails` |
| `Papers.arxiv_2512_15330.Decoherence` | App. A.7 | Single-harmonic density matrix `isDensityMatrix_singleHarmonic`, exact inverse-QFT envelope `decohered_iqft_outcome_prob`, peak/zero locations `decohered_iqft_peaks_zero_and_half`, MSB fixed-point classification `msbTrunc_fixedPoints_odd` / `msbTrunc_fixedPoints_even`, and `r = 6` uniqueness disproofs |

## Source-to-Lean Correspondence

- **§3.1 Step 3 (`main.tex:184-188`)**: `Papers.arxiv_2512_15330.shor_factor_of_even_order`
- **§4.1 eq. `eq:expected_time` (`main.tex:221-224`)**: `Papers.arxiv_2512_15330.expectedRepetitions_eq_inv`, `Papers.arxiv_2512_15330.expectedRuntime_eq_div`
- **§4.1 eq. `eq:t_choice` (`main.tex:230-232`)**: `Papers.arxiv_2512_15330.sq_le_two_pow_of_two_mul_ceil_logb_le`, `Papers.arxiv_2512_15330.nearestInt_mem_cfWindow_of_sq_lt`
- **§4.2 Modular permutation unitary (`main.tex:289`)**: `Papers.arxiv_2512_15330.modMulPerm`, `Papers.arxiv_2512_15330.modMulUnitary`, `Papers.arxiv_2512_15330.unitaryEquiv_modMulUnitary_ket`
- **§4.3 Experimental parameters, baselines & binomial tests (`main.tex:310-355`)**: `Papers.arxiv_2512_15330.order_and_factors_15_7`, `order_and_factors_21_2`, `order_and_factors_35_4`, `order_and_factors_35_8`, `experimental_baselines`, `experiment_N15_passes`, `experiment_N21_passes`, `experiment_N35_a8_passes`, `experiment_N35_a4_fails`
- **Appendix A.2 eqs. `eq:psucc_factor`–`eq:AN` & classical step (`main.tex:498-524`)**: `Papers.arxiv_2512_15330.abs_div_sub_lt_iff_abs_sub_lt_cfHalfWidth`, `cf_recovers_rat_of_abs_sub_lt`, `cf_recovers_order_of_coprime`, `classicalStepProb_ge_one_sub_inv_two_pow`, `classicalStepProb_ge_half`, `classicalStepProb_semiprime_ge_half`
- **Appendix A.3 eqs. `eq:acc_bins`–`eq:excess` (`main.tex:527-538`)**: `Papers.arxiv_2512_15330.totalWindowLength_eq_div`, `volume_cfContRegion_div_eq_inv`, `flat_spectrum_fails_polylog_threshold`, `excessProb_pos_of_polylog_threshold`
- **Appendix A.4 eqs. `eq:hyp`–`eq:excess_mass` (`main.tex:540-556`)**: `Papers.arxiv_2512_15330.binomialPValue_eq_probabilityTheory_binomial`, `binomialPValue_mono_prob`, `binomialRejectionRegion`, `binomialTest_typeI_error_le`
- **Appendix A.5 eqs. `eq:ideal_mass`–`eq:psucc_constant` (`main.tex:558-567`)**: `Papers.arxiv_2512_15330.qpeKernelProb_eq_fejerKernel`, `qpeKernelProb_eq_one_of_sub_int`, `qpeKernelProb_eq_sin_div`, `qpeOrderFindingProb_eq_avg`, `four_div_pi_sq_le_qpeKernelProb_of_abs_le_half`, `ideal_qpe_acceptance_prob_ge`, `ideal_shor_perRunSuccess_ge`, `ideal_shor_perRunSuccess_N15`, `ideal_expectedRuntime_isBigO`
- **Appendix A.6 eqs. `eq:crun_exp`–`eq:polylog_total` (`main.tex:569-585`)**: `Papers.arxiv_2512_15330.experimental_expectedRuntime_isBigO`, `experimental_regime_ideal`, `experimental_regime_mild`, `experimental_regime_stronger`, `runtimeScaling_nonvacuity_witness`
- **Appendix A.7 Decoherence envelope & eigenphase fixed points (`main.tex:586-634`)**: `Papers.arxiv_2512_15330.isDensityMatrix_singleHarmonic`, `decohered_iqft_outcome_prob`, `decohered_iqft_peaks_zero_and_half`, `msbTrunc_fixedPoints_odd`, `msbTrunc_fixedPoints_even`, `msbTrunc_fixedPoints_r4_and_r6`, `dyadic_eigenphases_r4_and_r6`

## Formalization Notes

1. **MSB coarse-graining fixed points for `N = 21` (`r = 6`) in Appendix A.7 (`main.tex:603-615`, `arXiv:2512.15330`)**:
   Appendix A.7 states that among the six eigenphases $\Phi_6 = \{0, \frac{1}{6}, \frac{1}{3}, \frac{1}{2}, \frac{2}{3}, \frac{5}{6}\}$, only $\phi = \frac{1}{2}$ has a stable binary expansion under MSB truncation (meaning that erasing all bits after the MSB leaves an exact eigenphase in $\Phi_6$), contrasting this with $N = 15$ ($r = 4$) where both $\phi = 0$ (`0.0000...`) and $\phi = \frac{1}{2}$ (`0.1000...`) are identified as fixed points (`main.tex:617-628`). Because $\phi = 0 = 0/r$ belongs to $\Phi_r$ for every $r \ge 1$ and has binary expansion `0.0000...`, the fixed-point set of $\mathrm{msb}(\phi) = \lfloor 2\phi \rfloor / 2$ in $\Phi_r$ is $\{0, \frac{1}{2}\}$ for *every* even $r > 0$ (`Papers.arxiv_2512_15330.msbTrunc_fixedPoints_even`, `msbTrunc_fixedPoints_r4_and_r6`). We formalize three standard-Lean-axioms disproofs of the `r = 6` uniqueness wording under all three natural interpretations:
   - `Papers.arxiv_2512_15330.not_unique_msb_fixedPoint_r6`: $\phi = 0$ is also a fixed point of `msbTrunc` in $\Phi_6$.
   - `Papers.arxiv_2512_15330.not_unique_msb_image_mem_r6`: every $\phi \in \Phi_6$ satisfies `msbTrunc φ ∈ Φ_6` (for instance `msbTrunc (1/6) = 0 ∈ Φ_6`).
   - `Papers.arxiv_2512_15330.not_unique_dyadic_eigenphase_r6`: $\phi = 0$ also has a terminating binary (dyadic) expansion.
   Among *nonzero* eigenphases, $\phi = \frac{1}{2}$ is indeed the unique MSB fixed point for every even $r > 0$ (`Papers.arxiv_2512_15330.nonzero_msb_fixedPoints_even`), and the dyadic sets do differ between $r = 4$ (all four eigenphases dyadic) and $r = 6$ (only $\{0, \frac{1}{2}\}$ dyadic, `dyadic_eigenphases_r4_and_r6`).

2. **Continuous vs. discrete uniform baseline formulas (§4.3 `main.tex:310, 322, 332, 344, 354` vs. Appendix A.3 `main.tex:527-531`)**:
   Appendix A.3 computes the continuous acceptance baseline $b = (r \cdot 2 w_0) / L = 1 / r$ (`Papers.arxiv_2512_15330.volume_cfContRegion_div_eq_inv`), whereas the §4.3 histogram analysis uses discrete inclusive windows of width $2 \lfloor L / (2 r^2) \rfloor + 1$ around each of the $r$ peaks (`Papers.arxiv_2512_15330.discreteAcceptanceSet_uniform_prob`, `experimental_baselines`, and `discrete_vs_continuous_baseline_N15`). The display in `main.tex:310` writes $|\text{acceptance\_bins}| \times (2 \omega_0 + 1) / L$, where the leading factor is the peak count $r$ (matching all four experimental counts $4 \times 33 = 132$, $6 \times 57 = 342$, $6 \times 29 = 174$, and $4 \times 65 = 260$).

3. **Exact one-sided binomial tail verdicts (§4.3 `main.tex:322, 332, 344, 354`)**:
   All four experimental PASS/FAIL conclusions at $\alpha = 0.01$ hold rigorously for the exact discrete binomial upper tail $\Pr[X \sim \mathrm{Bin}(n, b) : X \ge h]$ (`experiment_N15_passes`, `experiment_N21_passes`, `experiment_N35_a8_passes`, `experiment_N35_a4_fails`). In particular, using the exact rational baselines from §4.3, the exact upper-tail probabilities are $\approx 2.02 \times 10^{-25}$ (`N = 15`), $\approx 5.89 \times 10^{-34}$ (`N = 21`), $\approx 1.225 \times 10^{-2}$ (`N = 35, a = 4`, FAIL), and $\approx 1.167 \times 10^{-4}$ (`N = 35, a = 8`, PASS), confirming every decision at $\alpha = 0.01$.
