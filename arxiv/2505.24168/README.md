# Rydberg Atomic Receivers for Multi-Band Communications and Sensing

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi
Zheng, and Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band Communications and Sensing*
(`arXiv:2505.24168v3`; compiled source `manuscript_arxiv.tex`).

## Source & Attribution

- **Title**: *Rydberg Atomic Receivers for Multi-Band Communications and Sensing*
- **Author(s)**: Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.24168 (`arXiv:2505.24168v3`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Status

All formalizable compiled definitions, theorems, remarks, derivations, and appendix proofs of
`arXiv:2505.24168v3` (`manuscript_arxiv.tex`) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproven
conjectures:

- **Signal model, quantum state, Hamiltonian, and Lindblad steady states (Sections II, III-A, Appendix A)**:
  Models the incident multi-band RF and heterodyne baseband signals (`multiBandRfSignal`,
  `heterodyneBaseband`), free-space line-of-sight channel coefficient `losChannelCoeff`, QAM and
  negative-phase displacement-sensing baseband signals (`commDataSignal`, `exactSensingDataSignal`,
  `sensingDataSignal`, `norm_exactSensingDataSignal_sub_le`), the `(N + 3)`-level resonant Rydberg
  Hamiltonian (`rydbergHamiltonian`), both the full and simplified Lindblad relaxation
  superoperators (`fullLindbladRelaxation`, `lindbladRelaxation`), and optical/photocurrent readout
  (`probeLaserPowerFromRho`, `equivInputPhotocurrent`, `photocurrentFromRho`) in `Defs.lean`.
  `LindbladSteadyState.lean` establishes the closed-form steady-state density matrix
  `steadyStateRho` as a Hermitian, positive-semidefinite, unit-trace `(N + 3) × (N + 3)` complex
  matrix satisfying `lindbladRHS = 0` (Theorem 1 and Eq. (15)), single-active-band recovery
  (`steadyState_singleActiveBand_coherence`, Eq. (16)), and all general-`N` Appendix A entries
  (`steadyState_appendixA_entries`), while `SteadyStateUniqueness.lean` characterizes
  bright-subspace uniqueness under `HasZeroDarkPopulation`, unconditional `N = 1` uniqueness, and
  `N ≥ 2` dark-state non-uniqueness counterexamples.
- **Photocurrent transfer function, Fréchet linearization, demodulation, and Appendix B noise (Sections III-B, III-C, IV-A, Appendix B)**:
  Derives the nonlinear output photocurrent `outputPhotocurrent` (Eq. (17)), exact Fréchet
  derivative `hasFDerivAt_probeLaserPower` matching `v3`'s signed gradient (Eq. (18)),
  strong-reference Fréchet linearization `hasFDerivAt_heterodyne_outputPhotocurrent_zero` (Eq. (19)),
  finite-window orthogonal harmonic I/Q quadrature demodulation
  `iqDemodulate_linearizedIfPhotocurrent`, Appendix B photon shot and blackbody-plus-vacuum
  spectral noise derivation (`boseEinsteinOccupation`, `modeDensityPerVolFreq`, `avgEnergyPerMode`,
  `extrinsicSpectralEnergyDensity`, `extrinsicFieldSpectralDensity`), and SNR monotonicity
  (`TransferFunction.lean`).
- **Sensitivity decoupling and maximization (Section IV, Section VI-A, Appendix C)**:
  Formalizes `effectiveRabiFreq` (Eq. (26)), `rabiSumSquare`, and the bijection to
  `Optimization.simplexBudgetSet Finset.univ 1` (`rabiAttention`, Eq. (27); `reconstructRabiFreq`,
  Eq. (29)), proves Remark 2's Rydberg level-population proportionality
  `steadyState_rfDiag_eq_mul_rabiAttention` (Eq. (28)), proves multiplicative gain decoupling
  `bandGain_eq_decoupled` (Eqs. (31)–(32)), establishes global unimodality and uniqueness of
  `optimalEffectiveRabiFreq` in `theorem2_optimalEffectiveRabiFreq` (and
  `theorem2_optimalRabiSumSquare`, Theorem 2), proves the Section IV steepest-slope identity
  `normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq`, and formalizes Section VI-A's chain-rule gain
  factorization and linear-contour invariance
  (`probeLaserPowerPartial_sq_eq_deriv_sumSq_mul_attention`,
  `dcBiasCurrent_contour_const_of_weighted_power_eq`) (`SensitivityMax.lean`).
- **Multi-band communications and sensing optimization (Section V, Section VI-B/C, Appendix D)**:
  Formalizes ML QAM detection via `InformationTheory.complexGaussianPDF` and
  `TauCeti.Probability.properComplexGaussianPDFReal` (`isMaxOn_complexGaussianPdf_comm_iff_isMinOn_dist`),
  spectral efficiency concavity, exact second derivative matching Section V-A, optimal
  water-filling Rabi attention (`theorem3_optimalCommRabiAttention`, Theorem 3, via
  `Optimization.existsUnique_rationalLogSimplexMax`), negative-phase ML displacement estimation on
  `[-π c / ω, π c / ω)` (`mlDisplacementEstimator`, `mlDisplacementEstimator_unique_on_Ico`),
  canonical `TauCeti.Probability.uniformMeasure` prior second moment
  (`uniformSymmetricSecondMoment_eq_variance`), `properComplexGaussianMeasure` Fisher information
  and `Statistics.Estim.cramer_rao_scalar` Cramér–Rao lower bound with locally unbiased attainment
  (`scalarFisherInfo_sensing_eq`, `neg_integral_secondDeriv_sensingLogLikelihood_eq`,
  `displacementCRLB_le_variance_of_locallyUnbiased`, `exists_locallyUnbiased_attains_displacementCRLB`),
  CRLB/NCRLB decomposition, optimal sensing Rabi attention over both
  `Optimization.posSimplexBudgetSet` and `ℝ≥0∞`-valued `Optimization.simplexBudgetSet`
  (`Optimization.isMinOn_ennreal_harmonicSimplexMinimizer`), and the Table I / Section VI-B/C
  Cesium dual-band benchmarks (`MultiBandComm.lean`, `MultiBandSensing.lean`).
- **Experimental measurements and numerical plots**: Hardware oscilloscope measurements
  (Section VI-A, Figs. 5–6) and empirical ODE89/simulated performance figures (Section VI-B/C,
  Figs. 7–11) are experimental or numerical visualizations rather than mathematical theorem
  statements and are not formalized; Section VI-A's analytical contour/chain-rule derivation and
  Section VI-B/C's Cesium dual-band system parameters are verified in `SensitivityMax.lean`,
  `cesiumDualBand_comm_benchmark`, `cesiumDualBand_comm_benchmark_los`, and
  `cesiumDualBand_sensing_benchmark`. Five localized discrepancies in `arXiv:2505.24168v3` are
  documented with compiling Lean 4 counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes).

## Module Map

| Source Section / Reference | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| General simplex KKT & harmonic minimization | `PaperLib/Optimization/NonlinearProgramming/SimplexResource.lean` | `Optimization.simplexBudgetSet`, `Optimization.isMaxOn_simplexBudgetSet_of_kkt`, `Optimization.harmonicSimplexMinimizer`, `Optimization.isMinOn_ennreal_harmonicSimplexMinimizer` |
| Saturating rational-log water-filling | `PaperLib/Optimization/NonlinearProgramming/RationalLogWaterfilling.lean` | `Optimization.rationalLogUtility`, `Optimization.rationalLogDeriv`, `Optimization.rationalLogAlloc`, `Optimization.existsUnique_rationalLogSimplexMax` |
| Complex Gaussian density & entropy | `PaperLib/InformationTheory/Entropy/ComplexGaussian.lean` | `InformationTheory.complexGaussianPDF`, `InformationTheory.complexGaussianPDF_eq_properComplexGaussianPDFReal` |
| Scalar/matrix Cramér–Rao bounds | `PaperLib/Statistics/Estimation/CramerRao/FisherMatrixBound.lean` | `Statistics.Estim.paramMeasure`, `Statistics.Estim.scalarScore`, `Statistics.Estim.scalarFisherInfo`, `Statistics.Estim.cramer_rao_scalar`, `Statistics.Estim.cov_scoreVec_eq_fderiv_mean` |
| Sec. II (Eqs. (1)–(14)) | `Papers/arxiv_2505_24168/Defs.lean` | `heterodyneBaseband`, `multiBandRfSignal`, `losChannelCoeff`, `commDataSignal`, `sensingDataSignal`, `norm_exactSensingDataSignal_sub_le`, `rfRabiFreq_eq_rabiPhasor`, `darkRydbergSubspace`, `rydbergHamiltonian`, `lindbladRHS`, `exists_fullLindbladRelaxation_half_factor_counterexample`, `absorptionCoeff`, `probeLaserPowerFromRho`, `equivInputPhotocurrent`, `photocurrentFromRho` |
| Sec. II-B, III-A, App. A (Thm. 1, Eqs. (15)–(16)) | `Papers/arxiv_2505_24168/LindbladSteadyState.lean` | `rydbergHamiltonian_isHermitian`, `trace_lindbladRHS_eq_zero`, `steadyStateRho`, `steadyStateRho_posSemidef`, `steadyStateRho_trace_eq_one`, `lindbladRHS_steadyStateRho_eq_zero`, `steadyState_coherence`, `steadyState_singleActiveBand_coherence`, `steadyState_appendixA_entries`, `zeroRfSteadyStateRho_isSteadyState` |
| Sec. III-A & App. A (uniqueness / dark states) | `Papers/arxiv_2505_24168/SteadyStateUniqueness.lean` | `HasZeroDarkPopulation`, `steadyState_unique_of_darkPopulationZero`, `steadyState_unique_singleBand`, `darkSteadyStateRho`, `exists_darkSteadyState_counterexample`, `exists_dualBand_darkSteadyState_counterexample` |
| Sec. III-B, III-C, IV-A, App. B (Eqs. (17)–(19)) | `Papers/arxiv_2505_24168/TransferFunction.lean` | `outputPhotocurrent_eq_from_steadyStateRho`, `hasFDerivAt_probeLaserPower`, `hasFDerivAt_heterodyne_outputPhotocurrent_zero`, `linearizedIfPhotocurrent`, `iqDemodulate_linearizedIfPhotocurrent`, `extrinsicFieldSpectralDensity_eq_from_energyDensity`, `totalNoiseVar`, `strictMonoOn_bandSNR_gainRatio`, `exists_dcBiasCurrent_pin_vs_iin_counterexample` |
| Sec. IV, VI-A, App. C (Def. 1, Rem. 2–3, Thm. 2, Eqs. (26)–(32)) | `Papers/arxiv_2505_24168/SensitivityMax.lean` | `effectiveRabiFreq`, `rabiSumSquare`, `rabiAttention`, `reconstructRabiFreq`, `steadyState_rfDiag_eq_mul_rabiAttention`, `bandGain_eq_decoupled`, `decoupledBandSNR`, `theorem2_optimalEffectiveRabiFreq`, `theorem2_optimalRabiSumSquare`, `normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq`, `bandGain_sq_eq_deriv_sumSq_mul_attention`, `dcBiasCurrent_contour_const_of_weighted_power_eq`, `exists_auxSensitivityG_deriv_typo_counterexample` |
| Sec. V-A, VI-B/C, App. D (Thm. 3) | `Papers/arxiv_2505_24168/MultiBandComm.lean` | `complexGaussianPdf_eq_properComplexGaussianPDFReal`, `isMaxOn_complexGaussianPdf_comm_iff_isMinOn_dist`, `spectralEfficiencyFromSNR_eq_spectralEfficiency`, `hasDerivAt_spectralEfficiency_secondCoord`, `strictConcaveOn_spectralEfficiency`, `exists_commKKT_log2_counterexample`, `theorem3_optimalCommRabiAttention`, `cesiumDualBand_comm_benchmark`, `cesiumDualBand_comm_benchmark_los` |
| Sec. V-B, VI-B/C (ML estimation, CRLB/NCRLB) | `Papers/arxiv_2505_24168/MultiBandSensing.lean` | `mlDisplacementEstimator_noiseless_exact`, `isMaxOn_sensingGaussianLikelihood_mlDisplacementEstimator`, `mlDisplacementEstimator_unique_on_Ico`, `uniformSymmetricSecondMoment_eq_variance`, `uniformDisplacementSecondMoment_eq`, `scalarFisherInfo_sensing_eq`, `neg_integral_secondDeriv_sensingLogLikelihood_eq`, `displacementCRLB_le_variance_of_locallyUnbiased`, `exists_locallyUnbiased_attains_displacementCRLB`, `displacementNCRLB_decoupled_eq`, `strictConvexOn_sum_displacementNCRLB`, `optimalSensingRabiAttention_isMinOn_ennreal_simplex`, `cesiumDualBand_sensing_benchmark` |
| Top-level re-export umbrella | `Papers/arxiv_2505_24168.lean` | Publicly imports all seven paper modules |

## Formalization Notes

The notes below document five localized statement or notation discrepancies in the compiled `v3`
source `manuscript_arxiv.tex` (`arXiv:2505.24168v3`). Earlier preprint typos in the photocurrent
gradient sign (Eq. (18)) and the spectral-efficiency second derivative (Section V-A) were already
corrected by the authors in `v3`. Each remaining item below is paired with a compiling Lean 4
counterexample on the paper's physical carriers under all standing assumptions, together with the
repaired theorem.

### 1. Bright-Subspace Condition for Multi-Band Lindblad Steady-State Uniqueness (`arXiv:2505.24168v3`, Section II-B.3 lines 376–392, Section III-A Theorem 1 and Eq. (15) lines 437–443, Appendix A lines 1234–1252)

- **Source statement**: Section II-B.3 simplifies the Lindblad relaxation operator $\mathcal{L}$ by
  setting upper Rydberg decay rates $\gamma_3 = \cdots = \gamma_{N+3} = 0$. Theorem 1 (Eq. (15))
  and Appendix A present the closed-form solution $\boldsymbol{\rho}$ and its coherence entry
  $\rho_{12}$ as the steady-state solution of Eq. (10).
- **Discrepancy**: Under the simplified relaxation operator `lindbladRelaxation` ($\gamma_3 = \cdots
  = \gamma_{N+3} = 0$), for any multi-band receiver with $N \ge 2$ and any radio-frequency Rabi
  vector $\boldsymbol{\Omega} \in \mathbb{R}^N$, the $(N - 1)$-dimensional dark Rydberg subspace
  `darkRydbergSubspace Ω` $= \{v \in \mathbb{C}^N \mid \sum_{n=1}^N \Omega_n v_n = 0\}$ is
  completely decoupled from both the Hamiltonian `rydbergHamiltonian` and `lindbladRelaxation`.
  Consequently, any unit-trace positive-semidefinite density matrix supported on `darkRydbergSubspace`
  is also a steady state of Eq. (10) with vanishing probe coherence $\rho_{12} = 0$,
  so steady-state uniqueness fails for $N \ge 2$ unless dark-subspace population vanishes (or
  positive upper-level relaxation rates are retained). For $N = 1$ with $\Omega_1 \neq 0$, the dark
  subspace is trivial and uniqueness holds unconditionally.
- **Counterexample & repaired statement**: `Papers.arxiv_2505_24168.exists_darkSteadyState_counterexample`
  and `Papers.arxiv_2505_24168.exists_dualBand_darkSteadyState_counterexample`
  (`SteadyStateUniqueness.lean`) construct explicit Hermitian, positive-semidefinite, unit-trace
  steady states solving `lindbladRHS = 0` at strictly positive physical parameters with
  `ρ 0 1 = 0 ≠ steadyStateRho Ωp Ωc γ₂ Ω 0 1`. The repaired uniqueness theorem
  `Papers.arxiv_2505_24168.steadyState_unique_of_darkPopulationZero` proves uniqueness for all
  $N$ under the bright-subspace hypothesis `HasZeroDarkPopulation Ω ρ` (satisfied by
  `steadyStateRho` via `steadyStateRho_hasZeroDarkPopulation`), and
  `Papers.arxiv_2505_24168.steadyState_unique_singleBand` proves unconditional uniqueness for
  $N = 1$.

### 2. Residual Input-Scale Notation $P_{\mathrm{in}}$ vs. $I_{\mathrm{in}}$ in Section IV (`arXiv:2505.24168v3`, Eq. (30) line 642, and Section IV sensitivity-maximization equations at lines 713 and 740)

- **Source statement**: Section II-B.4 Eq. (13) (line 404) and Section III-B Eq. (17) (line 475)
  define the photodetector output current
  $I(\boldsymbol{\Omega}) = \frac{q\eta}{\hbar\omega_{\mathrm{p}}}\mathcal{P}(\boldsymbol{\Omega}) = I_{\mathrm{in}}\exp\!\bigl(-\frac{\chi_0 \sum_{n=1}^N \Omega_n^2}{\sum_{n=1}^N \Omega_n^2 + \Gamma^2}\bigr)$
  with $I_{\mathrm{in}} \triangleq \frac{q\eta P_{\mathrm{in}}}{\hbar\omega_{\mathrm{p}}}$.
  However, Section IV Eq. (30) (line 642) writes
  $I_{\mathrm{r}} = I(\boldsymbol{\Omega}_r) = P_{\mathrm{in}}\exp\!\bigl(-\frac{\chi_0\Omega_{\mathrm{eff}}^2}{\Omega_{\mathrm{eff}}^2 + \Gamma^2}\bigr)$,
  and the subsequent Section IV sensitivity-maximization and steepest-slope equations (lines 713
  and 740) similarly write $P_{\mathrm{in}}$ instead of $I_{\mathrm{in}}$.
- **Discrepancy**: Whenever the photon-to-current conversion factor
  $\frac{q\eta}{\hbar\omega_{\mathrm{p}}} \neq 1$, substituting $\boldsymbol{\Omega}_r$ into
  $I(\boldsymbol{\Omega})$ carries the scale factor $I_{\mathrm{in}}$ rather than $P_{\mathrm{in}}$,
  and $(\frac{\mathrm{d}\sqrt{I_{\mathrm{r}}}}{\mathrm{d}\Omega_{\mathrm{eff}}})^2 =
  I_{\mathrm{in}}(\frac{\mathrm{d}}{\mathrm{d}\Omega_{\mathrm{eff}}} e^{-\chi_0 \Omega_{\mathrm{eff}}^2 / (2(\Omega_{\mathrm{eff}}^2 + \Gamma^2))})^2$.
  Because $I_{\mathrm{in}}$ is a constant independent of $\Omega_{\mathrm{eff}}$ and $\alpha_n$,
  Theorem 2's optimal effective Rabi frequency and all downstream attention designs
  remain unaffected.
- **Counterexample & repaired statement**:
  `Papers.arxiv_2505_24168.exists_dcBiasCurrent_pin_vs_iin_counterexample`
  (`TransferFunction.lean`) exhibits strictly positive physical parameters (`q = η = Pin = ħ = C₀ =
  Ωp = Ωc = γ₂ = 1`, `ωp = 2`, `Ω = ![1]`) where `photocurrentFromRho ≠ probeLaserPower Pin ...`.
  In `SensitivityMax.lean`, `dcBiasCurrent_eq_dcBiasFromSumSquare`, `globalGain`,
  `normalizedGlobalGainObj`, `theorem2_optimalEffectiveRabiFreq`, and
  `normalizedGlobalGainObj_eq_deriv_sqrt_dcBias_sq` are consistently parameterized by
  `Iin = equivInputPhotocurrent q η Pin ħ ωp`.

### 3. Derivative Factor $(1 - x^2)$ vs. $(1 - x)^2$ in Appendix C (`arXiv:2505.24168v3`, Appendix C, line 1278)

- **Source statement**: For $g(x) = \frac{1}{\Gamma^6} e^{-\chi_0 x} x (1 - x)^3$, line 1278 prints
  $$\frac{\mathrm{d} g(x)}{\mathrm{d} x} = \frac{1}{\Gamma^6} e^{-\chi_0 x} (1 - x^2)\bigl(\chi_o x^2 - (\chi_0 + 4)x + 1\bigr).$$
- **Discrepancy**: Applying the product rule to $e^{-\chi_0 x} x (1 - x)^3$ factors out $(1 - x)^2$
  rather than $(1 - x^2)$ (and $\chi_o$ is a typo for $\chi_0$). Because both $(1 - x)^2 > 0$ and
  $(1 - x^2) > 0$ hold on $x \in (0, 1)$, the sign analysis, critical point $x^\star$, and
  Theorem 2 remain unaffected.
- **Counterexample & repaired statement**:
  `Papers.arxiv_2505_24168.exists_auxSensitivityG_deriv_typo_counterexample`
  (`SensitivityMax.lean`) verifies the discrepancy at $\chi_0 = 1$, $\Gamma = 1$, $x = 1/2$, while
  `hasDerivAt_auxSensitivityG` establishes the exact derivative with $(1 - x)^2$ and
  `theorem2_optimalEffectiveRabiFreq` / `theorem2_optimalRabiSumSquare` prove global unimodality
  and optimality.

### 4. Base-2 Logarithm Scaling in Appendix D KKT Equation (`arXiv:2505.24168v3`, Appendix D, line 1299)

- **Source statement**: Section V-A maximizes
  $\mathcal{C} = \sum_{n=1}^N \gamma_n \log_2\bigl(1 + \frac{\beta_n \alpha_n}{\alpha_n + \epsilon_n}\bigr)$.
  In `v3`, Section V-A's second-derivative expression (line 798) includes $\ln 2$ in the
  denominator of $\partial^2 \mathcal{C} / \partial \alpha_n^2$, whereas Appendix D's KKT
  stationarity condition (line 1299) still writes
  $\frac{\partial \mathcal{L}}{\partial \alpha_n} = \frac{\gamma_n \beta_n \epsilon_n}{((1+\beta_n)\alpha_n + \epsilon_n)(\alpha_n + \epsilon_n)} - \frac{1}{\nu} = 0$.
- **Discrepancy**: Differentiating $\log_2(u) = \ln(u) / \ln 2$ introduces a factor $1 / \ln 2$ in
  $\partial \mathcal{L} / \partial \alpha_n$ in Appendix D (line 1299). Rescaling the Lagrange
  multiplier $\mu = 1 / (\nu \ln 2)$ leaves Theorem 3's closed-form solution $\alpha_n^\star$ and
  uniqueness exact.
- **Counterexample & repaired statement**:
  `Papers.arxiv_2505_24168.exists_commKKT_log2_counterexample` (`MultiBandComm.lean`) exhibits a
  symmetric two-band simplex witness ($\gamma = (1/2, 1/2)$, $\beta = (1, 1)$, $\epsilon = (1, 1)$,
  $\alpha = (1/2, 1/2)$) proving both the strict inequality against Appendix D's KKT condition
  (line 1299) and exact agreement of `hasDerivAt_spectralEfficiency_secondCoord` with Section V-A's
  second derivative (line 798), while `theorem3_optimalCommRabiAttention` proves existence and
  uniqueness of the optimal attention allocation via `Optimization.existsUnique_rationalLogSimplexMax`.

### 5. Off-Diagonal Relaxation Factor in Eq. (11) (`arXiv:2505.24168v3`, Section II-B.3, Eq. (11), lines 358–376)

- **Source statement**: Eq. (11) (lines 358–372) writes off-diagonal entries for
  $2 \le i \neq j \le N + 3$ (1-based paper indexing) as $-\frac{\gamma_{ij}}{2}\rho_{ij}$, while
  line 376 states $\gamma_{ij} = (\gamma_i + \gamma_j)/2$.
- **Discrepancy**: Literally substituting $\gamma_{ij} = (\gamma_i + \gamma_j)/2$ into
  $-\frac{\gamma_{ij}}{2}\rho_{ij}$ yields $-\frac{\gamma_i + \gamma_j}{4}\rho_{ij}$ (for instance,
  $-\frac{\gamma_2}{4}\rho_{23}$ when $\gamma_3 = \cdots = \gamma_{N+3} = 0$), which differs by a
  factor of $2$ from both physical Lindblad off-diagonal dephasing and the paper's simplified
  operator (`manuscript_arxiv.tex:378-390`, which prints $-\frac{\gamma_2}{2}\rho_{23}$).
- **Counterexample & repaired statement**:
  `Papers.arxiv_2505_24168.exists_fullLindbladRelaxation_half_factor_counterexample` (`Defs.lean`)
  verifies this factor-of-2 discrepancy on a Hermitian, positive-semidefinite, unit-trace density
  matrix `ρ = vecMulVec (fun _ ↦ 1 / 2) (star ...)` with strictly positive decay rates (`N = 1`,
  `γ₂ = 4`, `γTail = ![2, 1]`) at `(1, 2)` (both for `γTail = ![2, 1]` and at `γTail = 0`), while
  `fullLindbladRelaxation` uses the standard `-((γ_i + γ_j) / 2) * ρ_{ij}` rate so
  `lindbladRelaxation_eq_full_zeroTail` holds exactly.
