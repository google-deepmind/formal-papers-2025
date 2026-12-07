# Formalization of `arXiv:2504.21234v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical discrepancies identified in the source preprint (`arXiv:2504.21234v2`) during Lean 4 formalization under standard Lean axioms. For each item, the Lean development proves both the corrected statement and a compiling counterexample demonstrating that the literal printed expression fails under the paper's standing assumptions.

### 1. Steady-state coherence $\rho_{12}$ and upper-level decay assumptions (Section II-B, eq. (6))

- **Location**: Section II-B, eq. (6), together with the Lindblad master equation (eq. (4)) and the unnumbered relaxation superoperator $\mathcal{L}$ immediately following eq. (5).
- **Printed claim**: Solving the four-level Lindblad equation (eq. (4)) with the relaxation superoperator $\mathcal{L}$ (including arbitrary nonzero decay rates $\gamma_3, \gamma_4$) is stated in eq. (6) to yield
  $$\rho_{12} = \frac{A_1 \Omega_{\rm RF}^2 \Delta_{\rm RF}^2 + j B_1 \Omega_{\rm RF}^4}{C_1 \Omega_{\rm RF}^4 + C_2 \Omega_{\rm RF}^2 + C_3 \Delta_{\rm RF}^2}.$$
- **Note**:
  1. Under the lossless-Rydberg regime $\gamma_3 = \gamma_4 = 0$, the exact unique trace-1 steady-state coherence of `lindbladRHS` carries $\Delta_{\rm RF}$ rather than $\Delta_{\rm RF}^2$ in the real part, while the imaginary part matches eq. (6).
  2. When $\gamma_3 > 0$ or $\gamma_4 > 0$, even the imaginary part $\Im(\rho_{12})$ differs from `B₁ * Ω_RF^4 / (C₁ * Ω_RF^4 + C₂ * Ω_RF^2 + C₃ * Δ_RF^2)`.
- **Adjusted formulation & Lean verification**:
  - Corrected exact formula (`γ₃ = γ₄ = 0`): `steadyStateDensity_0_1` and `steadyStateDensity_0_1_im` in [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean), proved to satisfy `IsDensityMatrix` and `lindbladRHS p ρ = 0` (`isDensityMatrix_steadyStateDensity`, `lindbladRHS_steadyStateDensity`).
  - Counterexamples and uniqueness: `erratum_rho12_discrepancy` (`Defs.lean`, at `(Ω_p, Ω_c, Ω_RF, Δ_RF, γ_2, γ_3, γ_4) = (1, 1, 1, 2, 1, 0, 0)`, giving `4/71 ≠ 8/71`); `lindbladRHS_unique_at_erratum_witness` and `erratum_rho12_unique_steadyState_discrepancy` (`SignalModel.lean`, proving no trace-1 steady state satisfies eq. (6)); `erratum_rho12_nonzero_gamma3_gamma4` and `exists_steadyState_nonzero_gamma3_gamma4` (`SignalModel.lean`, at `(1, 1, 1, 0, 1, 1, 1)`, where the unique trace-1 density-matrix steady state has $\Im(\rho_{12}) = 2/7 \ne 1/7$).

### 2. Self-heterodyne phase offset $\varphi$ (Section III-A, eq. (28))

- **Location**: Section III-A, eq. (28) and the immediately following definition of $\varphi$.
- **Printed claim**: Expanding $\vartheta_{\rm ss}(t; \tau, \tau') = \vartheta_{\rm s}(t - \tau) - \vartheta_{\rm s}(t - \tau') = -\omega t - \varphi$ for $\vartheta_{\rm s}(t) = \frac{1}{2}\alpha t^2 + \omega_0 t$ and $\omega = (\tau - \tau')\alpha$, the preprint prints $\varphi = \frac{1}{2}(\tau - \tau')(\omega_0 - \tau - \tau')\alpha$.
- **Note**: Expanding the quadratic phase difference gives constant term $-\frac{1}{2}\alpha\tau^2 + \omega_0 \tau + \frac{1}{2}\alpha\tau'^2 - \omega_0\tau' = -(\tau - \tau')(\omega_0 - \frac{1}{2}(\tau + \tau')\alpha)$, so the printed factor mis-distributes $\alpha$ onto $\omega_0$.
- **Adjusted formulation & Lean verification**:
  - Corrected formula: `selfHetPhaseOffset` (`(τ - τ') * (s.omega0 - (1 / 2) * (τ + τ') * s.alpha)`) and `selfHetPhaseDiff_eq` in [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean).
  - Counterexample: `erratum_selfHetPhaseOffset_discrepancy` in [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean) at `α = 1`, `ω₀ = 10`, `τ = 3`, `τ' = 1`, `t = 0`.

### 3. Double-angle sign in the coarse NLS denominator (Section IV-B, coarse NLS denominator expansion)

- **Location**: Section IV-B, double-angle expansion of the coarse NLS denominator integral.
- **Printed claim**: The trigonometric identity $\cos^2(\theta) = \frac{1}{2} + \frac{1}{2}\cos(2\theta)$ is printed with a minus sign in the double-angle integral: $\int_0^T |\varrho(t)\cos(\hat{\omega}t + \hat{\varphi})|^2\,\mathrm{d}t = \frac{1}{2}\int_0^T |\varrho(t)|^2\,\mathrm{d}t - \frac{1}{2}\int_0^T |\varrho(t)|^2\cos(2\hat{\omega}t + 2\hat{\varphi})\,\mathrm{d}t$.
- **Note**: The exact trigonometric identity has a `+` sign before the oscillatory integral (equivalently, `-` corresponds to $\sin^2$ rather than $\cos^2$). Note that the asymptotic limit `(1/2) ∫₀^T ϱ(t)^2 dt` as $|\hat{\omega}| \to \infty$ (`tendsto_compressedDenom`) remains valid since the oscillatory term vanishes by the Riemann–Lebesgue lemma.
- **Adjusted formulation & Lean verification**:
  - Corrected identity: `integral_sq_mul_cos_sq` in [`Algorithm.lean`](Papers/arxiv_2504_21234/Algorithm.lean).
  - Counterexample: `erratum_coarseCosSq_sign_discrepancy` in [`Algorithm.lean`](Papers/arxiv_2504_21234/Algorithm.lean) (`ϱ ≡ 1`, `T = π/4`, `ω = 1`, `φ = 0`, where the integral is `π/8 + 1/4 ≠ π/8 - 1/4`).

### 4. Sign in the Newton refinement update (Section IV-B, Newton refinement update)

- **Location**: Section IV-B, Newton refinement update equation.
- **Printed claim**: To update $(\hat{\omega}^{(i)}, \hat{\varphi}^{(i)})$ toward a local maximum of $Q(\hat{\omega}, \hat{\varphi})$, the Newton refinement update writes $\mathbf{p}^{(i)} = \mathbf{p}^{(i-1)} + (\nabla^2 Q)^{-1}\nabla Q$.
- **Note**: Second-order Newton root-finding for $\nabla Q(\mathbf{p}) = 0$ is $\mathbf{p}^{(i)} = \mathbf{p}^{(i-1)} - (\nabla^2 Q)^{-1}\nabla Q$. Near a strict local maximum where $\nabla^2 Q$ is negative definite, adding $+(\nabla^2 Q)^{-1}\nabla Q$ steps away from the maximizer and decreases the objective.
- **Adjusted formulation & Lean verification**:
  - Corrected step: `newtonRefinementStep` (`p - H⁻¹ *ᵥ ∇Q`) and `newtonStep_concave_quadratic_exact` in [`Algorithm.lean`](Papers/arxiv_2504_21234/Algorithm.lean), proving exact convergence in one step for `-` on any strictly concave quadratic `c₀ - (1/2) qᵀ A q` (`A.PosDef`) and strict decrease `f(p + H⁻¹ ∇f(p)) < f(p)` for the printed `+` step when `p ≠ 0`.

### 5. Missing load impedance $R_T$ in $\mathrm{SNR}_{\rm itn}$ (Section V-A, ITN-limited SNR expression)

- **Location**: Section V-A, ITN-limited SNR expression, relative to the self-heterodyne noise spectral density (Section III-A, eq. (31)) and the total SNR harmonic-sum identity (Section V-A).
- **Printed claim**: Using $\sigma_{\rm itn}^2(t) = q R_T \Pi(\Omega_r(t), \Delta_r(t))$ from eq. (31), the second equality in the ITN-limited SNR expression writes $\frac{\mu_{34}^2 \Upsilon^2(\Omega_r(t), \Delta_r(t)) T}{q \hbar^2 \Pi(\Omega_r(t), \Delta_r(t))} |E_s(t)|^2$, omitting $R_T$.
- **Note**: Substituting $\sigma_{\rm itn}^2 = q R_T \Pi$ into the defining ratio retains $R_T$ in the denominator; dropping $R_T$ breaks the total SNR harmonic-sum identity in Section V-A whenever $R_T \ne 1$ (e.g., $R_T = 2\,\mathrm{k}\Omega$ in Table I).
- **Adjusted formulation & Lean verification**:
  - Corrected definition & harmonic-sum proof: `itnSNR` and `snr_eq_harmonic_sum` in [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean), and sensitivity identity `itnSNR_eq_const_mul_kappaSensitivity_sq` in [`Sensitivity.lean`](Papers/arxiv_2504_21234/Sensitivity.lean).
  - Counterexample: `erratum_itnSNR_loadImpedance_discrepancy` in [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean) at `R_T = 2`.

## Source & Attribution

- **Title**: *Realizing Quantum Wireless Sensing Without Extra Reference Sources: Architecture, Algorithm, and Sensitivity Maximization*
- **Author(s)**: Mingyao Cui, Qunsong Zeng, Zhanwei Wang, Kaibin Huang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.21234 (`arXiv:2504.21234v2`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, derivations, propositions, theorems, remarks, algorithmic steps, and optimization formulations in `arXiv:2504.21234v2` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s. Five typographical/mathematical discrepancies verified in the source preprint are documented with compiling counterexamples and exact amended statements in `## Formalization Notes`. Numerical Monte Carlo and simulation curves in Section VI are empirical validations outside the formal theorem inventory; the physical system parameters of Table I are instantiated in `end_to_end_selfHet_synthesis` to verify joint satisfiability of all hypotheses.

## Module Structure

| Module | Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_21234.lean` | Top-level umbrella | Re-exports all paper modules |
| [`Defs.lean`](Papers/arxiv_2504_21234/Defs.lean) | Sections II, III-A, V-A | `RydbergFourLevel`, `lindbladRHS`, `steadyStateDensity`, `isDensityMatrix_steadyStateDensity`, `lindbladRHS_steadyStateDensity`, `piReadout`, `upsilonGain`, `hasDerivAt_piReadout`, `LfmLink`, `selfHetPhaseDiff_eq`, `selfHetInstDetuning_eq`, `totalNoiseSpectralDensity`, `normalizedGain`, `snr_eq_harmonic_sum`, `PdsIterate` |
| [`SignalModel.lean`](Papers/arxiv_2504_21234/SignalModel.lean) | Sections II, III, IV | `fourLevelHamiltonian`, `lindblad_eq_lindbladRHS`, `tiaOutputVoltage_eq_piReadout`, `etnVacuumFieldSq_pos`, `norm_add_mul_exp_I_mul`, `hasDerivAt_piReadout_superposition`, `hasDerivAt_piReadout_fieldLinearization`, `example1_unambiguous_range_iff`, `heterodyne_instBandwidth_le_half`, `selfHet_instBandwidth_lt_half`, `singleTargetLinearizedVoltage_normalized_eq`, `lindbladRHS_unique_at_erratum_witness`, `erratum_rho12_nonzero_gamma3_gamma4`, `exists_steadyState_nonzero_gamma3_gamma4`, `integral_mul_cos_sq_pos`, `hasDerivAt_nlsObjective_h`, `hasDerivAt_coarseObjectiveP2_phi`, `hasDerivAt_selfHetSignal_params` |
| [`Algorithm.lean`](Papers/arxiv_2504_21234/Algorithm.lean) | Section IV & Appendix A | `nlsObjective_quadratic_min`, `integral_sq_mul_cos_sq`, `tendsto_integral_mul_cos_cocompact`, `tendsto_compressedDenom`, `iSup_coarseObjectiveP2_eq_coarseSpectrumObj`, `coarseObjectiveP2_arctan_attains`, `newtonRefinementStep`, `newtonStep_concave_quadratic_exact`, `multiTargetReadoutVoltage_normalized_eq`, `selfHetFIM`, `posDef_selfHetFIM`, `tendsto_selfHetFIM`, `proposition1_crlb_tau`, `cramerRao_tau_selfHet_of_continuous`, `exists_selfHet_cramerRao_equality_fin4` |
| [`Sensitivity.lean`](Papers/arxiv_2504_21234/Sensitivity.lean) | Section V & Appendices B–D | `kappaSensitivity_eq`, `itnSNR_eq_const_mul_kappaSensitivity_sq`, `xiKernel_strictMonoOn`, `xiKernel_strictAntiOn`, `zetaKernel_strictMonoOn`, `zetaKernel_strictAntiOn`, `theorem1`, `theorem2`, `itnOptPower_continuous`, `practicalPowerFeasible_convex`, `practicalPowerFeasible_isCompact`, `exists_isMaxOn_avgSquaredGain`, `pdsUpdateStep_upsilon_eq`, `pdsUpdateStep_nu_eq` |
| [`Main.lean`](Papers/arxiv_2504_21234/Main.lean) | Section V Remarks 2–3, Appendix D, Section VI | `etnSNR_eq_linear_power`, `etnSNR_strictMonoOn_power`, `kappaSensitivity_pos_of_pos`, `tendsto_kappaSensitivity_atTop`, `itnSNR_zero_power`, `itnSNR_pos_of_pos`, `tendsto_itnSNR_atTop`, `not_monotoneOn_itnSNR_power`, `itnOptPower_of_gt`, `pdsAvgPenalty_subgrad`, `pdsNonnegPenalty_subgrad`, `hasDerivAt_pdsAugmentedLagrangian_power_coord`, `pdsUpdateStep_power_eq`, `pdsSampleIterate_updates`, `end_to_end_selfHet_synthesis` |

## Build & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2504_21234
```
