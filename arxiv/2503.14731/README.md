# Active Leakage Cancellation in Single Qubit Gates (`arXiv:2503.14731`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in *Active Leakage Cancellation in Single Qubit Gates* by Ben Chiaro and Yaxing Zhang (`arXiv:2503.14731v2`).

## Source & Attribution

- **Title**: *Active Leakage Cancellation in Single Qubit Gates*
- **Author(s)**: Ben Chiaro, Yaxing Zhang
- **Copyright**: Copyright © 2025 Ben Chiaro, Yaxing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14731 (`arXiv:2503.14731v2`); DOI: https://doi.org/10.1103/4kz9-w97h
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All analytical models, pulse-spectrum identities, perturbative leakage-cancellation derivations, and Ramsey Error Filter (REF) calibration theorems in Sections 2–3, Appendices A–B, and Supplemental Material §1 of `arXiv:2503.14731v2` are formalized in `namespace Papers.arxiv_2503_14731` (under `Papers/arxiv_2503_14731/`) and verified without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental superconducting-qubit measurements and numerical simulations (Section 4 and Supplemental Material §§2–4) are outside the scope of this formalization.

## Module Structure

| Module | Source sections | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2503_14731.Defs` | Sec. 2 (Eqs. (1)–(4)) | Truncated bosonic operators, RWA Hamiltonian, DRAG & ALC drive envelopes, raised-cosine pulse, ideal SU(2) Bloch rotation |
| `Papers.arxiv_2503_14731.Hamiltonian` | Sec. 2 & App. A (Eq. (A1) → Eq. (1)) | Bare transmon spectrum (`η = f₁₀ - f₂₁`), lab-frame Hamiltonian, rotating-frame unitary transformation, exact RWA + counter-rotating decomposition, Schrödinger equation covariance |
| `Papers.arxiv_2503_14731.PulseSpectra` | Sec. 2 (Eqs. (2)–(6)) | Global `C¹` regularity, symmetry, positivity, compact support, and area normalization of the raised-cosine pulse; exact Fourier spectra and spectral notches of `Ω_main` and `Ω_alc` |
| `Papers.arxiv_2503_14731.LeakageCancellation` | App. B, Part 1 (Eqs. (B1)–(B10)) | Qutrit `|2⟩`-level Schrödinger equation, DRAG integration by parts, ideal two-level Bloch dynamics, `(|1⟩ ± |0⟩)/√2` basis reduction, symmetry-forced phase condition, and equivalence with the real cancellation equations |
| `Papers.arxiv_2503_14731.PerturbativeSolutions` | App. B, Part 2 (Eqs. (B11)–(B12)) | Exact amplitude & ratio equations, quantitative `O(ε²)` and `O(|ε|³)` remainder bounds, exact first-order derivative at `ε = η + δ_alc = 0`, linearized detuning solution, and unconditional non-degenerate witness on `raisedCosine` |
| `Papers.arxiv_2503_14731.RamseyFilter` | Sec. 3 & Supp. Mat. §1 (Eqs. (S1)–(S6)) | SU(2) 4-pulse π-phase shift, REF leakage-amplitude sum, constructive interference characterization `η t_cyc = k + 1/2`, Type-A/Type-B peak populations, peak-asymmetry criterion, average-peak optimality, and failure of single-peak minimization |

## Main Results

| Source reference | Lean declaration (`Papers.arxiv_2503_14731`) | Description |
| :--- | :--- | :--- |
| Sec. 2, Eq. (1) | `rwaHamiltonian`, `rwaHamiltonian_isHermitian`, `rwaHamiltonian_mulVec_two` | Driven Kerr-oscillator RWA Hamiltonian, Hermiticity, and qutrit `|2⟩` action |
| Sec. 2 & App. A, Eq. (A1) → Eq. (1) | `transmonEnergy_anharmonicity`, `labDrive_eq_envelope_real_part`, `lab_to_rotating_frame_decomposition`, `schrodinger_rotating_frame` | Transmon anharmonicity `η = f₁₀ - f₂₁` and exact lab-to-rotating frame transformation |
| Sec. 2, Eq. (3) | `raisedCosine`, `hasDerivAt_raisedCosine`, `contDiff_one_raisedCosine`, `raisedCosine_even`, `integral_raisedCosine` | Global `C¹` regularity, symmetry, boundary vanishing, and normalization of the raised-cosine envelope |
| Sec. 2, Eqs. (2), (4), (5)–(6) | `fourier_mainDrive`, `fourier_mainDrive_notch`, `fourier_alcDrive`, `fourier_alcDrive_notch`, `alcDrive_add_pi` | Exact Fourier spectra and spectral notches at `f = -η` (DRAG) and `f = δ_alc` (ALC) |
| App. B, Eq. (B1) | `qutrit_leakage_integral_eq`, `qutrit_leakage_ibp`, `qutrit_leakage_drag_alc_eq` | Exact `|2⟩`-level Schrödinger integration and DRAG integration by parts |
| App. B, Eqs. (B2)–(B4) | `blochAngle_eq_pi_div_four_add_centered`, `abs_centeredBlochAngle_le_pi_div_four`, `idealBlochUnitary_mulVec_zero`, `idealBlochUnitary_mulVec_one`, `hasDerivAt_idealC1`, `idealC1_plus_basis`, `idealC1_minus_basis` | Centered Bloch angle `θ̃(t)`, ideal SU(2) `X_{π/2}` dynamics, and `(|1⟩ ± |0⟩)/√2` eigenbasis evolution |
| App. B, Eqs. (B5)–(B6) | `idealLeakageAmp_forall_eq_zero_iff_conditions`, `alc_phase_sin_eq_zero` | Complex leakage-cancellation conditions and symmetry-forced phase constraint `sin φ_alc = 0` |
| App. B, Eqs. (B7)–(B10) | `leakage_cancellation_half_interval_iff`, `leakage_cancellation_conditions_iff` | Exact equivalence of simultaneous state-independent leakage cancellation with the two real integral equations |
| App. B, Eqs. (B11)–(B12) | `alc_amplitude_exact_of_condition_1`, `alc_amplitude_approx_iff`, `alc_ratio_eq_of_conditions`, `alcCosIntegral_sub_zero_abs_le`, `alcSinIntegral_sub_linear_abs_le`, `hasDerivAt_alcRatio_zero`, `alc_detuning_linearized_iff`, `raisedCosine_alc_nonvacuity` | Closed-form perturbative ALC amplitude and detuning formulas, quantitative remainder bounds, exact derivative at `ε = 0`, and non-degenerate raised-cosine witness |
| Sec. 3 & Supp. Mat. §1, Eqs. (S1)–(S6) | `idealBlochUnitary_pi_div_two_pow_four`, `refCycleAmp_eq_sum`, `norm_refCycleAmp_le`, `norm_refCycleAmp_eq_mul_iff`, `ref_typeA_peak_population`, `ref_typeB_peak_population`, `refPeakAHeight_eq_refPeakBHeight_iff`, `refPeak_average`, `refPeak_average_eq_zero_iff`, `single_peak_A_zero_enhances_B`, `single_peak_B_zero_enhances_A` | Four-pulse SU(2) phase flip, constructive interference condition `η t_cyc = k + 1/2`, Type-A/Type-B peak populations, asymmetry criterion, average-peak optimality, and single-peak failure |

## Conventions

- **Fourier transform**: Uses Mathlib's `FourierTransform.fourier` (`𝓕 f ξ = ∫ t, exp(-i 2π t ξ) • f t`), matching the `e^{-i 2π f t}` convention of Eqs. (5)–(6) directly without rescaling.
- **Pulse-area normalization**: In Appendix B (following Eq. (B4)), the phrase "the area of `F(t)` under the pulse is equal to one" denotes the dimensionless normalized area `(1 / t_gate) ∫_{-t_gate/2}^{t_gate/2} F(t) dt = 1`, i.e., `∫_{-t_gate/2}^{t_gate/2} F(t) dt = t_gate`, matching Eq. (3) (`F(t) = 1 - cos(2π(t + t_gate/2)/t_gate)`), Eqs. (B3)–(B4), and the `A_main ≈ 1 / (4 t_gate)` relation in Appendix B.
- **ALC phase convention**: Under pulse evenness, reality of Eq. (B5) yields `sin φ_alc = 0`, i.e., `φ_alc ∈ π ℤ` (`alc_phase_sin_eq_zero`). By `alcDrive_add_pi`, shifting `φ_alc ↦ φ_alc + π` is identical to negating the signed amplitude `A_alc ↦ -A_alc`, so fixing `φ_alc = 0` is without loss of generality.

## Upstream Libraries Reused

- **Mathlib**: `FourierTransform.fourier` (`Mathlib.Analysis.Fourier.FourierTransform`), `Real.fourier_deriv` (`Mathlib.Analysis.Fourier.FourierTransformDeriv`), `NormedSpace.exp` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), `Matrix.unitaryGroup` / `Matrix.specialUnitaryGroup` (`Mathlib.LinearAlgebra.UnitaryGroup`), and interval integration / FTC (`Mathlib.MeasureTheory.Integral.IntervalIntegral.*`).
- **TauCeti**: `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`) for the Pauli `σ_x` operator in `pauliX`.
