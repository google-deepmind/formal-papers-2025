# Nonequispaced Fast Fourier Transforms for Bandlimited Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nonequispaced fast Fourier transforms for bandlimited functions*
- **Author(s)**: Melanie Kircheis, Daniel Potts
- **Copyright**: Copyright © 2025 Melanie Kircheis, Daniel Potts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07155 (`arXiv:2502.07155v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems in Melanie Kircheis and Daniel Potts, *"Nonequispaced fast Fourier transforms for bandlimited functions"* (`arXiv:2502.07155`, 2025).

- **Namespace**: Every declaration is scoped inside `namespace Papers.arxiv_2502_07155` and re-exported by `Papers/arxiv_2502_07155.lean`.
- **Canonical carriers**: Multivariate Euclidean space $\mathbb{R}^d$ is modeled on `EuclideanSpace ℝ (Fin d)`, the unit $d$-torus $\mathbb{T}^d$ on `UnitAddTorus (Fin d)`, the continuous Fourier transform $\mathcal{F}$ / $\mathcal{F}^{-1}$ on Mathlib's `𝓕` / `𝓕⁻`, Paley–Wiener spaces on `MeasureTheory.Lp.IsPaleyWienerOn`, and Bessel functions on `Real.besselI`.

## Section-to-Module Map

| Paper Section (`doc.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1 & Section 3 window setup | [`WindowFunctions.lean`](Papers/arxiv_2502_07155/WindowFunctions.lean) | Normalized $\mathrm{sinc}$ identities (`sinc_pi_mul_int`, `mvSinc`), window class $\Phi_{m,L}$ (`IsWindowFunction`), $\sinh$-type window (`sinhWindow`), continuous Kaiser–Bessel window (`cKBWindow`), regularized $\mathrm{sinc}$ kernel $\psi(\boldsymbol{x}) = \mathrm{sinc}(L\pi\boldsymbol{x})\,\varphi(\boldsymbol{x})$ (`regSinc`), and strict positivity $\hat{\psi}(\boldsymbol{v}) > 0$ on $[-L/2, L/2]^d$ (`regSincFourier_re_pos`, `regSincFourier_ne_zero`). |
| Section 2 | [`ClassicalNFFT.lean`](Papers/arxiv_2502_07155/ClassicalNFFT.lean) | Frequency index cubes $\mathcal{I}_{\boldsymbol{M}}$ (`freqIndexSet`), $\mathbb{Z}^d$-coset decomposition (`freqCosetEquiv`), non-periodic and periodic localized index sets (`nonperiodicIndexSet`, `periodicIndexSet`), trigonometric polynomial evaluation $\boldsymbol{f} = \boldsymbol{A}\hat{\boldsymbol{f}}$ (`trigPolyEval_eq_mulVec`), and the classical NFFT factorization $\boldsymbol{f} \approx \boldsymbol{B}\boldsymbol{F}\boldsymbol{D}\hat{\boldsymbol{f}}$ (`nfftStep1`, `nfftStep2`, `nfftStep3`, `nfftMatrixBFD_apply_sum_freqIndexSet`). |
| Section 3 | [`BandlimitedSampling.lean`](Papers/arxiv_2502_07155/BandlimitedSampling.lean) | Paley–Wiener space $\mathcal{B}_{M/2}(\mathbb{R}^d)$ (`IsBandlimited`, `bandlimitedSubmodule`), $C^\infty$ smoothness and $C_0$ decay, classical Whittaker–Kotelnikov–Shannon sampling expansion on $[-1/2, 1/2]^d$ (`hasSum_shannonSampling`, `shannonSampling_tsum_eq`, `tendstoUniformly_shannonSampling`), and regularized Shannon sampling $R_{\varphi,m} f$ (`regShannonApprox`, `regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube`). |
| Section 3 & Section 4 spectral identities | [`SampleFourierSeries.lean`](Papers/arxiv_2502_07155/SampleFourierSeries.lean) | $\ell_1(\mathbb{Z}^d)$ sample summability (`summable_norm_samples_of_integrable`), periodic sample Fourier series $\hat{\nu}(\boldsymbol{v})$ (`sampleSeries`), aliasing Poisson-type decomposition (`sampleSeries_aliasing_decomp`), $L_2$ and pointwise recovery $\hat{f}(\boldsymbol{v}) = L^{-d}\hat{\nu}(\boldsymbol{v})$ on $[-M/2, M/2]^d$ (`fourier_toLp_ae_eq_sampleSeries`, `fourier_eq_inv_pow_mul_sampleSeries`), and Fubini–Tonelli spectral factorization $\widehat{R_{\varphi,m} f}(\boldsymbol{v}) = \hat{\nu}(\boldsymbol{v})\,\hat{\psi}(\boldsymbol{v})$ (`fourier_regShannonApprox_eq`). |
| Section 4 | [`BandlimitedNFFT.lean`](Papers/arxiv_2502_07155/BandlimitedNFFT.lean) | Truncated sample Fourier series $\hat{\nu}_{\mathrm{trunc}}$ (`truncSampleSeries`), discrete Fourier orthogonality and inverse DFT recovery (`invDFT_truncSampleSeries_eq`), the three-step bandlimited NFFT algorithm (`bandlimitedNFFTStep1`, `bandlimitedNFFTStep2`, `bandlimitedNFFTStep3`, `bandlimitedNFFTApprox`), row-sparsity bound $(2m + 1)^d$ (`card_filter_bandlimitedMatrixPsi_ne_zero_le`), and sparse matrix factorization $\boldsymbol{f} = \boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}\hat{\boldsymbol{f}}$ (`bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube`). |
| Section 5 | [`ComparisonExamples.lean`](Papers/arxiv_2502_07155/ComparisonExamples.lean) | Equispaced quadrature approximation (`quadratureInvFourier_eq_trigPolyEval`), classical vs. bandlimited exponential approximation kernels (`nfftExpApprox`, `bandlimitedExpApprox`), bandlimitedness of the modulated kernel $g_{\boldsymbol{k}}(\boldsymbol{x}) = \hat{\psi}(\boldsymbol{x})\,e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{x}\rangle}$ (`isBandlimited_modulatedRegSincFourier`), maximum error metrics (`maxExpApproxError`, `comparisonFreqPoint`, `maxNodeApproxError`), Example 5.1 ($f(x) = \mathrm{sinc}^2(\frac{M}{2}\pi x)$, triangular spectrum $\hat{f}$, and scaled Chebyshev nodes), and joint intended-domain non-vacuity certificates (`joint_nonvacuity_example5_1`, `joint_nonvacuity_multivariate`). |
