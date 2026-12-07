# Pandey-Upadhyay's Wavelet Transform and Microlocal Sobolev Singularities of Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Akira Lee and Shinya Moritoh**, *"Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions"* (`arXiv:2502.14832v1`, 2025).

## Source & Attribution

- **Title**: *Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions*
- **Author(s)**: Akira Lee, Shinya Moritoh
- **Copyright**: Copyright © 2025 Akira Lee, Shinya Moritoh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14832 (`arXiv:2502.14832v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate identity, local-property and Calderón-synthesis step, and both directions of Theorem 1 in `CA_Lee_Moritoh.tex` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms and zero open-conjecture hypotheses:

- **Canonical carriers**: Functions belong to `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))`, wavelets belong to the Schwartz space `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, smooth spatial cutoffs belong to `𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)`, open frequency cones use `Distribution.IsOpenCone` on `Opens (EuclideanSpace ℝ (Fin n))`, and Hörmander's microlocal Sobolev regularity is stated directly on `TauCeti`'s distributional `Distribution.IsMicrolocallySobolevAt` (`Distribution.ofFun (⊤ : Opens _) f volume ⊤`, bridged via `PaperLib.Analysis.Sobolev.Microlocal.Regularity`).
- **Section 1**: Pandey–Upadhyay's coordinatewise-dilated continuous wavelet transform $W_\psi f(x, \xi)$ (`{n : ℕ}`), admissibility constant $C_\psi \in (0, \infty)$ for nontrivial Schwartz wavelets supported in $[1/2, 2]^n$ in angular frequency, spatial Fourier formula $(W_\psi f(\cdot, \xi))^\wedge(\tau) = \hat{f}(\tau)\overline{\hat{\psi}(\xi_1^{-1}\tau_1, \dots, \xi_n^{-1}\tau_n)}$ and rectangular support localization, phase-space Plancherel identity, pointwise a.e. $L^2$ wavelet inversion (`waveletInversion_ae`, proved under the hypothesis that `unnormalizedFourierLp _ ℂ f` is integrable, alongside unconditional `L²(ℝⁿ)` frequency-side Calderón reconstruction `calderonSynth_waveletTransform` matching Eq. (1) for all `{n : ℕ}`), and existence of non-degenerate admissible Schwartz wavelets in every dimension $n \ge 1$.
- **Section 2**: Pandey–Upadhyay's wavelet microlocal Sobolev regularity (Definition 2, `MemWaveletMicrolocalSobolevAt`), planar conical neighborhood $\Gamma_\psi(\xi^0)$ (Eq. (4), `waveletCone`), local rapid decay outside the support of $f$, frequency-side Calderón $L^2$ synthesis (`calderonSynth`, Theorem 1(b)), off-ball rapid frequency decay, **Theorem 1(a)** (`memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone`), **Theorem 1(b)** (`isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone`), combined **Theorem 1** (`waveletCone_comparison`, stated as in the paper for $n = 2$, $\xi_0 \in (\mathbb{R}_{>0})^2$, and $s \ge 0$), and intended-domain Schwartz and $[0, 1]^2$ corner-singularity sharpness witnesses (`Distribution.not_isMicrolocallySobolevAt_ofFun_indicator_box`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`CA_Lee_Moritoh.tex:155–209`) | `Papers/arxiv-2502.14832/WaveletTransform.lean` | `waveletCube`, `waveletFrequencyBox`, `waveletTransform`, `admissibilityConst`, `IsBoxSupportedWavelet`, `IsBoxSupportedWavelet.admissibilityConst_pos`, `angularFourierEuclidean_waveletTransform`, `angularFourierEuclidean_waveletTransform_eq_zero_of_not_mem`, `unnormalizedFourierLp_waveletTransform_ae`, `exists_admissible_wavelet` |
| Section 1 (`CA_Lee_Moritoh.tex:173–193`, Eq. (1)) | `Papers/arxiv-2502.14832/WaveletInversion.lean` | `integrableOn_coordDiv_angularFourierEuclidean_wavelet`, `integral_coordDiv_angularFourierEuclidean_wavelet`, `integral_norm_sq_waveletTransform`, `waveletInversion_ae`, `continuousOn_waveletTransform` |
| Section 2 (`CA_Lee_Moritoh.tex:250–275, 304–327, 356–365`, Definition 2, Eq. (4)) | `Papers/arxiv-2502.14832/WaveletCone.lean` | `MemWaveletMicrolocalSobolevAt`, `waveletCone`, `innerWaveletCone`, `waveletConeOpens`, `innerWaveletConeOpens`, `isOpenCone_waveletCone`, `isOpenCone_innerWaveletCone`, `mem_waveletCone_of_mem_innerWaveletCone_of_mem_box`, `not_mem_waveletFrequencyBox_of_not_mem_waveletCone`, `integrableOn_waveletTransform_of_ae_zero_ball` |
| Section 2 (`CA_Lee_Moritoh.tex:388–415`) | `Papers/arxiv-2502.14832/CalderonSlice.lean` | `IsCalderonIntegrable`, `isCalderonIntegrable_waveletTransform`, `calderonSliceLp`, `calderonSliceFourier`, `measurable_calderonSliceFourier`, `calderonSliceFourier_ae_eq` |
| Section 2 (`CA_Lee_Moritoh.tex:384–473`, Theorem 1(b)) | `Papers/arxiv-2502.14832/CalderonSynthesis.lean` | `calderonFreq`, `calderonSynth`, `calderonSynth_add`, `calderonSynth_waveletTransform`, `integrable_weighted_unnormalizedFourierLp_calderonSynth`, `unnormalizedFourierLp_calderonSynth_ae_zero_of_compl` |
| Section 2 (`CA_Lee_Moritoh.tex:384–387`) | `Papers/arxiv-2502.14832/CalderonOffBall.lean` | `exists_coord_abs_ge_on_waveletCone`, `integrable_weighted_angularFourierEuclidean_mul_calderonSynth_off_ball` |
| Section 2 (`CA_Lee_Moritoh.tex:278–301, 329–474`) | `Papers/arxiv-2502.14832/MicrolocalSobolev.lean` | `memWaveletMicrolocalSobolevAt_of_angularFourierEuclidean_cone`, `isMicrolocallySobolevAt_ofFun_of_waveletTransform_cone`, `waveletCone_comparison`, `schwartz_memWaveletMicrolocalSobolevAt`, `not_integrableOn_waveletTransform_indicator_box` |
| Shared microlocal Sobolev background | `PaperLib/Analysis/Sobolev/Microlocal/{AngularFourier,Regularity,CornerSharpness}.lean` | `MeasureTheory.unnormalizedFourier`, `MeasureTheory.unnormalizedFourierLp`, `MeasureTheory.angularFourierEuclidean`, `Distribution.IsOpenCone`, `Distribution.isMicrolocallySobolevAt_ofFun_iff_angularFourierEuclidean`, `Distribution.not_isMicrolocallySobolevAt_ofFun_indicator_box` |
