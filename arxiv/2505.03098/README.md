# USF Spectral Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **`arXiv:2505.03098v1`** by Ruiming Guo and Ayush Bhandari.

## Formalization Notes

### 1. Remainder order in the third cofactor entry of Equation (16) (`main_arxiv.tex:656`)

- **Location:** `main_arxiv.tex:656` (`arXiv:2505.03098v1`, Section III, Proof Box 4 of Theorem 1, Equation (16)).
- **Original statement:** The third component of `\mathrm{adj}(\mathbf{R}(N))` is written as
  $$\gamma^{-2} a_1^2 T^2 N^4 / 3 + o(N^3).$$
- **Issue:** Under the standing hypotheses of Theorem 1 (and in fact for every nonzero `a₁`, `T` and every frequency satisfying `1 / 2 < |sin(ω₁ T)|`, including the Section IV parameters `a₁ = 1`, `ω₁ T = 63 / 100 ∈ ℚ`, `φ₁ = 0 ∈ ℚ`, `T = 1`), the remainder `[\mathrm{adj}(\mathbf{R}(N))]_{3,3} - \gamma^{-2} a_1^2 T^2 N^4 / 3` has a non-vanishing `\Theta(N^3)` term and is therefore not `o(N^3)`.
- **Formalized disproof (standard Lean axioms):**
  - `Papers.arxiv_2505_03098.adjugate_gramMatrixR_2_2_not_isLittleO_cube_of_sin_gt_half` (`Papers/arxiv_2505_03098/FisherMatrix.lean`)
  - `Papers.arxiv_2505_03098.adjugate_gramMatrixR_2_2_not_isLittleO_cube` (`Papers/arxiv_2505_03098/FisherMatrix.lean`, concrete counterexample on the Theorem 1 joint-witness parameters `a₁ = 1`, `ω₁ = 63 / 100`, `φ₁ = 0`, `T = 1`, whose full standing hypotheses are jointly verified by `Papers.arxiv_2505_03098.section4_theorem1_joint_witness`).
- **Adjusted formulation and downstream impact:** Replacing `o(N^3)` by `o(N^4)` gives the true asymptotic expansion
  `[\mathrm{adj}(\mathbf{R}(N))]_{3,3} = \gamma^{-2} a_1^2 T^2 N^4 / 3 + o(N^4)`
  (`Papers.arxiv_2505_03098.adjugate_gramMatrixR_2_2_asymptotic`). Because `\det(\mathbf{R}(N)) = \gamma^{-3} a_1^4 T^2 N^5 / 12 + o(N^5)` (`det_gramMatrixR_asymptotic`), the `o(N^4)` remainder still vanishes after dividing by `\det(\mathbf{R}(N))` and multiplying by `N`, so Theorem 1 (`Papers.arxiv_2505_03098.theorem1_usf_cramer_rao_bounds`) and all downstream results remain completely valid.

## Source & Attribution

- **Title**: *USF Spectral Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding*
- **Author(s)**: Ruiming Guo, Ayush Bhandari
- **Copyright**: Copyright © 2025 Ruiming Guo, Ayush Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03098 (`arXiv:2505.03098v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, and theorems from Sections I–IV
of `arXiv:2505.03098v1` are formalized inside `namespace Papers.arxiv_2505_03098` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared carriers from
`Mathlib`, `TauCeti`, and `PaperLib` (`Real.centeredModulo`, `Real.moduloResidue`,
`TauCeti.Probability.gaussianMixtureMeasure`, `ProbabilityTheory.gaussianLocationCoordScoreOp`,
`InformationTheory.fisherMatrix`, and `InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`).
One minor asymptotic-remainder erratum in Equation (16) (`main_arxiv.tex:656`,
`o(N^3)` vs. `o(N^4)`) is proved and repaired in `Papers/arxiv_2505_03098/FisherMatrix.lean` and
documented in `## Formalization Notes`; all downstream claims including Theorem 1 hold
intact. Section IV's empirical Monte Carlo scatterplots and MSE-vs-PSNR simulation curves
(averaged over `10000` random realizations of the matrix pencil algorithm in Figures 1 and 2) are
represented by concrete parameter and joint non-vacuity witnesses (`section4_fig1_single_sinusoid_crb`,
`section4_theorem1_joint_witness`, `lemma1_joint_witness`, `section4_fig2_two_sinusoid_witness`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section I Equation (1), Section III Equation (6) (Centered modulo folding `\mathscr{M}_\lambda`, residue `\varepsilon_g`, discrete step/impulse decomposition, `M < N`) | `Papers/arxiv_2505_03098/ModuloFolding.lean` | `moduloFold`, `moduloResidue`, `moduloFold_eq_paper`, `eq_moduloFold_add_moduloResidue`, `moduloFold_mem_Ico`, `moduloResidue_mem_zmultiples`, `abs_fwdDiff_moduloResidue_le`, `foldingSpikeIndices`, `foldingSpikeCount`, `foldingSpikeCount_lt`, `fwdDiff_moduloResidue_eq_sum_delta`, `moduloResidue_sample_eq_add_sum_step` |
| Section II Equation (2) (Sum-of-sinusoids model `\texttt{SoS}_K(\underline{\theta})` & noisy folded samples `y_w[n]`) | `Papers/arxiv_2505_03098/ModuloFolding.lean` | `singleSinusoid`, `sumOfSinusoids`, `ell1Norm`, `freqInfNorm`, `foldedSignal`, `foldedSample`, `noisyFoldedSample`, `abs_sumOfSinusoids_le_ell1Norm` |
| Section III Lemma 1 (Equations (7) and (8)) & `3×` Nyquist shrinkage | `Papers/arxiv_2505_03098/ModuloFolding.lean` | `fwdDiff_iter_sumOfSinusoids`, `abs_fwdDiff_iter_sumOfSinusoids_le`, `oversamplingThreshold`, `lemma1_fwdDiff_iter_bound`, `lemma1_oversampling_residue_bound`, `lemma1_oversampling_residue_bound_freqInfNorm`, `three_times_nyquist_fwdDiff_iter_bound`, `three_times_nyquist_strict_decay`, `singleSinusoid_fwdDiff_moduloResidue_mem` |
| Section III Theorem 1 Proof Boxes 1–3 (Equation (11), hybrid Gaussian-mixture law/CDF/PDF, Equation (12), rational phase/frequency peak uniqueness) | `Papers/arxiv_2505_03098/HybridNoise.lean` | `hasLaw_sub_gaussianReal`, `noiseDiffPDF`, `noiseDiffCDF`, `impulsePMF`, `impulseCDF`, `impulseMeasure`, `hybridNoiseMeasure`, `impulseMeasure_conv_gaussianReal`, `hasLaw_add_eq_hybridNoiseMeasure`, `prob_add_le_eq_hybridNoiseCDF`, `convolution_noiseDiffPDF_impulseCDF`, `hasDerivAt_hybridNoiseCDF`, `pdfApproxMSE`, `pdfApproxMSE_eq`, `peakIndexSolutions`, `subsingleton_peakIndexSolutions_rat`, `exists_threshold_rat_freq_phase`, `exists_threshold_card_gt_le_one`, `tendsto_pdfApproxMSE_zero` |
| Section III Theorem 1 Proof Box 4 (Equation (15) trigonometric polynomial summations & oscillatory sum bounds) | `Papers/arxiv_2505_03098/TrigonometricSums.lean` | `expTrigSum`, `expTrigClosedForm`, `expTrigSum_eq_expTrigClosedForm`, `iteratedDeriv_expTrigSum`, `sum_pow_mul_cos_eq_re_iteratedDeriv_closedForm`, `sum_pow_mul_sin_eq_im_iteratedDeriv_closedForm`, `sum_cos_isBigO_one_and_isLittleO_id`, `sum_sin_isBigO_one_and_isLittleO_id`, `sum_mul_cos_isBigO_id_and_isLittleO_sq`, `sum_mul_sin_isBigO_id_and_isLittleO_sq`, `sum_sq_mul_cos_isBigO_sq_and_isLittleO_cube` |
| Section III Equation (3) & Proof Box 4 (Single-sinusoid difference Jacobian `\mathbf{Z}` & Gram matrix `\mathbf{R}(N) = \mathbf{Z}^\top \mathbf{Z}`) | `Papers/arxiv_2505_03098/GramMatrix.lean` | `diffSinusoid`, `jacobianCol1`, `jacobianCol2`, `jacobianCol3`, `jacobianMatrix`, `hasDerivAt_diffSinusoid_a₁`, `hasDerivAt_diffSinusoid_ω₁`, `hasDerivAt_diffSinusoid_φ₁`, `usfGamma`, `gramMatrixR`, `gramMatrixR_eq_transpose_mul`, `gramMatrixR_isSymm`, `gramMatrixR_posSemidef`, `gramMatrixR_posDef_of_det_ne_zero`, `gramMatrixR_entry_0_0_asymptotic`, `gramMatrixR_entry_0_1_abs_le_cot_bound`, `gramMatrixR_entry_0_2_asymptotic`, `gramMatrixR_entry_1_1_asymptotic`, `gramMatrixR_entry_1_2_asymptotic`, `gramMatrixR_entry_2_2_asymptotic` |
| Section III Proof Box 4 (Equation (14), Fisher Information Matrix `\mathbf{I}(\underline{\theta})`, concrete Gaussian score operator & Loewner CRB, cofactor & determinant asymptotics in Equation (16), `N - 1` shift, `o(N^3)` formalization note disproof) | `Papers/arxiv_2505_03098/FisherMatrix.lean` | `diffGaussianLogLikelihood`, `hasDerivAt_diffGaussianLogLikelihood_a₁`, `hasDerivAt_diffGaussianLogLikelihood_ω₁`, `hasDerivAt_diffGaussianLogLikelihood_φ₁`, `usfFisherMatrix`, `usfWhitenedMean`, `usfScoreOp`, `fisherMatrix_usfScoreOp`, `usf_cramerRao_loewner_bound_of_model`, `expected_score_outer_eq_usfFisherMatrix`, `adjugate_gramMatrixR_0_0_asymptotic`, `adjugate_gramMatrixR_1_1_asymptotic`, `adjugate_gramMatrixR_2_2_asymptotic`, `det_gramMatrixR_asymptotic`, `eventually_usfFisherMatrix_posDef`, `tendsto_det_gramMatrixR_sub_one_div`, `adjugate_gramMatrixR_2_2_not_isLittleO_cube` |
| Section III Theorem 1 conventional Gaussian CRB reference (`\texttt{CRB}_w`, Stoica & Nehorai 1989) | `Papers/arxiv_2505_03098/ConventionalCRB.lean` | `convSinusoid`, `convJacobianMatrix`, `convGramMatrixR`, `convFisherMatrix`, `convWhitenedMean`, `convScoreOp`, `fisherMatrix_convScoreOp`, `convCRBMatrix`, `convCRB_a₁`, `convCRB_ω₁`, `convCRB_ω₁T`, `convCRB_φ₁`, `eventually_convFisherMatrix_posDef`, `tendsto_mul_convCRB_a₁`, `tendsto_cube_mul_convCRB_ω₁T`, `tendsto_mul_convCRB_φ₁`, `conv_cramerRao_loewner_bound` |
| Section III Theorem 1 (Equation (9)), finite-`N` conventional CRB ratio `\gamma`, multi-sinusoid scaling `\gamma_k`, and Section IV joint non-vacuity witnesses | `Papers/arxiv_2505_03098/CramerRaoBounds.lean` | `psnr`, `usfCRBMatrix`, `usfFisherMatrix_inv_eq_usfCRBMatrix`, `usfCRB_a₁`, `usfCRB_ω₁`, `usfCRB_ω₁T`, `usfCRB_φ₁`, `UsfCRBAsymptotics`, `usfCRBAsymptotics_of_params`, `tendsto_mul_usfCRB_a₁`, `tendsto_cube_mul_usfCRB_ω₁T`, `tendsto_mul_usfCRB_φ₁`, `tendsto_mul_usfCRB_a₁_sub_one`, `tendsto_usfCRB_a₁_div_convCRB_a₁`, `tendsto_usfCRB_ω₁T_div_convCRB_ω₁T`, `tendsto_usfCRB_φ₁_div_convCRB_φ₁`, `cos_pos_of_oversampling_singleSinusoid`, `exists_threshold_foldingSpikeCount_eq_zero`, `theorem1_usf_cramer_rao_bounds`, `usfGammaMulti`, `usfGamma_strictAntiOn_Ioc_pi`, `section4_fig1_single_sinusoid_crb`, `section4_theorem1_joint_witness`, `lemma1_joint_witness`, `section4_fig2_two_sinusoid_witness` |
