# A Simplified Analysis of SGD for Linear Regression with Weight Averaging (`arXiv:2506.15535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Simplified Analysis of SGD for Linear Regression with Weight Averaging*
- **Author(s)**: Alexandru Meterez, Depen Morwani, Costin-Andrei Oncescu, Jingfeng Wu, Cengiz Pehlevan, Sham Kakade
- **Copyright**: Copyright © 2025 Alexandru Meterez, Depen Morwani, Costin-Andrei Oncescu, Jingfeng Wu, Cengiz Pehlevan, Sham Kakade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15535 (`arXiv:2506.15535v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2506.15535v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Covered sections**: Section 1 (problem setup, MSE risk $L(\mathbf{w})$, eigendecomposition $\mathbf{H} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^\top$), Section 2 (Gaussian fourth-moment identity, single-sample covariance recursion, and exact diagonal covariance recurrence), Section 3.1 (bias-variance decomposition and entrywise surrogate domination), Section 3.2 (reduction of tail-averaged expected risk to the diagonal iterates), Section 3.3 (bias iterate and excess-risk bounds), Section 3.4 (variance excess-risk bound with the repaired $\lambda_j^2$ small-eigenvalue tail and $1/b$ mini-batch scaling; see `## Formalization Notes`), Appendix A (proofs of Lemmas 1–4 and Theorem 2), Appendix B (general mini-batch size $b$ covariance and diagonal recursion), and Appendix C (variance iterate bound).
- **Excluded background citation**: Appendix D restates without proof a lower bound from Zou et al. (2021) (Theorem 5.2) for comparison and is not a theorem proved in this paper.

## Formalization Notes

- **Section 3.4 small-eigenvalue tail exponent** (`arxiv.tex:512`, `arxiv.tex:554`, `arXiv:2506.15535v1`): On line 549, the coordinatewise bound in the small-eigenvalue regime $\lambda_i < \frac{1}{\eta(s+N)}$ is derived as $16\,\eta(s+N)\lambda_i \cdot \eta N \lambda_i = 16\,\eta^2 N(s+N)\lambda_i^2$, but when dividing by $N$ and summing over $j \ge k^\dagger$ on lines 512 and 554, the final term is printed with $\lambda_j$ instead of $\lambda_j^2$. For eigenvalues $\lambda_j > 1$, $\lambda_j < \lambda_j^2$, so the printed RHS does not upper-bound the surrogate variance risk contribution. We formalize a concrete $d = 1$ counterexample under all standing and local hypotheses in `Papers.arxiv_2506_15535.printed_theorem3_counterexample` ($\mathbf{H} = 100\,\mathbf{I}_1$, $\alpha = 2$, $\eta = 1/300$, $\sigma^2 = 1$, $s = N = 1$, where the surrogate variance risk contribution is $100/900$ while the printed RHS evaluates to $96/900$) and prove the repaired bound with $\lambda_j^2$ in `Papers.arxiv_2506_15535.varianceRiskContrib_le` as well as all downstream results (`Papers.arxiv_2506_15535.integral_mseRisk_tailAverage_excess_le` and `Papers.arxiv_2506_15535.varianceRiskContrib_sgdDiagMatrixBatch_le`).

## Section-to-Module Map

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 & Section 2 (`mseRisk`, spectral decomposition, diagonal operators, cutoffs $k^\star, k^\dagger$) | `Papers/arxiv_2506_15535/Defs.lean` | `mseRisk`, `eigvalsH`, `eigenbasisMatrix`, `rotatedCov`, `diagVec`, `IsAdmissibleStepsize`, `sgdDiagMatrix1`, `sgdDiagMatrixBatch`, `sgdSurrogateMatrix`, `diagIterate`, `biasIterate`, `varianceIterate`, `tailAverage`, `kStar`, `kDagger` |
| Section 2 & Appendix A (Lemma 1, Equation (1)) | `Papers/arxiv_2506_15535/GaussianMomentRecursion.lean` | `integral_quadForm_mul_mul_multivariateGaussian_zero`, `secondMomentMatrix_sgdErrorStep1_of_indep`, `diagVec_rotatedCov_sgdErrorStep1`, `diagVec_rotatedCov_sgdIterate1_eq` |
| Section 3.2 (tail-averaged risk reduction) | `Papers/arxiv_2506_15535/TailAveragingReduction.lean` | `crossSecondMomentMatrix_sgdErrorStep1_right`, `crossSecondMomentMatrix_sgdErrorIterate1_add`, `integral_mseRisk_tailAverage_le`, `integral_mseRisk_tailAverage_le_bias_add_variance` |
| Appendix B (Lemma 5) | `Papers/arxiv_2506_15535/MiniBatchRecursion.lean` | `secondMomentMatrix_sgdErrorStepBatch_of_indep`, `diagVec_rotatedCov_sgdErrorStepBatch`, `sgdDiagMatrixBatch_le_surrogate` |
| Sections 3.1, 3.3 & Appendix A (Lemma 2, Lemma 3, Theorem 2, Lemma 4, Theorem 1) | `Papers/arxiv_2506_15535/BiasBounds.lean` | `sgdDiagMatrix1_le_surrogate`, `biasIterate_le_of_entrywise_le`, `varianceIterate_le_of_entrywise_le`, `sum_biasCoeff_le`, `biasIterate_surrogate_le`, `biasSum_sub_le`, `biasRiskContrib_le` |
| Section 3.4, Remark 1 & Appendix C (Theorem 4, Sherman–Morrison identity, repaired Theorem 3) | `Papers/arxiv_2506_15535/VarianceBounds.lean` | `varianceIterate_surrogate_le`, `sherman_morrison_surrogate_steady_state`, `varianceRiskContrib_le`, `integral_mseRisk_tailAverage_excess_le`, `biasRiskContrib_sgdDiagMatrixBatch_le`, `varianceRiskContrib_sgdDiagMatrixBatch_le`, `printed_theorem3_counterexample`, `nonvacuous_d2_excess_risk_witness`, `nonvacuous_stochastic_excess_risk_witness` |
