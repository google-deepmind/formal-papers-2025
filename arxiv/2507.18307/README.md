# ROC Curves for LDA Classifiers (`arXiv:2507.18307v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *ROC curves for LDA classifiers*
- **Author(s)**: Mateusz Krukowski (Institute of Mathematics, Łódź University of Technology)
- **Copyright**: Copyright © 2025 Mateusz Krukowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18307 (`arXiv:2507.18307v2`, updated 2025-08-26); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory (`Papers/arxiv_2507_18307`, Lean namespace `Papers.arxiv_2507_18307`) formalizes the mathematical definitions, theorems, and corollaries of Sections 1 and 2 of Mateusz Krukowski's *"ROC curves for LDA classifiers"* (`arXiv:2507.18307v2`, updated 2025-08-26) under standard Lean axioms, with zero imported megatheorems and zero open-conjecture hypotheses:

- **Carriers and standing assumptions**: Feature vectors are modeled on $\mathbb{R}^n$ via `EuclideanSpace ℝ (Fin n)` with multivariate Gaussian laws `ProbabilityTheory.multivariateGaussian`, densities `TauCeti.Probability.multivariateGaussianPDFReal`, univariate standard normal cumulative distribution function $\Phi = \text{cdf (gaussianReal 0 1)}$, density $\phi = \text{gaussianPDFReal 0 1}$, and quantile function $\Phi^{-1} = \text{(gaussianReal 0 1).quantile}$. Standard tacit non-degeneracy conditions (nonzero normal vector $\alpha \neq 0$ for open half-spaces, distinct class means $\mu_1 \neq \mu_0$ in binary LDA, and positive class priors $p_0 > 0$, $p_1 > 0$ when normalizing conditional rates) are stated explicitly on theorem signatures.
- **Empirical illustration (Section 3)**: Section 3 of the preprint applies the Section 2 formulas in Python (`scikit-learn`) to two features of the external 1995 Wisconsin breast cancer dataset. While external CSV/scikit-learn dataset fitting is empirical rather than theorem-proving content, `YoudenIndex.lean` and `RocCurveAndAuc.lean` construct explicit non-diagonal positive-definite two-feature (`Fin 2`) correlated bivariate normal LDA models that jointly instantiate all hypotheses and evaluate the theoretical quantities in closed form.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Binary threshold classifiers $C_\theta$, logistic score, confusion outcomes $M_\theta \in \{\mathrm{TN}, \mathrm{FP}, \mathrm{FN}, \mathrm{TP}\}$, $\mathrm{FPR}(\theta)$ and $\mathrm{TPR}(\theta)$ (Equation (1)), zero-mistake criterion, ROC curve set | `Papers/arxiv_2507_18307/ClassifierAndHalfspace.lean` | `thresholdClassifier`, `logisticScore`, `ConfusionOutcome`, `confusionOutcome`, `binaryClassLaw`, `fpr`, `tpr`, `fpr_eq_zero_and_tpr_eq_one_iff`, `fpr_eq_zero_and_tpr_eq_one_iff_binaryClassLaw`, `rocCurveSet` |
| Section 2 (through Corollary 2) | LDA log-density score $f_{\mathrm{LDA}}$, $(\alpha, \beta)$ (Equation (2)), half-spaces $H_0(\theta), H_1(\theta)$, spectral decomposition $S = Q \Lambda Q^T$, **Theorem 1**, **Corollary 2** | `Papers/arxiv_2507_18307/ClassifierAndHalfspace.lean` | `ldaScore`, `ldaAlpha`, `ldaBeta`, `ldaScore_eq_inner_ldaAlpha_add_ldaBeta`, `IsSpectralDecomp`, `isSpectralDecomp_eigenvectorUnitary`, `IsSpectralDecomp.cfc_sqrt_eq_diagonal`, `integral_halfspace_multivariateGaussianPDFReal`, `prob_halfspace_of_hasLaw_multivariateGaussian`, `confusionOutcome_distribution_ldaLaw`, `fpr_ldaLaw`, `tpr_ldaLaw` |
| Section 2 (Corollary 3, AUC, Theorem 4) | **Corollary 3** ($(0,1)$ bounds and ROC identity) and **Equation (4)** (explicit ROC formula), AUC interval and Gaussian-density integrals, Mann–Whitney distributional AUC equivalence, **Theorem 4** (increasing and concave ROC curve via 1st and 2nd derivatives) | `Papers/arxiv_2507_18307/RocCurveAndAuc.lean` | `fpr_ldaLaw_mem_Ioo`, `tpr_ldaLaw_mem_Ioo`, `ldaRocCurve`, `tpr_ldaLaw_eq_one_sub_cdf_quantile_fpr`, `rocCurveSet_ldaLaw_eq_image`, `ldaAuc`, `ldaAuc_eq_one_sub_intervalIntegral`, `ldaAuc_eq_one_sub_integral_gaussianPDFReal`, `ldaAuc_eq_distributionalAuc`, `ldaRocCurve_eq_binormalRocCurve`, `ldaAuc_eq_cdf_div_sqrt_two`, `hasDerivAt_ldaRocCurve`, `hasDerivAt_deriv_ldaRocCurve`, `strictMonoOn_and_concaveOn_ldaRocCurve` |
| Section 2 (Theorem 5) & Section 3 benchmark | Youden's $J$-index, **Theorem 5** ($\theta_{\mathrm{Youden}} = 0$, $\mathrm{FPR}(0)$, $\mathrm{TPR}(0)$, $J(0)$), correlated two-feature (`Fin 2`) bivariate Gaussian LDA benchmark | `Papers/arxiv_2507_18307/YoudenIndex.lean` | `youdenJ`, `youdenArgmax`, `hasDerivAt_youdenJ_ldaLaw`, `inner_ldaAlpha_midpoint_add_ldaBeta`, `youdenArgmax_ldaLaw_eq_singleton_zero`, `isMaxOn_youdenJ_ldaLaw_iff`, `fpr_ldaLaw_zero`, `tpr_ldaLaw_zero`, `youdenJ_ldaLaw_zero`, `youden_optimal_threshold_and_rates_ldaLaw`, `bivariate_lda_benchmark_nonvacuous` |
| Umbrella | Public re-export of all paper modules | `Papers/arxiv_2507_18307.lean` | Re-exports `ClassifierAndHalfspace`, `RocCurveAndAuc`, `YoudenIndex` |

## Formalization Notes

- **Standing non-degeneracy hypotheses (Theorem 1, Corollaries 2–3, Theorems 4–5)**: The Lean statements make explicit the standard tacit non-degeneracy conditions required for non-degenerate half-spaces and positive denominators: $\alpha \neq 0$ in Theorem 1, distinct class means $\mu_1 \neq \mu_0$ in Corollaries 2–3 and Theorems 4–5 (so $\alpha = \Sigma^{-1}(\mu_1 - \mu_0) \neq 0$), and positive class priors $p_0 > 0$, $p_1 > 0$ when conditioning on class membership in $\mathrm{FPR}$ and $\mathrm{TPR}$.
- **Gaussian density normalization in Theorem 5's proof (Section 2)**: In the proof of Theorem 5, an intermediate display for $\frac{d}{d\theta}(\mathrm{TPR} - \mathrm{FPR})$ writes the prefactor $(2\pi)^{-1}$ in place of $(2\pi)^{-1/2}$. This does not affect the sign of the derivative, the monotonicity intervals, or the critical-point equation; the Lean formalization retains the exact $(2\pi)^{-1/2}$ normalization via `gaussianPDFReal 0 1`.
