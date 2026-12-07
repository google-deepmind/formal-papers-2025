# Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tsukasa Yoshida and Kazuho Watanabe, *Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination* (`arXiv:2501.11280v4`, compiled source `main.tex`).

All theorems, definitions, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2501_11280`, built on canonical Euclidean, matrix, measure-theoretic, quasiconvexity, and special-function carriers from `Mathlib`, `TauCeti`, and `PaperLib.Analysis.SpecialFunctions.ScaledErfc`.

## Formalization Notes

Mathematical discrepancies identified in Tsukasa Yoshida and Kazuho Watanabe, *Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination* (`arXiv:2501.11280v4`, compiled source `main.tex`), together with formal counterexamples in [`Errata.lean`](Papers/arxiv_2501_11280/Errata.lean) and [`ErrataMoments.lean`](Papers/arxiv_2501_11280/ErrataMoments.lean) and the sharp amended statements formalized in [`GeneralAsymptoticMoments.lean`](Papers/arxiv_2501_11280/GeneralAsymptoticMoments.lean), [`GeneralAsymptotic.lean`](Papers/arxiv_2501_11280/GeneralAsymptotic.lean), and [`GroupLassoDimThreeProfile.lean`](Papers/arxiv_2501_11280/GroupLassoDimThreeProfile.lean).

### 1. Theorem 2 (Eq. (16), lines 365–380): Boundary Cases `Φ = 0` and `‖Φᵀ y‖₂ = ‖Φ‖_F`

- **Compiled statement**: Theorem 2 states that when $E_{p(w \mid \lambda)}[w] = 0$, $E_{p(w \mid \lambda)}[w w^\top] = \sigma_w^2 I$, and $Z(\lambda)$ is quasiconcave, the empirical Bayes estimator satisfies $\hat{\lambda} = \infty$ if $\|\Phi^\top y\|_2 \le \|\Phi\|_F$ and $\hat{\lambda} = \lambda^*$ if $\|\Phi^\top y\|_2 > \|\Phi\|_F$.
- **Note**:
  1. When $\Phi = 0$, both $\|\Phi^\top y\|_2 = 0$ and $\|\Phi\|_F = 0$, so $\|\Phi^\top y\|_2 \le \|\Phi\|_F$ holds, yet $Z(\lambda) = (2\pi)^{-n/2} \exp(-\frac{1}{2}\|y\|_2^2)$ is strictly positive and constant on $(0, \infty)$: every $\lambda > 0$ is a global maximizer, so neither divergence to $+\infty$ (`IsEBDivergentMax`) nor uniqueness (`IsEBUniqueMaximizer`) holds.
  2. Even when $\Phi \neq 0$, at the equality boundary $\|\Phi^\top y\|_2 = \|\Phi\|_F$, the $\lambda^{-2/\kappa}$ coefficient $\frac{\sigma_w^2}{2}(\|\Phi^\top y\|_2^2 - \|\Phi\|_F^2)$ in Proposition 5 vanishes and higher-order terms govern the behavior near $+\infty$. For $n = 2, m = 2$, $\Phi = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$, $y = (0, \sqrt{5})^\top$, and ridge regularization $h(w) = \frac{1}{2}\|w\|_2^2$, we have $\|\Phi^\top y\|_2 = \sqrt{5} = \|\Phi\|_F$, yet $Z(\lambda) = (2\pi)^{-1}\frac{\lambda}{\sqrt{(\lambda + 4)(\lambda + 1)}}\exp\!\left(-\frac{5\lambda}{2(\lambda + 1)}\right)$ is quasiconcave on $(0, \infty)$ with a **unique finite global maximizer** $\lambda^* = \frac{8}{7}$.
- **Formal counterexamples**: `theorem2_counterexample_zero_design` and `theorem2_counterexample_equality_nonzero_design` in [`Errata.lean`](Papers/arxiv_2501_11280/Errata.lean).
- **Formalization**: Restrict the two branches to strict inequalities $\|\Phi^\top y\|_2 < \|\Phi\|_F$ (implying $\Phi \neq 0$ and `IsEBDivergentMax Z`) and $\|\Phi\|_F < \|\Phi^\top y\|_2$ (implying a unique finite global maximizer $\lambda^* > 0$), formalized in `eb_general_divergent_of_norm_lt`, `eb_general_unique_maximizer_of_norm_gt`, and `eb_general_symm_dichotomy` in [`GeneralAsymptotic.lean`](Papers/arxiv_2501_11280/GeneralAsymptotic.lean).

### 2. Theorem 2 (line 379): Stationary-Point Characterization

- **Compiled statement**: Line 379 describes $\lambda^*$ as "the unique $\lambda$ satisfying $\frac{dZ}{d\lambda}(\lambda^*) = 0$".
- **Note**: Quasiconcavity together with real-analyticity and non-constancy on $(0, \infty)$ (established for $Z$ whenever $\Phi \neq 0$ via holomorphic continuation and the identity principle; mere $C^\infty$ smoothness does not rule out a flat plateau of maximizers) implies that a global maximizer $\lambda^*$ is unique and satisfies $Z'(\lambda^*) = 0$. However, even a real-analytic quasiconcave function can have a horizontal inflection point ($Z'(\lambda_0) = 0$) on its strictly increasing branch. For example, $P(\lambda) = -\frac{1}{4}\lambda^4 + \frac{4}{3}\lambda^3 - \frac{5}{2}\lambda^2 + 2\lambda$ has $P'(\lambda) = (\lambda - 1)^2(2 - \lambda)$, so $P$ is quasiconcave and real-analytic on $(0, \infty)$ with unique global maximizer $\lambda^* = 2$, yet $P'(1) = P'(2) = 0$.
- **Formal counterexample**: `theorem2_counterexample_stationary_point` in [`Errata.lean`](Papers/arxiv_2501_11280/Errata.lean).
- **Formalization**: State uniqueness for the global maximizer `∃! lamStar, IsEBUniqueMaximizer Z lamStar ∧ deriv Z lamStar = 0` (`eb_general_unique_maximizer_of_norm_gt` in [`GeneralAsymptotic.lean`](Papers/arxiv_2501_11280/GeneralAsymptotic.lean)).

### 3. Lemma 1 (lines 424–433) and Proposition 5 (lines 394–406): Integrability of Polynomial Moments

- **Compiled statement**: Model (1) (lines 169–173) assumes only absolute homogeneity of degree $\kappa > 0$ and $\int_{\mathbb{R}^m} e^{-h(w)}\,dw < \infty$, and Lemma 1 / Proposition 5 do not explicitly assume finiteness of higher moments of $e^{-h(w)}$.
- **Note**: Homogeneity and integrability of $e^{-h(w)}$ alone do not guarantee integrability of $\|w\|^2 e^{-h(w)}$ or $\|w\|^3 e^{-h(w)}$ when $h$ vanishes along coordinate axes. On $\mathbb{R}^2$, the degree-$1$ homogeneous function $h(w_1, w_2) = \bigl(\max(|w_1||w_2|^3, |w_2||w_1|^3)\bigr)^{1/4}$ is Borel measurable, invariant under elementwise sign flips and coordinate permutations, and satisfies $\int_{\mathbb{R}^2} e^{-h(w)}\,dw < \infty$, yet $\int_{\mathbb{R}^2} \|w\|_2^2 e^{-h(w)}\,dw = \infty$.
- **Formal counterexample**: `isHomogeneousReg_heavyTailHomReg` and `not_integrable_norm_sq_mul_exp_neg_heavyTailHomReg` in [`ErrataMoments.lean`](Papers/arxiv_2501_11280/ErrataMoments.lean).
- **Formalization**: Include explicit integrability hypotheses `Integrable (fun w ↦ ‖w‖^2 * Real.exp (-h w)) volume` in Lemma 1 (`lemma_prior_moments` in [`GeneralAsymptoticMoments.lean`](Papers/arxiv_2501_11280/GeneralAsymptoticMoments.lean)) and `Integrable (fun w ↦ ‖w‖^3 * Real.exp (-h w)) volume` in Proposition 5 and Theorem 2 (`marginalLikelihood_asymptotic_expansion`, `eb_general_divergent_of_norm_lt`, `eb_general_unique_maximizer_of_norm_gt` in [`GeneralAsymptotic.lean`](Papers/arxiv_2501_11280/GeneralAsymptotic.lean)).

### 4. Proposition 5 (Eq. (15), lines 369, 396–405, 767): Scaling of $\sigma_w^2$ with $\lambda$

- **Compiled statement**: Eq. (15) writes $E_{p(w \mid \lambda)}[w w^\top] = \sigma_w^2 I$ with "$\sigma_w^2 \in \mathbb{R}_{\ge 0}$ is a constant", and Appendix E (line 767) substitutes $\int p_0(w) w w^\top\,dw = \sigma_w^2 I$ at $\lambda = 1$.
- **Note**: Under $h(a w) = |a|^\kappa h(w)$, changing variables $u = \lambda^{1/\kappa} w$ yields $E_{p(w \mid \lambda)}[w w^\top] = \lambda^{-2/\kappa} E_{p_0(w)}[w w^\top]$, so the covariance matrix scales as $\lambda^{-2/\kappa}$ rather than being independent of $\lambda$ (for instance, for $m = 1$ ridge regularization, $E_{p(w \mid 2)}[w^2] = \frac{1}{2} \neq 1 = E_{p(w \mid 1)}[w^2]$).
- **Formal counterexample**: `proposition5_priorSecondMoment_not_const` in [`ErrataMoments.lean`](Papers/arxiv_2501_11280/ErrataMoments.lean), together with the scaling identity `priorSecondMoment_scaling` in [`GeneralAsymptoticMoments.lean`](Papers/arxiv_2501_11280/GeneralAsymptoticMoments.lean).
- **Formalization**: State the second-moment condition in Proposition 5 and Theorem 2 for the normalized base prior $p_0(w) = p(w \mid 1)$, i.e., `priorSecondMoment h 1 = sigSq • 1`.

### 5. Appendix D (lines 619 and 643): Typographical Factors in Derivative Identities

- **Compiled text**:
  1. Line 619 prints $f'(\Lambda) = \frac{2}{\sqrt{\pi}}\Lambda^2(4\Lambda^4 + 12\Lambda^2 + 3)u(\Lambda)$, omitting the factor $e^{\Lambda^2}$ multiplying $u(\Lambda) = \int_\Lambda^\infty e^{-t^2}\,dt - \frac{\Lambda(2\Lambda^2 + 5)}{4\Lambda^4 + 12\Lambda^2 + 3}e^{-\Lambda^2}$.
  2. Line 643 prints a $+$ sign instead of a $-$ sign before $\Lambda^2 P_2(\Lambda)\mathrm{erfcx}(\Lambda - M)$ in the expansion of $g'(\Lambda)$ (the factorization $g'(\Lambda) = \phi_1(\Lambda)\phi_2(\Lambda)$ in lines 644–652 uses the correct $-$ sign).
- **Formalization**: Both exact derivative identities are formalized with the corrected factor $e^{\Lambda^2}$ and $-$ sign in `hasDerivAt_glDimThreeProfileZero`, `deriv_glDimThreeProfileZero_pos`, and `hasDerivAt_glDimThreeProfileNonzero` in [`GroupLassoDimThreeProfile.lean`](Papers/arxiv_2501_11280/GroupLassoDimThreeProfile.lean).

## Source & Attribution

- **Title**: *Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance Determination*
- **Author(s)**: Tsukasa Yoshida, Kazuho Watanabe
- **Copyright**: Copyright © 2025 Tsukasa Yoshida, Kazuho Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11280v4 (`arXiv:2501.11280v4`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2501_11280.lean`](Papers/arxiv_2501_11280/): Umbrella module importing all formalized components.
- [`Defs.lean`](Papers/arxiv_2501_11280/Defs.lean): Regularized linear regression model (Eq. 1), homogeneous regularization predicates (`IsAbsHomogeneous`, `IsHomogeneousReg`), prior moments, marginal likelihood $Z(\lambda)$ (Eq. 3), MAP loss $L(w)$ (Eq. 4), ridge/lasso/group-lasso models, whitening condition $\Phi^\top \Phi = n I_m$ (Eq. 9), empirical Bayes optimality predicates (`IsEBUniqueMaximizer`, `IsEBDivergentMax`), and Conjecture 1 (`ConjZQuasiconcavity`).
- [`Regularizers.lean`](Papers/arxiv_2501_11280/Regularizers.lean): Verification of `IsHomogeneousReg`, exact normalizing constants $C(1)$, coordinate sign-flip/permutation invariance, and finiteness of all polynomial moments for ridge, lasso, and group lasso, together with the $m = 1$ identity $Z_{\mathrm{GL}} = Z_{\mathrm{lasso}}$.
- [`RidgeAndLasso.lean`](Papers/arxiv_2501_11280/RidgeAndLasso.lean): Closed-form isotropic ridge marginal likelihood, derivative, quasiconcavity, and empirical Bayes ARD dichotomy (Eq. 6), plus a general unimodal quasiconcavity criterion on $(0, \infty)$.
- [`GroupLassoReduction.lean`](Papers/arxiv_2501_11280/GroupLassoReduction.lean): Non-overlapping multi-group loss decomposition and marginal likelihood factorization (Proposition 1, Appendix A) and whitened design-matrix reduction $Z_{\mathrm{GL}}(\lambda)$ (Proposition 2, Appendix B).
- [`GroupLassoDimOneProfile.lean`](Papers/arxiv_2501_11280/GroupLassoDimOneProfile.lean): Dimensionless $m = 1$ scaled-erfc profile calculus, asymptotic limit, and derivative sign analysis.
- [`GroupLassoDimOne.lean`](Papers/arxiv_2501_11280/GroupLassoDimOne.lean): Closed-form $m = 1$ group-lasso marginal likelihood, quasiconcavity (Proposition 4, $m = 1$), empirical Bayes ARD dichotomy (Theorem 1, $m = 1$), and the one-parameter lasso estimator (Eq. 7).
- [`GroupLassoDimThreeIntegral.lean`](Papers/arxiv_2501_11280/GroupLassoDimThreeIntegral.lean): Three-dimensional prior normalizing constant $C(1) = 8\pi$ and closed-form evaluation of $Z_{\mathrm{GL}}(\lambda)$ at $m = 3$ via `Real.erfcx` for both $\tilde{y} = 0$ and $\tilde{y} \neq 0$ (Proposition 3, Appendix C).
- [`GroupLassoDimThreeProfile.lean`](Papers/arxiv_2501_11280/GroupLassoDimThreeProfile.lean): Dimensionless $m = 3$ zero-signal and nonzero-signal profiles $f(\Lambda)$ and $g_M(\Lambda)$, derivatives, asymptotic limits, and polynomial/rational sign charts (Appendix D).
- [`GroupLassoDimThree.lean`](Papers/arxiv_2501_11280/GroupLassoDimThree.lean): Quasiconcavity of $Z_{\mathrm{GL}}(\lambda)$ (Proposition 4) and empirical Bayes ARD dichotomy, critical-point bound, and radial norm dependence (Theorem 1) for $m = 3$ and unified $m \in \{1, 3\}$.
- [`GeneralAsymptoticMoments.lean`](Papers/arxiv_2501_11280/GeneralAsymptoticMoments.lean): Base-prior scaling representation (Eq. 17), boundary limits as $\lambda \to +\infty$ and $\lambda \to 0^+$, real-analyticity of $Z(\lambda)$ on $(0, \infty)$, second-moment scaling, and symmetry characterization of prior first and second moments (Lemma 1, Appendix F).
- [`GeneralAsymptotic.lean`](Papers/arxiv_2501_11280/GeneralAsymptotic.lean): Third-order asymptotic expansion of $Z(\lambda)$ as $\lambda \to +\infty$ (Proposition 5, Appendix E), repaired general empirical Bayes ARD dichotomy (Theorem 2), and conditional ARD dichotomies for ridge, lasso, and group lasso under Conjecture 1 (Section 4.1).
- [`Errata.lean`](Papers/arxiv_2501_11280/Errata.lean): Formal counterexamples on canonical carriers documenting Theorem 2 boundary and stationary-point discrepancies in the source text (see `## Formalization Notes`).
- [`ErrataMoments.lean`](Papers/arxiv_2501_11280/ErrataMoments.lean): Formal counterexamples on canonical carriers documenting moment-integrability and $\sigma_w^2$ scaling discrepancies in the source text (see `## Formalization Notes`).

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declarations |
|:--- |:--- |
| Model & loss (Eqs. 1–4, lines 163–201) | `IsAbsHomogeneous`, `IsHomogeneousReg`, `marginalLikelihood`, `mapLoss`, `iidGaussianLikelihood_mul_priorDensity_eq`, `isLeast_mapLoss_zero_of_nonneg` |
| Isotropic ridge estimator (Eq. 6, lines 210–218) | `marginalLikelihoodRidge_one_eq`, `quasiconcaveOn_marginalLikelihoodRidge_one`, `eb_ridge_divergent_of_norm_le`, `eb_ridge_unique_maximizer_of_norm_gt` |
| One-parameter lasso estimator (Eqs. 7–8, lines 220–232) | `eb_lasso_one_one` |
| Proposition 1 & Appendix A (lines 254–268, 534–562) | `nonOverlappingGroupLassoLoss_eq_sum`, `nonOverlappingGroupLassoZ_factorization`, `nonOverlappingGroupLasso_eb_iff_singleGroup_marginalLikelihoodGL` |
| Theorem 1 (`m ∈ {1, 3}`, lines 273–295) | `eb_groupLasso_divergent`, `eb_groupLasso_unique_maximizer`, `eb_groupLasso_depends_only_on_norm`, `isEBDivergentMax_groupLasso_depends_only_on_norm` |
| Proposition 2 & Appendix B (lines 304–317, 565–575) | `marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral`, `whitenedGLIntegral_eq_of_norm_eq` |
| Proposition 3 & Appendix C (lines 319–346, 578–606) | `whitenedGLIntegral_fin_three_zero_eq`, `whitenedGLIntegral_fin_three_ne_zero_eq`, `marginalLikelihoodGL_fin_three_zero_eq`, `marginalLikelihoodGL_fin_three_ne_zero_eq` |
| Proposition 4 & Appendix D (`m ∈ {1, 3}`, lines 350–359, 610–735) | `quasiconcaveOn_marginalLikelihoodGL_fin_one`, `quasiconcaveOn_marginalLikelihoodGL_fin_three`, `quasiconcaveOn_marginalLikelihoodGL` |
| Theorem 2 (lines 365–380) | `eb_general_divergent_of_norm_lt`, `eb_general_unique_maximizer_of_norm_gt`, `eb_general_symm_dichotomy` |
| Proposition 5 & Appendix E (lines 394–415, 738–770) | `marginalLikelihood_asymptotic_expansion` |
| Lemma 1 & Appendix F (lines 424–444, 774–837) | `lemma_prior_moments`, `lemma_moments_ridge`, `lemma_moments_lasso`, `lemma_moments_groupLasso` |
| Section 4.1 & Conjecture 1 (lines 455–495) | `marginalLikelihood_eq_priorDensity_one_integral`, `ConjZQuasiconcavity`, `eb_ridge_of_conjZQuasiconcavity`, `eb_lasso_of_conjZQuasiconcavity`, `eb_groupLasso_of_conjZQuasiconcavity` |

## Scope

- All theorems in Section 2, Section 3, Section 4.1, and Appendices A–F are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Conjecture 1 (`ConjZQuasiconcavity`) passed explicitly as a `Prop` hypothesis in the Section 4.1 conditional corollaries (`eb_ridge_of_conjZQuasiconcavity`, `eb_lasso_of_conjZQuasiconcavity`, `eb_groupLasso_of_conjZQuasiconcavity`).
- Section 4.1 also describes a Monte Carlo numerical illustration (`fig/mc_integration.pdf`, lines 453–489) motivating Conjecture 1; the exact integral identity underlying that simulation (Eq. 17) is formalized in `marginalLikelihood_eq_priorDensity_one_integral`.
