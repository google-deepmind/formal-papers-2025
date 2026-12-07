# Approximating the Total Variation Distance between Gaussians (`arxiv-2503.11099`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.11099v1` (*Approximating the Total Variation Distance between
Gaussians*).

## Source & Attribution

- **Title**: *Approximating the Total Variation Distance between Gaussians*
- **Author(s)**: Arnab Bhattacharyya, Weiming Feng, Piyush Srivastava
- **Copyright**: Copyright © 2025 Arnab Bhattacharyya, Weiming Feng, Piyush Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11099 (`arXiv:2503.11099v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

Every formalizable definition, lemma, proposition, theorem, and algorithm in the compiled source
`ms.tex` (`arXiv:2503.11099v1`, up to `\end{document}`) is formalized
inside `namespace Papers.arxiv_2503_11099` using canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`gaussianReal`, `multivariateGaussian`, `TauCeti.Real.erf`, `ProbabilityTheory.finTvDist`,
`MeasureTheory.Measure.rnDeriv`, and `InformationTheory.klDiv`).

All modules compile with zero `sorry`s under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or megatheorems. Two display formulas
in Appendix B (`\label{fact:TV}`, `ms.tex` lines 1464 and 1466) contain a sign/precision typo in
the preprint (`+ln(det Σ₁ / det Σ₂)` and `Σ₁⁻¹` instead of `-ln(det Σ₁ / det Σ₂)` and `Σ₂⁻¹`);
these are disproved on a rank-2 rational positive-definite counterexample and replaced by the
repaired KL–Pinsker bounds as documented in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2503_11099.lean](Papers/arxiv_2503_11099/): umbrella export of the paper modules.
- [Preliminaries.lean](Papers/arxiv_2503_11099/Preliminaries.lean): normalized TV distance `probTVDist`, data-processing and
  affine invariance, error-function interval mass
  formula, and structured Real-RAM computation model `RealRAMProg`.
- [GaussianTVBounds.lean](Papers/arxiv_2503_11099/GaussianTVBounds.lean): 1D and diagonal multivariate Gaussian TV sandwich
  bounds, product subadditivity, and `Measure.pi`
  product factorization.
- [RationalBitApprox.lean](Papers/arxiv_2503_11099/RationalBitApprox.lean): rational bit-length `ratBitLen`, structured
  rational arithmetic model `RatRAMProg`, `approxPiRatProg`, pure rational bisection
  `approxInvSqrtPiProg`, and Taylor partial-sum bit-length bounds.
- [ErrorFunctionApprox.lean](Papers/arxiv_2503_11099/ErrorFunctionApprox.lean): deterministic `O(log^2(1 / ε))` Real-RAM
  and `RatRAMProg` bit-complexity approximations of `erf` and Gaussian interval probabilities
  (`\label{prop:err}`, Appendix A.1 endpoint sensitivity).
- [RatioAndTVFunctional.lean](Papers/arxiv_2503_11099/RatioAndTVFunctional.lean): Radon–Nikodym ratio, valid ratios and independent products, TV functional, and monotonicity/convexity
  properties.
- [RatioDiscretization.lean](Papers/arxiv_2503_11099/RatioDiscretization.lean): `(γ, δ)`-partition,
  cell index order equivalence, conditional-expectation discretization `gdDiscretize`, and elementary discretization bounds.
- [ExtensionDistance.lean](Papers/arxiv_2503_11099/ExtensionDistance.lean): extension distance `extDist`, triangle/tensorization inequalities, single-step and `n`-fold
  product discretization theorems.
- [GaussianSupportReduction.lean](Papers/arxiv_2503_11099/GaussianSupportReduction.lean): Gram–Schmidt PSD rank/support
  reduction `psdSupportReduceProg` and exact symmetric-diagonalization reduction
  `exactProductReduceProg`.
- [GaussianQuadSolver.lean](Papers/arxiv_2503_11099/GaussianQuadSolver.lean): exact cell distributions `(exactCoordP,
  exactCoordQ)`, `tvFunctional` identification, and quadratic band interval Real-RAM solver.
- [OneDimDiscretization.lean](Papers/arxiv_2503_11099/OneDimDiscretization.lean): deterministic `O((n / ε) log^3(n / (ε Δ)))`
  univariate Gaussian discretization `oneDimDiscretizeProg`.
- [GaussianDiscretization.lean](Papers/arxiv_2503_11099/GaussianDiscretization.lean): product discretization error bound and full diagonal reduction `diagGaussianReductionProg`.
- [DiscreteProductIS.lean](Papers/arxiv_2503_11099/DiscreteProductIS.lean): discrete product measure `discreteProdMeasure`,
  `DisProdTV` problem, and FGJW importance-sampling Chebyshev estimator.
- [DiscreteProductDetTheory.lean](Papers/arxiv_2503_11099/DiscreteProductDetTheory.lean): sub-`σ`-algebra conditional-expectation
  invariant (Section 7.5), telescoping extension-distance correctness, and DP cell-mass recurrence.
- [DiscreteProductDet.lean](Papers/arxiv_2503_11099/DiscreteProductDet.lean): deterministic two-pointer dynamic programming
  algorithm `disProdTVDetProg`.
- [DiscreteProductRand.lean](Papers/arxiv_2503_11099/DiscreteProductRand.lean): BFPRT linear-time selection and randomized
  median-of-means importance-sampling algorithm `disProdTVRandProg`.
- [SpectralAndKLBounds.lean](Papers/arxiv_2503_11099/SpectralAndKLBounds.lean): extreme eigenvalues, condition numbers,
  Weyl's inequality, trace bound,
  repaired KL–Pinsker bounds + counterexample, and approximate diagonalization
  eigenvalue stability.
- [ApproximateDiagonalization.lean](Papers/arxiv_2503_11099/ApproximateDiagonalization.lean): rational bit-boundedness,
  `O(n^3)` two-stage approximate diagonalization reduction, polynomial
  representation bit-length bounds, and rational TV lower bound.
- [MainExactAlg.lean](Papers/arxiv_2503_11099/MainExactAlg.lean): `\multnormtv{}` problem, reduction prefix
  (`multGaussianReductionPrefix`), and main exact-diagonalization deterministic and randomized
  algorithms.
- [MainTheorems.lean](Papers/arxiv_2503_11099/MainTheorems.lean): bit-complexity algorithm with approximate diagonalization and joint non-vacuity witnesses on non-diagonal covariances.
- [Formalization Notes](#formalization-notes): formal counterexample and repaired statements for `\label{fact:TV}`.

## Formalization Notes

This file documents mathematical statement discrepancies observed in the compiled source preprint
`arXiv:2503.11099v1` (*Approximating the Total Variation Distance between Gaussians*, Arnab
Bhattacharyya, Weiming Feng, and Piyush Srivastava, `ms.tex`),
together with formal counterexamples and repaired statements in `Papers/arxiv_2503_11099/`.

### 1. Gaussian KL–Pinsker Upper Bound (`\label{fact:TV}`, `ms.tex:1458–1467`)

- **Compiled source claim (`arXiv:2503.11099v1`, `ms.tex`, lines 1464 and 1466)**:
  For nondegenerate `n`-dimensional Gaussians $\mathcal{N}(\boldsymbol{\mu}_1, \Sigma_1)$ and
  $\mathcal{N}(\boldsymbol{\mu}_2, \Sigma_2)$ with covariance matrices of rank $n$, display
  line 1464 states
  $$d_{\mathrm{TV}}(\mathcal{N}(\boldsymbol{\mu}_1, \Sigma_1), \mathcal{N}(\boldsymbol{\mu}_2, \Sigma_2))
  \le \frac{1}{2}\sqrt{\mathrm{tr}(\Sigma_1 \Sigma_2^{-1}) - n + (\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2)^T \Sigma_1^{-1} (\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2) + \ln \frac{\det(\Sigma_1)}{\det(\Sigma_2)}},$$
  and display line 1466 states, in the case $\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2$ and
  $\Sigma_2 = I_n$,
  $$d_{\mathrm{TV}}(\mathcal{N}(\boldsymbol{\mu}_1, \Sigma_1), \mathcal{N}(\boldsymbol{\mu}_1, I_n))
  \le \frac{1}{2}\sqrt{\mathrm{tr}(\Sigma_1) - n + \ln \det(\Sigma_1)}.$$
- **Discrepancy**: Comparing against Pinsker's inequality applied to the multivariate Gaussian
  Kullback–Leibler divergence $\mathrm{KL}(\mathcal{N}(\boldsymbol{\mu}_1, \Sigma_1) \Vert \mathcal{N}(\boldsymbol{\mu}_2, \Sigma_2))$
  (Devroye, Mehrabian, and Reddad, Proposition 2.1):
  1. The precision matrix in the quadratic mean term is $\Sigma_2^{-1}$, not $\Sigma_1^{-1}$.
  2. The log-determinant term is $+\ln \frac{\det(\Sigma_2)}{\det(\Sigma_1)} = -\ln \frac{\det(\Sigma_1)}{\det(\Sigma_2)}$
     (and $-\ln \det(\Sigma_1)$ when $\Sigma_2 = I_n$), rather than
     $+\ln \frac{\det(\Sigma_1)}{\det(\Sigma_2)}$ and $+\ln \det(\Sigma_1)$.
  3. In the proof of `\label{thm:error}` (`ms.tex`, lines 1536, 1571–1576, 1608–1609, 1622, and
     1666–1670), this $+\ln \det$ sign propagates into intermediate displays; however, because the
     spectral perturbations of both $Q$ and $A \Sigma_i A^T$ are two-sided around $I_n$, the
     repaired $-\ln \det$ term satisfies the same asymptotic bounds (`\label{thm:error}` remains true
     as stated).
- **Formal counterexample (`Papers/arxiv_2503_11099/SpectralAndKLBounds.lean`)**:
  `Papers.arxiv_2503_11099.fact_tv_paper_formula_counterexample` proves that for $n = 2$,
  $\boldsymbol{\mu}_1 = \boldsymbol{\mu}_2 = 0$, $\Sigma_1 = \mathrm{diag}(3, 1 / 9)$, and
  $\Sigma_2 = I_2$:
  - both $\Sigma_1$ and $\Sigma_2$ are symmetric positive definite;
  - the printed radicand satisfies $\mathrm{tr}(\Sigma_1) - 2 + \ln \det(\Sigma_1) = 10 / 9 - \ln 3 > 0$;
  - yet the printed bound evaluates to at most $1 / 6$, whereas
    `probTVDist (multivariateGaussian 0 Σ₁) (multivariateGaussian 0 I₂)` is at least $1 / 3$,
    strictly exceeding both line 1466 and line 1464.
- **Repaired statements (`Papers/arxiv_2503_11099/SpectralAndKLBounds.lean`)**:
  - `Papers.arxiv_2503_11099.probTVDist_multivariateGaussian_le_kl_bound`:
    proves the repaired general upper bound with
    $\langle \boldsymbol{\mu}_1 - \boldsymbol{\mu}_2, \Sigma_2^{-1}(\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2) \rangle$
    and $+\ln(\det \Sigma_2 / \det \Sigma_1)$.
  - `Papers.arxiv_2503_11099.probTVDist_multivariateGaussian_same_mean_le_kl_bound` and
    `Papers.arxiv_2503_11099.probTVDist_multivariateGaussian_std_le_kl_bound`:
    prove the repaired equal-mean and standard-reference specializations (using
    $\mathrm{tr}(\Sigma_1) - n - \ln \det \Sigma_1$).
  - Downstream proofs in `Papers/arxiv_2503_11099/ApproximateDiagonalization.lean` use these
    repaired bounds to establish `approxDiagReduce_error_bound`.
