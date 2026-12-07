# Randomised Postiterations for Calibrated BayesCG

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`randomised_postiterations.tex`, `arXiv:2504.04247v2`) during
formalization in Lean 4, together with the corrected formulations and counterexamples verified
in `Papers/arxiv-2504.04247/`.

### 1. Null Space of the Inverse-Prior BayesCG Posterior Covariance (Theorem 2.5, Section 2.1, line 187)

- **Compiled statement (`arXiv:2504.04247v2`)**: Theorem 2.5 states
  that under the inverse prior $\Sigma_0 = A^{-1}$ and $m \le d$, the BayesCG posterior
  covariance $\Sigma_m = A^{-1} - S_m (S_m^\top A S_m)^{-1} S_m^\top$ has rank $d - m$ and
  null space $\ker(\Sigma_m) = K_m(A, r_0)$ (spanned by $s_1, \dots, s_m$).
- **Note**: For any search direction $s_k \in K_m(A, r_0)$,
  $$\Sigma_m (A s_k) = s_k - S_m (S_m^\top A S_m)^{-1} (S_m^\top A s_k) = s_k - s_k = 0,$$
  whereas $\Sigma_m s_k = A^{-1} s_k - S_m (S_m^\top A S_m)^{-1} S_m^\top s_k$ need not vanish
  when $A$ is not a scalar multiple of the identity. Thus $\ker(\Sigma_m A) = K_m(A, r_0)$, while
  the null space of $\Sigma_m$ itself is the $A$-image $A\,K_m(A, r_0)$.
- **Formalized repair and counterexample (`Papers/arxiv-2504.04247/Directions.lean`)**:
  - `ker_invPriorPosteriorCov` proves
    `LinearMap.ker (invPriorPosteriorCov A (dirMatrixOfSeq (invPriorDir A b x₀) m)).toEuclideanLin = (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m).map A.toEuclideanLin`.
  - `exists_ker_invPriorPosteriorCov_ne_krylovSubspace` constructs an explicit counterexample
    ($d = 2$, $m = 1$, $A = \mathrm{diag}(1, 2)$, $b = (1, 2)^\top$, $x_0 = 0$) in which
    $\ker(\Sigma_1) \neq K_1(A, r_0)$.

### 2. Squaring of Diagonal Entries in $\bar{\Psi}_m$ (Theorem 2.7 & Theorem 2.11, Section 2.3, lines 279–289 & 327–334)

- **Compiled statement (`arXiv:2504.04247v2`)**: Theorem 2.7 (lines
  279–289) and the proof of Theorem 2.11 (lines 327–334) write the
  posterior covariance as $\Sigma_m = \bar{V}_m \bar{\Psi}_m \bar{V}_m^\top$ with
  $\bar{\Psi}_m = \mathrm{diag}(\psi_{m+1}, \dots, \psi_d)$ using unsquared entries
  $\psi_i = \langle r_{i-1}, r_{i-1} \rangle / \langle s_i, A s_i \rangle^{1/2}$ (1-indexed).
- **Note**: By Theorem 2.8 (line 293) and the subsequent
  remark (lines 305–307), the prior diagonal weights satisfy $\phi_i = \psi_i^2$, so the
  posterior covariance scaling matrix is
  $\bar{\Psi}_m = \mathrm{diag}(\psi_{m+1}^2, \dots, \psi_d^2)$. With unsquared entries
  $\mathrm{diag}(\psi_{m+1}, \dots, \psi_d)$, neither $\mathrm{tr}(A \Sigma_m) = \|x - x_m\|_A^2$
  (Theorem 2.8) nor $(x_m - x)^\top \Sigma_m^\dagger (x_m - x) = d - m$
  (Theorem 2.11) holds in general.
- **Formalized repair and counterexample (`Papers/arxiv-2504.04247/KrylovPrior.lean`)**:
  - `perpPsiMat`, `reid_posterior_mean_and_cov_eq`, `trace_A_mul_reidPosteriorCov_eq_energyNorm_sq`,
    and `zStatistic_reidPosterior_eq` formalize the exact formulas with squared entries $\psi_k^2$.
  - `exists_reidPosterior_diag_psi_not_trace_or_z` constructs an explicit counterexample
    ($d = 2$, $m = 1$, $0 < m < d$, $A = \mathrm{diag}(1, 4) \neq I_2$, $x = (1, 1)^\top$,
    $x_0 = 0$, full Krylov grade $2$, where $\psi_2 = 6/\sqrt{65}$ and $\psi_2^2 = 36/65$) showing
    $\mathrm{tr}(A \Sigma_{\mathrm{unsquared}}) = \psi_2 \neq \psi_2^2 = \|x - x_1\|_A^2$ and
    $Z_{\mathrm{unsquared}}(x) = \psi_2 \neq 1 = d - m$.

### 3. Sign of the Perturbation Mean in Section 3.1.1 Prose (line 485)

- **Compiled statement (`arXiv:2504.04247v2`)**: The prose at line 485 of
  `randomised_postiterations.tex` writes $e_k \sim \mathcal{N}(-\psi_k, \psi_k^2)$ when
  relating the online update to Definition 3.1.
- **Note**: Algorithm 2 (line 459)
  computes $\tilde{x}_k = \tilde{x}_{k-1} + \alpha_k (z_k + 1) s_k$ with $z_k \sim \mathcal{N}(0, 1)$,
  and line 490 writes $\alpha_k (z_k + 1) s_k = \psi_k (z_k + 1) v_k$, which corresponds to
  $e_k = \psi_k (z_k + 1) \sim \mathcal{N}(+\psi_k, \psi_k^2)$ (matching
  $\bm{e} \sim \mathcal{N}(\bar{\bm{\psi}}_m, \bar{\Psi}_m)$ in Definition 3.1).
  Using $e_k \sim \mathcal{N}(-\psi_k, \psi_k^2)$ shifts the
  conditional mean of each step by $-2 \psi_k v_k$.
- **Formalized repair and counterexample (`Papers/arxiv-2504.04247/RandomisedPostiterations.lean`)**:
  - `rpiStepMeanUpdate`, `rpiStepMeanUpdate_eq_normDir`, and `rpiFullRun_meanLaw_eq_randomisedPosterior`
    formalize Algorithm 2 with $+\psi_k (z_k + 1)$ and prove
    exact distributional equality to `randomisedPosteriorMeanLaw`.
  - `exists_rpiStep_neg_psi_mean_ne` exhibits an explicit postiteration instance ($d = 2$,
    $m = 1$, 1-based step $k = 2 > m$ at 0-based index `1`, $A = \mathrm{diag}(1, 4) \neq I_2$,
    $b = (1, 4)^\top$, $x_0 = 0$, $\tilde{x}_1 = x_1$, full Krylov grade $2$) where the
    conditional pushforward laws under $z + 1$ and $z - 1$ differ because their projections along
    $A v_2$ have means differing by $\pm \psi_2 \neq 0$.

## Source & Attribution

- **Title**: *Randomised Postiterations for Calibrated BayesCG*
- **Author(s)**: Niall Vyas, Disha Hegde, Jon Cockayne
- **Copyright**: Copyright © 2025 Niall Vyas, Disha Hegde, Jon Cockayne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04247 (`arXiv:2504.04247v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization of the mathematical definitions, algorithms, theorems,
propositions, and corollaries of Vyas, Hegde, and Cockayne (`arXiv:2504.04247v2`), developed in
Lean 4 (`namespace Papers.arxiv_2504_04247`) under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Covered mathematical scope**: All definitions, algorithms, lemmas, propositions, theorems,
  and corollaries in Sections 2–4 (Sections 2.1, 2.2, 2.3, 3, and 4) of
  `randomised_postiterations.tex` (`arXiv:2504.04247v2`),
  including the BayesCG Gaussian conditioning theorem, inverse-prior simplification, Krylov
  grade almost-sure full-rank theorem, Conjugate Gradient direction orthogonality and posterior
  support characterization, $\chi^2$-calibration definitions, Reid et al.'s Krylov prior
  posterior and non-calibration theorem, the randomised postiteration distribution, the
  perturbation law theorem, $\chi^2$-calibration of the randomised posterior and its prior
  independence, the online postiteration algorithm (Algorithm 2) and its two-tolerance
  truncation, Simulation-Based Calibration (SBC) Probability Integral Transform (PIT)
  uniformity (Algorithm 3), and the linear inverse-problem marginal Gaussian likelihood.
- **Empirical / numerical figures**: Empirical simulation plots and benchmark runtime curves
  in Section 4 are non-theorem experimental illustrations; the
  underlying mathematical validation criterion (SBC PIT uniformity) and inverse-problem
  likelihood model are formalized directly.

## Module Map

- `Papers/arxiv-2504.04247.lean`: Top-level umbrella module exporting the entire formalization.
- `Papers/arxiv-2504.04247/BayesCG.lean`: BayesCG linear information operator, Gaussian
  conditioning (Eq. (1)), inverse-prior specialization
  (Eq. (2)), Krylov subspaces and grades, and almost-sure full
  Krylov grade under $\mathcal{N}(x_0, A^{-1})$ when $A \succ 0$ has simple spectrum.
- `Papers/arxiv-2504.04247/Directions.lean`: BayesCG search directions
  (Definitions 2.1 and 2.2), standard Conjugate Gradient
  (`cgIterateSeq`, `cgResidualSeq`, `cgDirSeq`, `cgAlgorithm`, Algorithm 1),
  $A$-orthogonality and Krylov span (Theorem 2.3), and posterior
  covariance rank and null space (Theorem 2.5).
- `Papers/arxiv-2504.04247/KrylovPrior.lean`: Deterministic and randomised $\chi^2$-calibration
  (Definition 2.6), Gaussian Krylov priors, $A$-orthonormal directions
  $V_m = S_m (S_m^\top A S_m)^{-1/2}$, Reid et al.'s scaling $\psi_k$, Krylov posterior
  mean, covariance rank $d - m$, and formula (Theorem 2.7), energy-norm trace
  identity (Theorem 2.8), Moore-Penrose pseudoinverse factorization, and
  non-calibration of the deterministic Krylov posterior (Theorem 2.11).
- `Papers/arxiv-2504.04247/RandomisedPostiterations.lean`: Exact solution decomposition,
  randomised posterior mean law (Definition 3.1), canonical left square
  root $L_m = \bar{V}_m \bar{\Psi}_m^{1/2}$ and general perturbation law
  (Theorem 3.2), $\chi^2$-calibration of the randomised posterior
  (Corollary 3.3) and prior independence (Remark `"Calibration, for what measure?"`,
  Sec. 4.1.1, line 575), online postiteration updates and two-tolerance truncation
  (Algorithm 2, Section 3.1.1), SBC PIT
  uniformity (Algorithm 3), the inverse-problem marginal likelihood (Section 4.2),
  and a non-scalar $d = 2, m = 1$ joint non-vacuity witness.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2504.04247v2`) | Lean Declaration (`Papers.arxiv_2504_04247`) | Module |
|:--- |:--- |:--- |
| Sec. 2.1 (Eq. (1)), BayesCG posterior | `bayesPosteriorMean`, `bayesPosteriorCov`, `bayesPosterior`, `bayesPosterior_eq_condGaussian_at_obs` | `BayesCG` |
| Sec. 2.1 (Eq. (2)), $\Sigma_0 = A^{-1}$ | `invPriorPosteriorMean`, `invPriorPosteriorCov`, `invPriorPosterior`, `bayesPosterior_inv` | `BayesCG` |
| Sec. 2.1 (line 169), full Krylov grade a.s. | `Module.End.krylovSubspace`, `Module.End.krylovGrade`, `finrank_krylovSubspace_of_krylovGrade_eq`, `ae_krylovGrade_invPrior` | `BayesCG` |
| Def. 2.1, Def. 2.2 | `bayesDir`, `invPriorDir`, `bayesDir_inv_eq_invPriorDir` | `Directions` |
| Alg. 1, standard CG | `cgIterateSeq`, `cgResidualSeq`, `cgDirSeq`, `cgStopIndex`, `cgAlgorithm`, `cgAlgorithm_residual_lt` | `Directions` |
| Thm. 2.3 | `invPriorDir_aOrtho`, `span_invPriorDir_eq_krylovSubspace` | `Directions` |
| Thm. 2.5 | `rank_invPriorPosteriorCov`, `ker_invPriorPosteriorCov`, `exists_ker_invPriorPosteriorCov_ne_krylovSubspace` | `Directions` |
| Def. 2.6, $\chi^2$-calibration | `zStatistic`, `IsChiSquaredCalibrated`, `IsRandomisedChiSquaredCalibrated`, `rank_reidPosteriorCov` | `KrylovPrior` |
| Sec. 2.3 (line 272), $V_m = S_m (S_m^\top A S_m)^{-1/2}$ | `normDirSeq`, `normDirMatrix`, `perpDirMatrix`, `normDirMatrix_eq_dirMatrix_mul_cfc_sqrt_inv` | `KrylovPrior` |
| Thm. 2.7 (Reid et al. 2020) | `reidPosteriorMean`, `reidPosteriorCov`, `reidPosterior`, `reidPosteriorMean_eq_add_normDirMatrix_mul_transpose`, `reid_posterior_mean_and_cov_eq` | `KrylovPrior` |
| Thm. 2.8 (Reid et al. 2020) | `reidPsi`, `trace_A_mul_reidPosteriorCov_eq_energyNorm_sq` | `KrylovPrior` |
| Thm. 2.11 | `pinv_perpDirMatrix_mul_diag_mul_transpose`, `zStatistic_reidPosterior_eq`, `not_isChiSquaredCalibrated_reidPosterior` | `KrylovPrior` |
| Def. 3.1 | `randomisedPosteriorMeanLaw`, `randomisedPosteriorMeanLaw_eq_multivariateGaussian` | `RandomisedPostiterations` |
| Thm. 3.2 | `canonicalLeftSqrt`, `pinv_canonicalLeftSqrt`, `thm_perturbation` | `RandomisedPostiterations` |
| Cor. 3.3 & Remark `"Calibration, for what measure?"` (Sec. 4.1.1, line 575) | `pinv_self_mul_transpose_eq`, `corr_calibration_pointwise`, `corr_calibration`, `corr_calibration_invPrior` | `RandomisedPostiterations` |
| Alg. 2 & Sec. 3.1.1 | `rpiStepMeanUpdate`, `rpiStepMeanLaw`, `rpiPostiterMeanLaw`, `rpiFullRun_meanLaw_eq_randomisedPosterior`, `rpiTruncatedMeanLaw`, `rpiTruncatedMeanLaw_eq_dirac_cgAlgorithm_of_eq` | `RandomisedPostiterations` |
| Alg. 3 (line 534), SBC PIT | `sbcPitStatistic`, `sbcPitStatistic_hasLaw_uniform`, `sbcPitStatistic_randomisedPosterior_hasLaw_uniform` | `RandomisedPostiterations` |
| Sec. 4.2 (line 652), likelihood | `inverseProblemLikelihoodCov`, `inverseProblemLikelihood`, `posDef_inverseProblemLikelihoodCov` | `RandomisedPostiterations` |
| Non-scalar joint non-vacuity witness ($d=2, m=1$) | `exists_nondegenerate_bayesCG_calibration_witness` | `RandomisedPostiterations` |
