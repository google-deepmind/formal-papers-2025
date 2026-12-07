# Covariance matrix estimation in the singular case using regularized Cholesky factor

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, derivations, and optimality results in Olivier
Besson, *"Covariance matrix estimation in the singular case using regularized Cholesky factor"*
(`arXiv:2505.16302v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Notes on typographical discrepancies between the compiled source preprint
`reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`) and the
formalized definitions and statements.

### 1. Missing Transpose on `H₁₁` in the Rightmost Block Matrix of Equation (18)

- **Source location**: `reg_chol_singular_arxiv.tex`
  (`arXiv:2505.16302v2`), Section 2.4 (`\subsection{Practical scheme}`), equation (18) (line 171).
- **Description**: In the text immediately preceding equation (18) (line 169), the practical
  covariance matrix estimator is defined as `Π H̃ D H̃ᵀ Πᵀ`, where
  `H̃ = [[H₁₁, 0], [H₂₁, α I_{p-n}]]` (equation (17)) and `H₁₁` is lower triangular with positive
  diagonal entries. In the displayed block-matrix expansion of equation (18), the rightmost block
  factor is printed as
  `[[H₁₁, H₂₁ᵀ], [0, α I_{p-n}]]`
  rather than `H̃ᵀ = [[H₁₁ᵀ, H₂₁ᵀ], [0, α I_{p-n}]]`, omitting the transpose on `H₁₁`.
- **Counterexample**: When `n ≥ 2` and `H₁₁` has nonzero strictly lower-triangular entries that do
  not commute with `H₁₁ D₁`, replacing `H₁₁ᵀ` by `H₁₁` in the rightmost block factor produces a
  matrix that is not symmetric (and hence not positive definite). In
  [`Papers/arxiv-2505.16302/PracticalEstimator.lean`](Papers/arxiv_2505_16302/PracticalEstimator.lean),
  `Papers.arxiv_2505_16302.literal_eq18_not_isSymm_three_two` constructs an explicit `n = 2`,
  `p = 3` (`3 × 2` full-column-rank data matrix) instance where the literal un-transposed product
  `M` has `M 1 2 = 129 / 25 ≠ 0 = M 2 1`, proving `¬ M.IsSymm` and `¬ M.PosDef`.
- **Formalized statement**: `Papers.arxiv_2505_16302.practicalCovEstimator` in
  [`Papers/arxiv-2505.16302/PracticalEstimator.lean`](Papers/arxiv_2505_16302/PracticalEstimator.lean) uses the intended
  transpose `H̃ᵀ` matching `Π H̃ D H̃ᵀ Πᵀ` and equation (2), and proves symmetry
  (`practicalCovEstimator_symm`) and positive definiteness (`practicalCovEstimator_posDef`) for
  all `0 < n ≤ p`.

## Source & Attribution

- **Title**: *Covariance matrix estimation in the singular case using regularized Cholesky factor*
- **Author(s)**: Olivier Besson
- **Copyright**: Copyright © 2025 Olivier Besson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16302 (`arXiv:2505.16302v2`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical mathematical statements and derivations in Section 2
(Subsections 2.1–2.4, equations (1)–(18)) of `reg_chol_singular_arxiv.tex`
(`arXiv:2505.16302v2`) under standard Lean axioms, together with concrete finite-dimensional
witnesses verifying positive definiteness and clarifying a typographical transpose omission in
equation (18) (detailed in `## Formalization Notes`). Section 3 reports empirical Monte Carlo simulation figures
comparing estimators across condition numbers and spectral shapes, which are outside the analytical
theorem scope.

## Module Map (`namespace Papers.arxiv_2505_16302`)

- [`Papers/arxiv-2505.16302.lean`](Papers/arxiv_2505_16302/): root export module.
- [`Papers/arxiv-2505.16302/BlockCholesky.lean`](Papers/arxiv_2505_16302/BlockCholesky.lean): `(n, p - n)` block matrix
  algebra, partial Cholesky factor `G = [G₁₁; G₂₁]` and outer product `S = G Gᵀ` (eq. (1)), block
  Cholesky decomposition `Σ = L Lᵀ` and Schur complement `Σ₂₂ - Σ₂₁ Σ₁₁⁻¹ Σ₁₂ = L₂₂ L₂₂ᵀ`
  (eqs. (4)–(5)), exponential trace `etr`, squared Frobenius norm, and Stein's loss `L(Σ̂, Σ)`
  (eq. (3)).
- [`Papers/arxiv-2505.16302/SteinLoss.lean`](Papers/arxiv_2505_16302/SteinLoss.lean): augmented Cholesky estimator
  `Σ̂ = G̃ D G̃ᵀ` and positive definiteness (eq. (2)), equivalence between Stein's loss and centered
  multivariate Gaussian Kullback–Leibler divergence `L(Σ̂, Σ) = 2 D_KL(N(0, Σ̂) ‖ N(0, Σ)) + p`
  (eq. (3)), block inverse decomposition `L⁻¹ G̃` and additive loss splitting (eqs. (8)–(10)), and
  closed-form finite-sample optimum (FSOPT) weights `d₁,ⱼ = (gⱼᵀ Σ⁻¹ gⱼ)⁻¹` with global optimality
  and uniqueness (eqs. (11)–(12)).
- [`Papers/arxiv-2505.16302/LikelihoodIdentifiability.lean`](Papers/arxiv_2505_16302/LikelihoodIdentifiability.lean):
  Schur-complement and block Cholesky factorizations of the Gaussian covariance likelihood factor
  `|Σ|^{-n/2} etr(-½ Σ⁻¹ S)` (eq. (6)), unique profile maximizer `(L₁₁*, L₂₁*) = (n⁻¹/² G₁₁, n⁻¹/² G₂₁)`
  (eq. (7)), and unboundedness / non-identifiability of `L₂₂` when `n < p`.
- [`Papers/arxiv-2505.16302/SingularWishartOracle.lean`](Papers/arxiv_2505_16302/SingularWishartOracle.lean): singular
  Wishart congruence `S =ᵈ L W̄ Lᵀ`, Srivastava's singular Bartlett decomposition for `W̄ = Ḡ Ḡᵀ`
  with independent entries `Ḡᵢⱼ ~ N(0, 1)` (`i > j`) and `Ḡⱼⱼ² ~ χ²_{n - j}`, expected quadratic
  trace and log-determinant identities, Stein's risk formula (eqs. (13)–(16)), and global optimality
  and uniqueness of the Oracle weights `d₁,ⱼ = (p + n - 2j - 1)⁻¹`.
- [`Papers/arxiv-2505.16302/PracticalEstimator.lean`](Papers/arxiv_2505_16302/PracticalEstimator.lean): sorted-diagonal
  column-pivoted QR and row-pivoted partial Cholesky factorization `Xᵀ Π = Q Hᵀ` with positive
  decreasing diagonal entries, automatic regularization parameters `α = H₁₁(n, n)` and
  `β = (p - n + 1)⁻¹`, practical covariance estimator `Σ̂ = Π H̃ D H̃ᵀ Πᵀ` (eqs. (17)–(18)),
  positive definiteness, closed-form determinant, concrete `3 × 2` (`n = 2`, `p = 3`) witness, and
  counterexample for the missing transpose in the printed display of equation (18).

## Key Formalized Results

- **Schur complement & block Cholesky** (`BlockCholesky.lean`):
  `cholesky_mul_transpose_blocks`, `schurComplement_cholesky_mul_transpose`.
- **Stein's loss, KL divergence & FSOPT optimality** (`SteinLoss.lean`):
  `steinLoss_eq_two_mul_toReal_klDiv_add`, `card_le_steinLoss`, `steinLoss_eq_card_iff`,
  `steinLoss_augmentedCholeskyEstimator`, `steinLoss_fsopt_le`, `steinLoss_eq_fsopt_iff`.
- **Likelihood factorization & non-identifiability** (`LikelihoodIdentifiability.lean`):
  `gaussianCovLikelihoodFactor_eq_schur`, `gaussianCovLikelihoodFactor_eq_block_cholesky`,
  `gaussianCovLikelihoodFactor_le_profileMax`, `gaussianCovLikelihoodFactor_eq_profileMax_iff`,
  `exists_profileMax_gt_of_lt`.
- **Singular Wishart Bartlett decomposition & Oracle optimality** (`SingularWishartOracle.lean`):
  `map_partialCholeskyGram_singularBartlettMeasure`, `singularBartlettMeasure_coord_laws`,
  `steinLoss_augmentedCholeskyEstimator_congruence`, `integral_trace_partialCholeskyFactor_diag`,
  `integral_log_det_bartlett`, `steinRisk_augmentedCholeskyEstimator`, `steinRisk_oracle_le`,
  `steinRisk_eq_oracle_iff`.
- **Practical pivoted Cholesky estimator** (`PracticalEstimator.lean`):
  `exists_sorted_cpqr_factorization`, `exists_pivoted_partialCholeskyFactor`,
  `practicalCovEstimator_posDef`, `det_practicalCovEstimator`, `steinLoss_practicalCovEstimator`,
  `practicalCovEstimator_witness_three_two`.
