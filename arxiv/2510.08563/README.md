# Where Have All the Kaczmarz Iterates Gone? (`arXiv:2510.08563`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, theorems, corollaries, and remarks from
Sections 1–4 of El Houcine Bergou, Soumia Boucherouite, Aritra Dutta, Xin Li, and Anna Ma,
*"Where Have All the Kaczmarz Iterates Gone?"* (`arXiv:2510.08563v1`).

## Formalization Notes

Formalized source: `arXiv:2510.08563v1` (submitted 2025-10-09; main TeX
`Final_SIMAX_Submission_2025.tex`).

### 1. Missing Consistency Hypothesis in Theorem 2.1

- **Source location**: `Final_SIMAX_Submission_2025.tex`, Section 2, Theorem 2.1 (lines 406–412),
  together with the transitional sentence and Theorem 2.2 (lines 414–433).
- **Note**: The introductory paragraph of Section 2 (line 361) adopts the
  perspective of choosing a consistent system `A x = b` and setting `E = \widetilde{A} - A` and
  `\epsilon = \widetilde{b} - b`. However, the displayed statement of Theorem 2.1 (lines 407–411)
  writes *"for any $A \in \mathbb{R}^{m \times n}$ and any $b \in \mathbb{R}^m$"* without repeating
  the assumption that `A x = b` is consistent. Theorem 2.1 has no separate proof block;
  instead, lines 414–415 state that it follows from Theorem 2.2 (lines 418–425), whose proof
  (lines 427–433) substitutes `A := \widetilde{A}` and `b := \widetilde{A} x_* = A x_*` into
  Theorem 3.1 of Bergou et al. (2024) (restated as Theorem 1.3). Specializing Theorem 2.2 at
  `x_* = x_{\mathrm{LS}}` reduces
  `\widetilde{A} x_{\mathrm{LS}} - \widetilde{b} = (E x_{\mathrm{LS}} - \epsilon) +
  (A x_{\mathrm{LS}} - b)` to `E x_{\mathrm{LS}} - \epsilon` only when `A x_{\mathrm{LS}} = b`
  (consistency of `A x = b`). When `A x = b` is inconsistent, `A x_{\mathrm{LS}} \neq b`, so the
  horizon term `\|\widetilde{A} x_{\mathrm{LS}} - \widetilde{b}\|^2 / \widetilde{\sigma}_{\min}^2`
  in Theorem 2.2 differs from `\|E x_{\mathrm{LS}} - \epsilon\|^2 / \widetilde{\sigma}_{\min}^2` by
  the missing residual `A x_{\mathrm{LS}} - b`.
- **Lean counterexample**: In [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean), the theorem
  `exists_counterexample_unguarded_doublyNoisy_x0` constructs an explicit `3 × 2` full-column-rank
  system `(A_tilde, b_tilde)` and an inconsistent `(A, b)` satisfying all non-degeneracy
  properties (`A ≠ 0`, `A_tilde ≠ 0`, every row nonzero, injective linear maps, `A_tilde - A ≠ 0`,
  `b_tilde - b ≠ 0`, inconsistent `(A_tilde, b_tilde)`) with `E x_{\mathrm{LS}} - \epsilon = 0`
  and `x₀ = x_{\mathrm{LS}}`. At `k = 1`, the right-hand side of the displayed bound vanishes while
  the expected squared error is strictly positive (`not_forall_expected_norm_sq_sub_leastSquaresSol_le`).
- **Amended and unconditional Lean statements**:
  - `expected_norm_sq_sub_leastSquaresSol_of_isConsistent` (and `_tight`) in
    [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) restores the bound under the explicit
    consistency hypothesis `IsConsistent A b`.
  - `expected_norm_sq_sub_leastSquaresSol_unconditional` establishes the valid unconditional
    bound for arbitrary `A` and `b` by retaining `A.toEuclideanLin (leastSquaresSol A b) - b`
    inside the horizon numerator.

## Source & Attribution

- **Title**: *Where Have All the Kaczmarz Iterates Gone?*
- **Author(s)**: El Houcine Bergou, Soumia Boucherouite, Aritra Dutta, Xin Li, Anna Ma
- **Copyright**: Copyright © 2025 El Houcine Bergou, Soumia Boucherouite, Aritra Dutta, Xin Li, Anna Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08563v1 (`arXiv:2510.08563v1`, submitted 2025-10-09; main TeX `Final_SIMAX_Submission_2025.tex`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled theorems, corollaries, remarks, and ball-inclusion claims
  across Sections 1–4 of `Final_SIMAX_Submission_2025.tex` are formalized inside
  `namespace Papers.arxiv_2510_08563` using standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Section 5 (`Numerical results`) reports empirical experiments on synthetic and
  LIBSVM datasets and contains no formal mathematical theorems.
- **Statement clarification**: As recorded in `## Formalization Notes`, the displayed statement of
  Theorem 2.1 omits the section-level consistency hypothesis `IsConsistent A b` in its universal
  quantifier; the formalization provides the repaired consistent theorem, the unconditional
  generalization retaining `A x_LS - b`, and a compiling `3 × 2` full-column-rank counterexample
  to the unguarded statement.

## Module & Theorem Mapping

| Source Location | Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1.1 (Notations), Equations (2)–(3) | RK step, row-norm sampling measure, projections `v^r`, `v^n`, Frobenius norm, scaled condition number | `rowVec`, `leastSquaresSol`, `rowSpace`, `nullSpace`, `rowProj`, `nullProj`, `frobeniusNorm`, `scaledCondNumber`, `rkStep`, `rkMeasure`, `rkTrajectory`, `sum_rkRowProb_norm_rkStep_error_sq_le`, `sum_rkRowProb_inner_rkStep_error` | [`Defs.lean`](Papers/arxiv_2510_08563/Defs.lean) |
| Section 1, Theorem 1.1 | Strohmer–Vershynin consistent full-column-rank exponential convergence | `existsUnique_toEuclideanLin_eq_of_injective`, `strohmer_vershynin_expected_norm_sq_le`, `strohmer_vershynin_tendsto_expected_norm_sq`, `strohmer_vershynin_tendsto_expected_iterate` | [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) |
| Section 1, Theorem 1.2 | Zouzias–Freris RHS-noisy convergence | `zouzias_freris_expected_norm_sq_le`, `zouzias_freris_inconsistent_expected_norm_sq_le` | [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) |
| Section 1, Theorem 1.3 | Bergou et al. doubly noisy convergence (`x₀ - x_LS ∈ range(A_tildeᵀ)`) | `bergou_expected_norm_sq_sub_leastSquaresSol_le` | [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) |
| Section 2, Theorem 2.1 | Arbitrary initialization bound relative to `x_LS` (repaired + unconditional + counterexample) | `expected_norm_sq_sub_leastSquaresSol_of_isConsistent`, `expected_norm_sq_sub_leastSquaresSol_of_isConsistent_tight`, `expected_norm_sq_sub_leastSquaresSol_unconditional`, `exists_counterexample_unguarded_doublyNoisy_x0`, `not_forall_expected_norm_sq_sub_leastSquaresSol_le` | [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) |
| Section 2, Theorem 2.2 | Master arbitrary-reference-point doubly noisy bound | `expected_norm_sq_sub_nullProj_sub_rowProj_le_tight`, `expected_norm_sq_sub_nullProj_sub_rowProj_le` | [`ReferencePoints.lean`](Papers/arxiv_2510_08563/ReferencePoints.lean) |
| Section 3, Theorem 3.1 | Steinerberger consistent full-column-rank directional expectation | `steinerberger_of_isRightSingularPair`, `steinerberger_rightSingularVec` | [`SingularVectors.lean`](Papers/arxiv_2510_08563/SingularVectors.lean) |
| Section 3, Theorem 3.2 | Exact directional expectation along singular vectors in doubly noisy RK | `expected_inner_sub_of_isSingularTriple`, `expected_inner_sub_rightSingularVec` | [`SingularVectors.lean`](Papers/arxiv_2510_08563/SingularVectors.lean) |
| Section 3, Remark 1 & Corollary 3.3 | Low-rank consistent Steinerberger identity | `steinerberger_extended_of_isRightSingularPair`, `steinerberger_extended_rightSingularVec` | [`SingularVectors.lean`](Papers/arxiv_2510_08563/SingularVectors.lean) |
| Section 3, Corollary 3.4 | Euclidean norm bound for the expected RK iterate | `rkExpectedIterate`, `norm_expected_rkTrajectory_sub_le`, `norm_rkExpectedIterate_sub_le` | [`SingularVectors.lean`](Papers/arxiv_2510_08563/SingularVectors.lean) |
| Section 3, Remark 2 | Jensen inequality, two bound dominance regimes, common asymptotic horizon | `norm_expected_rkTrajectory_sub_le_sqrt_expected_norm_sq`, `sqrt_rms_bound_le_mean_bound_of_init_le_two_horizon`, `mean_bound_le_sqrt_rms_bound_of_two_horizon_le`, `tendsto_rms_and_mean_bounds_horizon` | [`SingularVectors.lean`](Papers/arxiv_2510_08563/SingularVectors.lean) |
| Section 4.1–4.2 (ball-inclusion bounds) | Expected iterate convergence, cluster-point ball intersection inclusions | `tendsto_rkExpectedIterate`, `expectedClusterPoints_subset_iInter_consistentRefSet`, `l2ClusterPoints_subset_iInter_consistentRefSet`, `eventually_expected_norm_sq_lt_consistentHorizonRadius`, `expectedClusterPoints_subset_iInter_refBalls`, `l2ClusterPoints_subset_iInter_refBalls`, `eventually_expected_norm_sq_lt_refHorizonRadius` | [`BoundingBalls.lean`](Papers/arxiv_2510_08563/BoundingBalls.lean) |
| Section 4.1, Theorem 4.1 | Existence and characterization of residual-minimizing consistent systems | `exists_isConsistent_leastSquaresSol_eq`, `IsConsistentResidualMinimizer`, `exists_isConsistentResidualMinimizer`, `smallest_ball_of_isConsistentResidualMinimizer`, `isConsistentResidualMinimizer_iff` | [`BoundingBalls.lean`](Papers/arxiv_2510_08563/BoundingBalls.lean) |
| Section 4.1, Corollary 4.2 | Minimum radius and unique ball center over `K(x₀)` | `consistentRefSet_nonempty`, `isLeast_consistentHorizonRadius`, `consistentHorizonRadius_eq_min_iff_leastSquaresSol_eq` | [`BoundingBalls.lean`](Papers/arxiv_2510_08563/BoundingBalls.lean) |
| Section 4.2, Corollary 4.3 | Minimum radius, minimizer family, and cross-family ball equality | `isLeast_refHorizonRadius`, `refHorizonRadius_eq_min_iff`, `center_eq_of_refHorizonRadius_eq_min`, `smallest_ball_eq_across_families` | [`BoundingBalls.lean`](Papers/arxiv_2510_08563/BoundingBalls.lean) |
| Joint domain non-vacuity check | Rank-deficient doubly noisy `3 × 3` witness | `exists_rank_deficient_doubly_noisy_witness` | [`BoundingBalls.lean`](Papers/arxiv_2510_08563/BoundingBalls.lean) |
