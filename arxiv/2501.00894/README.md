# A stronger Sylvester's criterion for positive semidefinite matrices (`arXiv:2501.00894v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mingrui Zhang and Peng Ding, *"A stronger Sylvester's criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`). All definitions, theorems, propositions, lemmas, and examples are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2501_00894`.

## Formalization Notes

The notes below record statement discrepancies observed between the compiled preprint source `sylvester.tex` (`arXiv:2501.00894v1`, Mingrui Zhang and Peng Ding, *"A stronger Sylvester's criterion for positive semidefinite matrices"*) and the formal mathematical statements proved in Lean 4.

### 1. Section 2.3, Line 346 (`X_{2,2} = 0` edge-case determinant condition for `4 × 4` PSD matrices)

- **Source location**: `sylvester.tex`, Section 2.3, line 346 (`arXiv:2501.00894v1`).
- **Source statement**: For a $4 \times 4$ symmetric matrix $X$ with $X_{2,2} = 0$ and zero second row and column ($X_{2,i} = X_{i,2} = 0$ for $1 \le i \le 4$), the text states that $X_{1,4}$ must satisfy $\det(X) \ge 0$ when $X_3 \neq 0$, and $\det(X_{\{1,4\},\{1,4\}}) \ge 0$ when $\det(X_{2:3,2:3}) = 0$.
- **Note**: Because $X_{2,2} = 0$ and the second row and column vanish, $\det(X) = 0$ and $\det(X_{2:3,2:3}) = 0$ hold identically regardless of $X_{3,3}$ and $X_{1,4}$. Interpreting $X_3$ as $X_{3,3}$, the condition $\det(X) \ge 0$ is vacuous and accepts non-PSD matrices.
- **Counterexample**: In [`Elementwise.lean`](Papers/arxiv_2501_00894/Elementwise.lean), `sec23EdgeCaseCounterexample` ($X = \mathrm{diag}(1, 0, 1, 1) + 2(E_{1,4} + E_{4,1})$, 0-indexed `E_{0,3} + E_{3,0}`) is symmetric with $X_{2,2} = 0$, zero second row/column, $X_{3,3} = 1 \neq 0$, $\det(X) = 0 \ge 0$, and $\det(X_{2:3,2:3}) = 0$, yet `not_posSemidef_sec23EdgeCaseCounterexample` proves it is not PSD because $\det(X_{\{1,3,4\},\{1,3,4\}}) = -3 < 0$.
- **Formalized statement**: Applying Theorem 2 to the $3 \times 3$ submatrix $X_{\{1,3,4\},\{1,3,4\}}$ yields the repaired characterization `posSemidef_fin4_zero_one_elementwise_iff` in [`Elementwise.lean`](Papers/arxiv_2501_00894/Elementwise.lean): given $X_{1,1}, X_{3,3}, X_{4,4} \ge 0$, $\det(X_{\{1,3\},\{1,3\}}) \ge 0$, and $\det(X_{3:4,3:4}) \ge 0$, $X$ is PSD if and only if $\det(X_{\{1,3,4\},\{1,3,4\}}) \ge 0$ when $X_{3,3} \neq 0$, and $\det(X_{\{1,4\},\{1,4\}}) \ge 0$ when $X_{3,3} = 0$.

### 2. Section 3, Example 3, Lines 398 and 407 (Sign and factor of `2` in quadratic root intervals for `x_2`)

- **Source location**: `sylvester.tex`, Section 3, Example 3, lines 398 and 407 (`arXiv:2501.00894v1`).
- **Source statement**: After deriving the exact bivariate polynomials
  $$\det(Y) = -0.36 x_1^2 - 0.64 x_2^2 - 0.16 x_1 x_2 + 0.448 x_1 + 0.896 x_2 - 0.3136,$$
  $$\det(Z) = -0.75 x_1^2 - 0.64 x_2^2 + 0.2 x_1 x_2 + 0.72 x_1 + 0.468 x_2 - 0.2104,$$
  line 398 states that $\det(Y) > 0$ gives $x_2 \in \left(\frac{(0.16 x_1 - 0.896) - \sqrt{0.224(-x_1^2 + 0.96 x_1)}}{1.28}, \frac{(0.16 x_1 - 0.896) + \sqrt{0.224(-x_1^2 + 0.96 x_1)}}{1.28}\right)$, and line 407 states that $\det(Z) > 0$ gives $x_2 \in \left(\frac{(-0.2 x_1 - 0.468) - \sqrt{0.47(-x_1^2 + 1.08 x_1 - 0.17)}}{1.28}, \frac{(-0.2 x_1 - 0.468) + \sqrt{0.47(-x_1^2 + 1.08 x_1 - 0.17)}}{1.28}\right)$.
- **Note**: For $-0.64 x_2^2 + b(x_1) x_2 + c(x_1) > 0$, dividing the quadratic roots $\frac{-b(x_1) \pm \sqrt{b(x_1)^2 + 2.56 c(x_1)}}{-1.28}$ by $-1.28 < 0$ leaves $-b(x_1)$ in the numerator (not $+b(x_1)$), and the discriminants simplify to $4 \cdot 0.224(-x_1^2 + 0.96 x_1)$ and $4 \cdot 0.47(-x_1^2 + 1.08 x_1 - 0.17)$, so taking square roots produces a factor of $2$ in front of each radical.
- **Counterexample**: In [`Completion.lean`](Papers/arxiv_2501_00894/Completion.lean), `not_example3_literal_intervals` proves that at $(x_1, x_2) = (0.5, 0.5)$ we have $\det(Y) = 0.0684 > 0$ and $\det(Z) = 0.0861 > 0$, whereas $0.5$ lies outside both printed intervals (which are centered at negative values $-0.6375$ and $-0.44375$), and every $x_2$ inside the printed line-398 interval at $x_1 = 0.5$ satisfies $\det(Y) < 0$.
- **Formalized statement**: Theorems `det_example3Y_pos_iff` and `det_example3Z_pos_iff` in [`Completion.lean`](Papers/arxiv_2501_00894/Completion.lean) establish the exact conditional intervals
  $$\left(\frac{(-0.16 x_1 + 0.896) - 2\sqrt{0.224(-x_1^2 + 0.96 x_1)}}{1.28}, \frac{(-0.16 x_1 + 0.896) + 2\sqrt{0.224(-x_1^2 + 0.96 x_1)}}{1.28}\right)$$
  and
  $$\left(\frac{(0.2 x_1 + 0.468) - 2\sqrt{0.47(-x_1^2 + 1.08 x_1 - 0.17)}}{1.28}, \frac{(0.2 x_1 + 0.468) + 2\sqrt{0.47(-x_1^2 + 1.08 x_1 - 0.17)}}{1.28}\right),$$
  from which `isPDCompletion_example3PDCompletion` constructs an explicit rational PD completion of `example3Partial`.

### 3. Section 4, Line 467 (Omitted `2 × 2` consecutive minors in Case 2 of the `4 × 4` PSD partition)

- **Source location**: `sylvester.tex`, Section 4, line 467 (`arXiv:2501.00894v1`).
- **Source statement**: The second case of the five-case partition for a $4 \times 4$ symmetric PSD matrix $X$ requires $X_{1,1}, X_{4,4} \ge 0$, $X_{2,2}, X_{3,3} > 0$, $\det(X_{2:3,2:3}) = 0$, $\det(X_{1:3,1:3}) \ge 0$, $\det(X_{2:4,2:4}) \ge 0$, and $\det(X_{\{1,2,4\},\{1,2,4\}}) \ge 0$.
- **Note**: Without requiring $\det(X_{1:2,1:2}) \ge 0$ and $\det(X_{3:4,3:4}) \ge 0$, the listed conditions do not imply that the consecutive $3 \times 3$ submatrices $X_{1:3,1:3}$ and $X_{2:4,2:4}$ are PSD.
- **Counterexample**: In [`SemidefiniteProgram.lean`](Papers/arxiv_2501_00894/SemidefiniteProgram.lean), `sec4Case2Counterexample`
  $$X = \begin{pmatrix} 1 & 2 & 2 & 1 \\ 2 & 1 & 1 & 2 \\ 2 & 1 & 1 & 2 \\ 1 & 2 & 2 & 1 \end{pmatrix}$$
  is symmetric (`isSymm_sec4Case2Counterexample`) and satisfies every condition of line 467 (`isFin4PSDCase2Literal_sec4Case2Counterexample`, with $\det(X_{2:3,2:3}) = \det(X_{1:3,1:3}) = \det(X_{2:4,2:4}) = \det(X_{\{1,2,4\},\{1,2,4\}}) = 0$), yet `not_posSemidef_sec4Case2Counterexample` proves it is not PSD because $\det(X_{1:2,1:2}) = -3 < 0$.
- **Formalized statement**: Including $\det(X_{1:2,1:2}) \ge 0$ and $\det(X_{3:4,3:4}) \ge 0$ in `isFin4PSDCase2` yields the exact equivalence `posSemidef_fin4_iff_fiveCases` and five-subproblem SDP decomposition `nlSdp_fin4_sInf_eq_min_fiveCases` in [`SemidefiniteProgram.lean`](Papers/arxiv_2501_00894/SemidefiniteProgram.lean).

## Source & Attribution

- **Title**: *A stronger Sylvester's criterion for positive semidefinite matrices*
- **Author(s)**: Mingrui Zhang, Peng Ding
- **Copyright**: Copyright © 2025 Mingrui Zhang, Peng Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00894 (`arXiv:2501.00894v1`); arXiv `math.RA` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the entire compiled mathematical content of `sylvester.tex` (`arXiv:2501.00894v1`) under standard Lean axioms:

1. **Stronger Sylvester's criterion for PSD matrices (Sections 1 & 5)**:
   - Formalizes principal submatrices (`principalSubmatrix`), classic Sylvester's criterion for PD and PSD matrices (`sylvester_posDef_iff`, `sylvester_posSemidef_iff`), consecutive principal submatrices (`consecutiveSubmatrix`, with `card_consecutivePairs` proving there are $m(m+1)/2$ consecutive pairs), and inner-saturated index sets (`IsInnerColBasis`, `IsInnerSaturatedIndexSet`).
   - Proves Lemma 1 (`det_updateCornerSymm_eq_quadratic`, `detQuad_discriminant`), Lemma 2 (`posSemidef_of_consecutive_and_interior_posDef`), Lemma 3 (`det_eq_zero_of_not_isUnit_interiorSubmatrix`, `exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet`, `exists_pos_mul_det_of_isInnerSaturatedIndexSet`), and Theorem 2 (`tfae_posSemidef_innerSaturated`, `posSemidef_iff_exists_innerSaturated_det_nonneg`, `posSemidef_iff_forall_innerSaturated_det_nonneg`), along with Section 1 benchmark examples (`example1Matrix`, `example2Matrix`, `remarkIndefiniteMatrix`).
2. **Elementwise characterizations & dependency DAG (Section 2)**:
   - Proves Propositions 1 and 2 (`posDef_iff_det_pos_of_consecutive`, `exists_updateCornerSymm_posDef`, `posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive`, `exists_updateCornerSymm_posSemidef`).
   - Formalizes the $k$-diagonal decomposition (`kDiagonalPairs`, `posDef_iff_forall_kDiagonal_det_pos`, `posSemidef_iff_forall_kDiagonal_innerSaturated`), the upper-triangular partial order and acyclic dependency graph (`UpperTriIndex`, `upperTriDagAdj`, `upperTriDag_acyclic`, `upperTriDag_reachable_iff_le`, `fig1DagAdj`), and the $4 \times 4$ elementwise PD/PSD characterizations (`posDef_fin4_elementwise_iff`, `posSemidef_fin4_pos_inner_elementwise_iff`, `posSemidef_fin4_zero_one_elementwise_iff`).
3. **PD and PSD matrix completion (Section 3)**:
   - Formalizes partially observed symmetric matrices and their observation graphs (`PartialSymmMatrix`, `PartialSymmMatrix.obsGraph`, `PartialSymmMatrix.IsPDCompletion`, `PartialSymmMatrix.IsPSDCompletion`), convexity of PD/PSD completion sets (`convex_pdCompletions`, `convex_psdCompletions`), missing-diagonal Schur reduction (`exists_pdCompletion_iff_delete_missing_diag`), recursive off-diagonal completion steps (`exists_pdCompletion_iff_submatrices`, `exists_psdCompletion_iff_submatrices`), and Example 3 (`example3Partial`, `not_isChordal_example3ObsGraph`, `det_example3Y_pos_iff`, `det_example3Z_pos_iff`, `isPDCompletion_example3PDCompletion`).
4. **Nonlinear semidefinite programming (Section 4)**:
   - Formalizes nonlinear semidefinite programs and their inner-saturated elementwise reparameterization (`NonlinearSDP`, `IsElementwisePSD`, `nlSdp_feasibleSet_eq_elementwise`), the repaired five-case $4 \times 4$ PSD partition (`posSemidef_fin4_iff_fiveCases`, `nlSdp_fin4_sInf_eq_min_fiveCases`), and Example 4 (`example4Obj`, `example4LiftDiag`, `example4_sSup_orig_eq_diagOne`, `example4_diagOne_posSemidef_iff`, `example4_sSup_diagOne_eq_max_subproblems`).

Three minor formula typos in the preprint (`sylvester.tex` lines 346, 398/407, and 467) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source section(s) | Main declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2501_00894.lean`](Papers/arxiv_2501_00894/) | Umbrella export | Imports all five formalization modules |
| [`InnerSaturatedBase.lean`](Papers/arxiv_2501_00894/InnerSaturatedBase.lean) | Section 1 (`def::principal`, `thm::syl`, `def::consecutive-principal`, `def::inner-saturated`, Examples 1–2) | `principalSubmatrix`, `sylvester_posDef_iff`, `sylvester_posSemidef_iff`, `consecutiveSubmatrix`, `IsInnerColBasis`, `IsInnerSaturatedIndexSet`, `example1Matrix`, `example2Matrix`, `remarkIndefiniteMatrix` |
| [`InnerSaturated.lean`](Papers/arxiv_2501_00894/InnerSaturated.lean) | Sections 1 & 5 (`thm::psd2`, `lem::det-quad`, `lem::psd-suff1`, `lem::inner-saturated`) | `detQuadA`, `detQuadB`, `detQuadC`, `det_eq_quadratic`, `detQuad_discriminant`, `posSemidef_of_consecutive_and_interior_posDef`, `det_eq_zero_of_not_isUnit_interiorSubmatrix`, `exists_pos_smul_detQuad_of_isInnerSaturatedIndexSet`, `tfae_posSemidef_innerSaturated` |
| [`Elementwise.lean`](Papers/arxiv_2501_00894/Elementwise.lean) | Section 2 (`prop::pd`, `prop::psd`, Section 2.2, Figure 1, Section 2.3) | `posDef_iff_det_pos_of_consecutive`, `exists_updateCornerSymm_posDef`, `posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive`, `exists_updateCornerSymm_posSemidef`, `kDiagonalPairs`, `UpperTriIndex`, `upperTriDag_reachable_iff_le`, `posDef_fin4_elementwise_iff`, `posSemidef_fin4_zero_one_elementwise_iff` |
| [`Completion.lean`](Papers/arxiv_2501_00894/Completion.lean) | Section 3 (Example 3, Section 3.1, Section 3.2) | `PartialSymmMatrix`, `PartialSymmMatrix.obsGraph`, `convex_pdCompletions`, `convex_psdCompletions`, `exists_pdCompletion_iff_delete_missing_diag`, `exists_pdCompletion_iff_submatrices`, `exists_psdCompletion_iff_submatrices`, `not_isChordal_example3ObsGraph`, `det_example3Y_pos_iff`, `det_example3Z_pos_iff`, `isPDCompletion_example3PDCompletion` |
| [`SemidefiniteProgram.lean`](Papers/arxiv_2501_00894/SemidefiniteProgram.lean) | Section 4 (Nonlinear SDP, 5-case $4 \times 4$ partition, Example 4) | `NonlinearSDP`, `IsElementwisePSD`, `nlSdp_feasibleSet_eq_elementwise`, `posSemidef_fin4_iff_fiveCases`, `nlSdp_fin4_sInf_eq_min_fiveCases`, `example4_sSup_orig_eq_diagOne`, `example4_diagOne_posSemidef_iff`, `example4_sSup_diagOne_eq_max_subproblems` |
