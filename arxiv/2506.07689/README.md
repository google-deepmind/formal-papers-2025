# Simple Polynomial Equations over $(2 \times 2)$-Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vitalij A. Chatyrko and Alexandre Karassev**, *"Simple polynomial equations over $(2 \times 2)$-matrices"*, `arXiv:2506.07689v1` (`math.RA`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Simple polynomial equations over $(2 \times 2)$-matrices*
- **Author(s)**: Vitalij A. Chatyrko, Alexandre Karassev
- **Copyright**: Copyright © 2025 Vitalij A. Chatyrko, Alexandre Karassev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07689 (`arXiv:2506.07689`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Carriers**: Formulated on canonical shared types: real and complex $2 \times 2$ matrix algebras `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix (Fin 2) (Fin 2) ℂ`, general linear group `Matrix.GeneralLinearGroup (Fin 2) ℝ`, conjugation similarity `IsConj`, polynomial evaluation `Polynomial.aeval`, Euclidean spaces `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 4)`, and Lebesgue covering dimension `coveringDim`.
- **Coverage**: All formalizable definitions, propositions, lemmas, theorems, corollaries, and concrete examples across Sections 1–7 of `arXiv:2506.07689v1` are formalized inside `namespace Papers.arxiv_2506_07689`:
  - In Section 3, Corollary 3.8 (`Simple_polynomial_equations_over_2x2_matrices.tex`, lines 283–286) continues the standing assumption on $h_s(x)$ introduced at lines 274 and 278 that $r_s(x) = 0$ has only non-real complex roots $\mathbb{C} \setminus \mathbb{R}$ (compare Corollary 5.5 for $r_s(x) = x^2 - 1$); `scalarPolySolSet_pow_eq_of_nonreal` makes this inherited non-real-roots hypothesis explicit and generalizes to arbitrary degree and $k \ge 1$.
  - Two minor typographical omissions in Corollary 4.4 and the proof of Corollary 6.3 are documented with compiling counterexamples and sharp repaired statements in [Formalization Notes](#formalization-notes).
  - Section 1's passing literature mention of R. L. Wilson's unpublished manuscript `[W]` on finite solution counts $\{1, 3, 5, 6\}$ for general unilateral matrix-coefficient quadratics (with cardinality $6$ constructively realized in Example 6.5) and Section 7's open Questions 7.1 and 7.2 are contextual remarks and open questions rather than proved theorems of the paper.

## Section-to-Module Mapping

| Source section (`Simple_polynomial_equations_over_2x2_matrices.tex`) | Module | Principal Lean declarations |
| :--- | :--- | :--- |
| Section 1 (eqs. `(2)`–`(3)`, canonical definitions) & Section 2 (Propositions 2.1–2.2, Lemmas 2.3–2.4) | `Papers/arxiv-2506.07689/CanonicalForms.lean` | `evalMonicMatrixPoly`, `matrixPolySolSet`, `scalarPolySolSet`, `diagTwo`, `jordanTwo`, `rotScaleTwo`, `complexDiagTwo`, `exists_canonical_form_fin_two`, `exists_refined_canonical_form_fin_two`, `isConj_rotScaleTwo_iff_isConj_complexDiagTwo`, `diagTwo_mem_scalarPolySolSet_iff`, `jordanTwo_mem_scalarPolySolSet_iff_eval_derivative`, `aeval_complexDiagTwo_eq_zero_iff`, `rotScaleTwo_mem_scalarPolySolSet_iff` |
| Section 1 ($X^2 - I = O$ continuum family, Proposition 1.2) & Section 3 (Lemma 3.1, Remark 3.2, Theorem 3.4, Corollaries 3.5–3.8) | `Papers/arxiv-2506.07689/OrbitStructure.lean` | `mk_scalarPolySolSet_X_sq_sub_one`, `isClosed_matrixPolySolSet`, `interior_matrixPolySolSet_eq_empty`, `coveringDim_matrixPolySolSet_le_three`, `similarityOrbit`, `isSigmaCompact_similarityOrbit`, `mk_similarityOrbit_diagTwo_eq_continuum`, `scalarPolySolSet_eq_biUnion_similarityOrbit`, `canonicalSolutionOrbits`, `sUnion_canonicalSolutionOrbits`, `pairwiseDisjoint_canonicalSolutionOrbits`, `isSigmaCompact_scalarPolySolSet`, `scalarPolySolSet_mul_eq_union_of_real_of_nonreal`, `scalarPolySolSet_prod_of_nonreal_of_separable`, `scalarPolySolSet_pow_eq_of_nonreal` |
| Section 4 (eqs. `(5)`–`(7)`, Lemma 4.1) | `Papers/arxiv-2506.07689/QuadraticDimension.lean` | `quadScalarSolSet`, `quadScalarSolSetShiftHomeomorph`, `quadBranchPlusHomeomorph`, `quadBranchMinusHomeomorph`, `not_isCompact_quadScalarSolSet_zero`, `coveringDim_quadScalarSolSet_zero`, `exists_isOpen_singleton_quadScalarSolSet_zero_of_lt`, `pathConnectedSpace_quadScalarSolSet_zero_zero`, `not_isOpen_singleton_quadScalarSolSet_zero_of_nonneg`, `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_zero`, `isEmpty_homeomorph_quadScalarSolSet_zero_of_lt_pos`, `isEmpty_homeomorph_quadScalarSolSet_zero_of_zero_pos` |
| Section 4 (Remark 4.2, Theorem 4.3) | `Papers/arxiv-2506.07689/GeneralQuadratic.lean` | `quadScalarSolSet_zero_orbit_decomp_of_lt`, `quadScalarSolSet_zero_orbit_decomp_zero`, `quadScalarSolSet_zero_eq_orbit_of_pos`, `not_isCompact_quadScalarSolSet`, `coveringDim_quadScalarSolSet`, `quadScalarSolSet_eq_of_lt`, `quadScalarSolSet_eq_of_eq`, `quadScalarSolSet_eq_of_pos` |
| Section 4 (Corollary 4.4, Theorem 4.5) | `Papers/arxiv-2506.07689/MainDimensionTheorem.lean` | `orbitSurfaceEmbed`, `coveringDim_similarityOrbit_diagTwo`, `coveringDim_similarityOrbit_jordanTwo`, `coveringDim_similarityOrbit_rotScaleTwo`, `exists_subset_homeomorph_euclideanTwo_similarityOrbit_diagTwo`, `exists_subset_homeomorph_euclideanTwo_similarityOrbit_jordanTwo`, `exists_subset_homeomorph_euclideanTwo_similarityOrbit_rotScaleTwo`, `coveringDim_scalarPolySolSet`, `coveringDim_matrixPolySolSet_smul_one` |
| Section 1 (introductory $X^2 = C$ examples), Section 6 (Proposition 6.1, Example 6.2, Corollary 6.3, Proposition 6.4, Example 6.5) & Section 7 (dimension witnesses) | `Papers/arxiv-2506.07689/RankOneRightHandSide.lean` | `scalarPolyRhsSolSet`, `quadScalarRhsSolSet`, `sq_eq_matTwo_zero_one_zero_zero`, `ncard_sq_eq_matTwo_one_one_zero_zero`, `ncard_sq_eq_matTwo_one_zero_zero_two`, `finite_quadScalarRhsSolSet_zero`, `ncard_quadScalarRhsSolSet_zero_mem`, `quadScalarRhsSolSet_zero_eq_empty_of_pos`, `finite_quadScalarRhsSolSet`, `ncard_quadScalarRhsSolSet_mem`, `quadScalarRhsSolSet_eq_empty_of_disc_pos`, `scalarPolyRhsSolSet_prod_quad_eq_empty`, `ncard_sq_sub_one_sq_eq_matTwo_one_zero_zero_zero` |
| Section 5 (Propositions 5.1–5.4, Corollary 5.5, Proposition 5.6, Corollary 5.7), Section 7 (`matrixPolySolSet` witnesses) & Errata counterexamples | `Papers/arxiv-2506.07689/ExamplesAndErrata.lean` | `scalarPolySolSet_X_pow_eq_orbit_union`, `scalarPolySolSet_X_sq_add_one_pow_eq`, `scalarPolySolSet_X_sq_sub_one_eq_orbit_union`, `scalarPolySolSet_X_sq_sub_one_pow_eq`, `scalarPolySolSet_X_sq_sub_one_sq_sdiff`, `coveringDim_X_sq_sub_one_sq_sdiff`, `scalarPolySolSet_X_sq_mul_X_sq_sub_one_eq`, `scalarPolySolSet_X_sq_mul_sdiff`, `coveringDim_X_sq_mul_sdiff`, `coveringDim_matrixPolySolSet_sq_eq_matTwo_zero_one_zero_zero`, `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_one_zero_zero`, `coveringDim_matrixPolySolSet_sq_eq_matTwo_one_zero_zero_two` |

## Formalization Notes

This note records two minor discrepancies identified while formalizing `arXiv:2506.07689v1` (`Simple_polynomial_equations_over_2x2_matrices.tex`), together with compiling counterexamples on genuine $2 \times 2$ real matrices and the corresponding repaired statements.

---

### 1. Corollary 4.4 (`Simple_polynomial_equations_over_2x2_matrices.tex:418`): Omitted non-scalar conditions $p \neq q$ and $b \neq 0$

- **Source location**: `Simple_polynomial_equations_over_2x2_matrices.tex:418` (`arXiv:2506.07689v1`, Section 4, Corollary 4.4, lines 418–419 and line 424).
- **Source statement** (verbatim from `Simple_polynomial_equations_over_2x2_matrices.tex:418`):
  > *"$\dim S(D(p,q)) = 2$, $\dim S(J(p)) = 2$, $S(R(a,b)) = 2.$ In addition to it, $S(D(p,q))$, $S(J(p))$ and $S(R(a,b))$ contain subsets homeomorphic to $\mathbb R^2$."*
- **Standing conventions in Sections 2–3**: Section 2 (lines 173–175) and Section 3 (line 230) define $D(p, q)$ for arbitrary $p, q \in \mathbb{R}$ (explicitly analyzing the scalar case $p = q$ in Remark 3.2, line 237, where $S(D(p, p)) = \{D(p, p)\}$ has dimension $0$) and define $R(a, b)$ under the weaker condition $a^2 + b^2 \neq 0$.
- **Discrepancy**:
  1. Without the distinctness hypothesis $p \neq q$, taking $p = q = 0$ yields $S(D(0, 0)) = \{O\}$, which is a singleton of covering dimension $0 \neq 2$ and admits no subset homeomorphic to $\mathbb{R}^2$.
  2. Under the Section 2–3 standing condition $a^2 + b^2 \neq 0$ alone (without $b \neq 0$), taking $(a, b) = (1, 0)$ satisfies $1^2 + 0^2 = 1 \neq 0$ and yields $R(1, 0) = I = D(1, 1)$, whose similarity orbit $S(R(1, 0)) = \{I\}$ again has covering dimension $0 \neq 2$ and contains no subset homeomorphic to $\mathbb{R}^2$. Moreover, the proof on lines 424–425 invokes the case $-a_1^2 + 4a_0 > 0$ of Theorem 4.3 for $a_1 = -2a$ and $a_0 = a^2 + b^2$, where $-a_1^2 + 4a_0 = 4b^2 > 0$ holds if and only if $b \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_07689.erratum_cor_about_S_diagTwo_equal` (`Papers/arxiv_2506_07689/ExamplesAndErrata.lean`)
  - `Papers.arxiv_2506_07689.erratum_cor_about_S_rotScaleTwo_zero_imag` (`Papers/arxiv_2506_07689/ExamplesAndErrata.lean`)
- **Repaired Lean theorems**:
  - `Papers.arxiv_2506_07689.coveringDim_similarityOrbit_diagTwo` and `Papers.arxiv_2506_07689.exists_subset_homeomorph_euclideanTwo_similarityOrbit_diagTwo` (under `p ≠ q`),
  - `Papers.arxiv_2506_07689.coveringDim_similarityOrbit_rotScaleTwo` and `Papers.arxiv_2506_07689.exists_subset_homeomorph_euclideanTwo_similarityOrbit_rotScaleTwo` (under `b ≠ 0`),
  - `Papers.arxiv_2506_07689.coveringDim_similarityOrbit_jordanTwo` and `Papers.arxiv_2506_07689.exists_subset_homeomorph_euclideanTwo_similarityOrbit_jordanTwo` (unconditional for all `p : ℝ`), in `Papers/arxiv_2506_07689/MainDimensionTheorem.lean`.

---

### 2. Proof of Corollary 6.3 (`Simple_polynomial_equations_over_2x2_matrices.tex:532`): Homogeneous right-hand side `= O` written instead of `= A`

- **Source location**: `Simple_polynomial_equations_over_2x2_matrices.tex:532` (`arXiv:2506.07689v1`, Section 6, proof of Corollary 6.3, lines 531–533).
- **Source statement**: Line 528 introduces the inhomogeneous equation
  $$(9) \qquad X^2 + a_1 \cdot X + a_0 \cdot I = A$$
  where $A \neq O$ and $\det A = 0$. The proof of Corollary 6.3 (lines 531–533, verbatim from `Simple_polynomial_equations_over_2x2_matrices.tex`, citing Proposition 6.1) reads:
  > *"Observe that $(9)$ is equivalent to*
  > *$$(X + \frac{a_1}{2} \cdot I)^2 + (- \frac{a_1^2}{4} + a_0) \cdot I = O.$$*
  > *Then apply Proposition 6.1."*
- **Discrepancy**: Completing the square in `(9)` preserves the right-hand side $A$, giving $(X + \frac{a_1}{2} \cdot I)^2 + (-\frac{a_1^2}{4} + a_0) \cdot I = A$, to which Proposition 6.1 applies. Replacing the right-hand side by $O$ produces a homogeneous equation that is not equivalent to `(9)`: for the rank-one matrix $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ ($A \neq O$, $\det A = 0$) and $(a_1, a_0) = (0, 1)$ ($-a_1^2 + 4a_0 = 4 > 0$), the homogeneous equation $X^2 + I = O$ contains the infinite similarity orbit $S(R(0, 1))$ (for example $R(0, 1)$), whereas `(9)` has empty solution set.
- **Lean counterexample**:
  - `Papers.arxiv_2506_07689.erratum_cor_6_3_line_532_non_equiv` (`Papers/arxiv_2506_07689/ExamplesAndErrata.lean`)
- **Repaired Lean equivalence and corollary**:
  - `Papers.arxiv_2506_07689.mem_quadScalarRhsSolSet_iff_shift`, `Papers.arxiv_2506_07689.quadScalarRhsSolSetShiftEquiv`, `Papers.arxiv_2506_07689.finite_quadScalarRhsSolSet`, `Papers.arxiv_2506_07689.ncard_quadScalarRhsSolSet_mem`, and `Papers.arxiv_2506_07689.quadScalarRhsSolSet_eq_empty_of_disc_pos` in `Papers/arxiv_2506_07689/RankOneRightHandSide.lean`.
