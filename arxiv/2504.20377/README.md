# On Column Sufficiency and Extended Horizontal Linear Complementarity Problem (`arXiv:2504.20377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and implicit hypotheses encountered while formalizing `main.tex` (`arXiv:2504.20377v1`), together with the corresponding Lean counterexamples and amended formulations inside `namespace Papers.arxiv_2504_20377`.

### 1. Parenthetical X-Column-Sufficiency Formula in Section 1

- **Location**: `main.tex`, Section 1 (Introduction), line 139 (`arXiv:2504.20377v1`).
- **Note**: The introductory sentence writes X-column-sufficiency for a pair `(C_0, C_1)` as `[x_0 * x_1 ≤ 0, C_0 x_0 - C_1 x_1 = 0 ⇒ (x_0, x_1) = (0, 0)]` (which is the stronger X-`P` condition), whereas Section 3 (line 247 and the proof of Proposition 3.1 on line 259) uses Mangasarian and Pang's X-column-sufficiency condition `x_0 * x_1 = 0` (`Complementarity.IsXColumnSufficient`).
- **Lean witness**: Under `(x_0, x_1) = (0, 0)`, Proposition 3.1 fails for `C = (I_2, 0)` with `x_0 = 0` and `x_1 = (1, 1)`, as proved in `Papers.arxiv_2504_20377.exists_hasColumnSufficientW_and_not_zero_pair_fin_two` (`Papers/arxiv_2504_20377/ColumnSufficiency.lean`).

### 2. Partition-of-Unity Condition in Remark 1

- **Location**: `main.tex`, Section 2, Remark 1 (line 193) and Section 4, proof of Theorem 4.1 (lines 370–375) (`arXiv:2504.20377v1`).
- **Note**: Remark 1 omits the diagonality requirement on `I_0, …, I_k` (supplied in the proof on line 370) and writes `diag(I_0 + ⋯ + I_k) ≠ 0` (vector nonzeroness) in place of the entrywise partition-of-unity identity `I_0 + ⋯ + I_k = I_n` (`diag(I_0 + ⋯ + I_k) = (1, …, 1)`). Under vector nonzeroness alone, `C_0 I_0 + ⋯ + C_k I_k` need not be a column representative of `C`, and `(-I_0 y, I_1 y, …, I_k y) = 0` does not force `y = 0`.
- **Lean witness**: `Papers.arxiv_2504_20377.exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative` (`Papers/arxiv_2504_20377/ColumnW.lean`) constructs `C = ![1, 1]`, `I₀ = diagonal ![1, 0]`, `I₁ = 0`, and `y = ![0, 1]` satisfying all stated hypotheses while `C 0 * I₀ + C 1 * I₁` is not a column representative and `-I₀ *ᵥ y = I₁ *ᵥ y = 0`.

### 3. Minimum Tuple Length `k ≥ 1` for `cS-W ⇒ W₀` in Theorem 4.3

- **Location**: `main.tex`, Section 4, Theorem 4.3 (lines 433–441) and proof of `(ii) ⇒ (iii)` in Theorem 4.2 (line 427) (`arXiv:2504.20377v1`).
- **Note**: Theorem 4.2 itself holds for every `k ≥ 0` (`Papers.arxiv_2504_20377.hasColumnW_csw_ndw_tfae`), because `HasColumnNDW` already enforces invertibility of `C_0` when `k = 0`. However, the direct implication `(ii) ⇒ (iii)` in Theorem 4.3 (`HasColumnSufficientW C → HasColumnW0 C`) and the argument on line 427 inspect the adjacent product `x_0 * x_1 = 0` (`D_0 x * D_1 x = 0`), which requires at least two matrices (`k ≥ 1`, parameterized as `Fin (m + 2)`). For a singleton tuple `k = 0` (`Fin 1`), `HasColumnSufficientW` holds vacuously while `HasColumnW0` can fail.
- **Lean witness**: `Papers.arxiv_2504_20377.exists_hasColumnSufficientW_not_hasColumnW0_zero` (`Papers/arxiv_2504_20377/ColumnW.lean`) proves that `![0] : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ` satisfies `HasColumnSufficientW` while failing `HasColumnW0`.

### 4. Index Typo in Example 4.4

- **Location**: `main.tex`, Section 4, Example 4.4 (lines 444–448 and line 471) (`arXiv:2504.20377v1`).
- **Note**: Lines 444–448 print `C_0 = C_2 = I` followed by `C_2 = [[0, 1], [-1, 0]]` (omitting `C_1`), and line 471 correspondingly writes `R = [(C_0)_{.1}, (C_2)_{.2}] = [[1, 1], [0, 0]]`. Both Equation (20) on line 453 (`x_1 = y_2 + z_1`, `x_2 = -y_1 + z_2`) and the column-selection identity `[(C_0)_{.1}, (C_1)_{.2}] = [[1, 1], [0, 0]]` use the ordered triple `(I_2, [[0, 1], [-1, 0]], I_2)`.
- **Lean witness**: `Papers.arxiv_2504_20377.hasColumnSufficientW_example44Tuple` and `Papers.arxiv_2504_20377.example44SingRep_eq_columnRepresentative` verify the intended triple `example44Tuple = ![1, example44Rot, 1]`, while `Papers.arxiv_2504_20377.not_hasColumnSufficientW_example44AltTuple` shows that the literal alternative ordering `![1, 1, example44Rot]` does not satisfy `HasColumnSufficientW`.

### 5. Tuple-Size and Reference Typo in Remark 2

- **Location**: `main.tex`, Section 4, Remark 2 (lines 475–477) (`arXiv:2504.20377v1`).
- **Note**: Line 476 writes `k = 3` alongside the three-matrix tuple `C_0 = I, C_1 = C_2 = 0` (`k = 2`) and refers to `(ii) ⇒ (iii)` of Theorem 4.2 rather than `(ii) ⇒ (iii)` of Theorem 4.3 (`cS-W ⇒ W₀`).
- **Lean witness**: `Papers.arxiv_2504_20377.remark2Tuple` (`Fin.cons 1 0 : Fin (m + 3) → Matrix ι ι ℝ`) uniformly covers both `(I, 0, 0)` (`m = 0, k = 2`) and `(I, 0, 0, 0)` (`m = 1, k = 3`), proving `hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`, while `Papers.arxiv_2504_20377.exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two` covers `k = 1` (`Papers/arxiv_2504_20377/ColumnW.lean`).

## Source & Attribution

- **Title**: *On Column sufficiency and Extended Horizontal Linear Complementarity Problem*
- **Author(s)**: Punit Kumar Yadav, K. Palpandi
- **Copyright**: Copyright © 2025 Punit Kumar Yadav, K. Palpandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20377 (`arXiv:2504.20377v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, and separating examples from Sections 2–4 of `arXiv:2504.20377v1` (`main.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are isolated inside `namespace Papers.arxiv_2504_20377` and built directly on canonical matrix and complementarity definitions from Mathlib and the `PaperLib.Optimization.Complementarity` modules (`ColumnRepresentative`, `ExtendedHLCPFiniteness`, and `ExtendedHLCPSolvability`: `Complementarity.IsColumnRepresentative`, `Complementarity.HasColumnW`, `Complementarity.HasColumnW0`, `Complementarity.HasColumnNDW`, `Complementarity.IsXColumnSufficient`, `Complementarity.IsEHLCPSolution`, `Complementarity.ehlcpSolSet`, `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet`, `Complementarity.hasColumnW_tfae`, `Matrix.IsNonsingularMMatrix`, `Matrix.IsZMatrix`).

## Module Structure

- [`Papers/arxiv_2504_20377.lean`](Papers/arxiv_2504_20377/): root module re-exporting all three paper modules.
- [`Papers/arxiv_2504_20377/ConeSufficiency.lean`](Papers/arxiv_2504_20377/ConeSufficiency.lean):
  - Column sufficient-`W` (`cS-W`) property (`HasColumnSufficientW`) and cone column sufficient-`W` (`cone cS-W`) property (`HasConeColumnSufficientW`), with unfolding API, base cases, and principal reindexing invariance (`HasColumnSufficientW.submatrix_equiv`, `HasConeColumnSufficientW.submatrix_equiv`).
  - Equivalence between `HasColumnSufficientW` and `HasConeColumnSufficientW` when `C 0` is invertible and `(C 0)⁻¹ * C i.succ` is a Z-matrix for every `i` (`hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix`), together with a `Fin 2` sharpness counterexample (`exists_hasConeColumnSufficientW_and_not_hasColumnSufficientW_fin_two`).
  - Concrete `2 × 2` planar skew-symmetric rotation triple (`example44Tuple`) and non-diagonal Z-matrix witness (`zMatrixConeWitness`).
- [`Papers/arxiv_2504_20377/ColumnSufficiency.lean`](Papers/arxiv_2504_20377/ColumnSufficiency.lean):
  - Two-matrix specializations (`hasColumnSufficientW_pair_iff_isXColumnSufficient`, `hasColumnSufficientW_one_pair_iff_isColumnSufficient`) and adjacent-pair X-column-sufficiency (`HasColumnSufficientW.isXColumnSufficient_pair`).
  - Convexity of `Complementarity.ehlcpSolSet C d q` under `HasColumnSufficientW C` and `d > 0` (`HasColumnSufficientW.convex_ehlcpSolSet`).
  - Unique solvability of `EHLCP(C, d, q)` when `HasColumnSufficientW C` holds, `C 0` is a nonsingular M-matrix, `q > 0`, and `d > 0` (`HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`, `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix`).
  - Convexity of `ehlcpSolSet C d q` under `HasConeColumnSufficientW C` and Z-matrix normalization (`HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`).
  - Non-degenerate `2 × 2` solution-set witnesses (`exists_ne_mem_ehlcpSolSet_and_convex_example44Tuple`, `ehlcpSolSet_zMatrixConeWitness_pos`, `exists_ne_mem_ehlcpSolSet_and_convex_zMatrixConeWitness`).
- [`Papers/arxiv_2504_20377/ColumnW.lean`](Papers/arxiv_2504_20377/ColumnW.lean):
  - Diagonal `{0, 1}` matrix partition-of-unity characterization of column representatives (`isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one`) and a `Fin 2` counterexample showing vector nonzeroness `Matrix.diag (∑ i, I i) ≠ 0` is insufficient (`exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative`).
  - Corollary 2.5 derived directly from `Complementarity.hasColumnW_tfae` and `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet` (`hasColumnNDW_of_hasColumnW_ehlcp`, `hasColumnNDW_of_hasColumnW`).
  - Decomposition `HasColumnW C ↔ HasColumnSufficientW C ∧ HasColumnNDW C` (`hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW`), three-way equivalence `hasColumnW_csw_ndw_tfae` for all `k : ℕ`, and the `W ⇒ cS-W ⇒ W₀` hierarchy (`hasColumnSufficientW_and_hasColumnW0_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`).
  - Separating counterexamples showing `cS-W ⇏ W` (`hasColumnSufficientW_and_not_hasColumnW_example44Tuple`) and `W₀ ⇏ cS-W` (`hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`, `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two`).
- `## Formalization Notes`: formalization notes and statement discrepancies recorded against `arXiv:2504.20377v1` with Lean counterexamples.

## Source Correspondence

| Source (`main.tex`, `arXiv:2504.20377v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Proposition 2.1 (Chi–Gowda–Tao) | `Complementarity.inf_eq_zero_tfae` (`PaperLib.Optimization.Complementarity.ColumnRepresentative`) |
| Section 2, Definition 1 (M-matrix) | `Matrix.IsNonsingularMMatrix`, `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`, `Matrix.IsNonsingularMMatrix.inv_mulVec_pos` |
| Section 2, Lemma 2.2 (Lemma 1 of Yadav–Palpandi) | `Complementarity.IsEHLCPSolution.inf_eq_zero_forall` |
| Section 2, Definition 2 & Remark 1 | `Complementarity.IsColumnRepresentative`, `isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one`, `exists_diagonal_zero_one_diag_ne_zero_not_isColumnRepresentative` |
| Section 2, Definition 3 & Definition 4 (column `W`, `W₀`, `ND-W`) | `Complementarity.HasColumnW`, `Complementarity.HasColumnW0`, `Complementarity.HasColumnNDW` |
| Section 2, Theorem 2.3 (Sznajder–Gowda, lines 205–214) | `Complementarity.hasColumnW_tfae`, `Complementarity.hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero`, `Complementarity.hasColumnW_iff_isUnit_and_inv_mul`, `Complementarity.hasColumnW_iff_forall_existsUnique_isEHLCPSolution` (`ExtendedHLCPSolvability`) |
| Section 2, Theorem 2.4 (Sznajder–Gowda, lines 226–232) | `Complementarity.HasColumnNDW.finite_ehlcpSolSet`, `Complementarity.hasColumnNDW_of_forall_finite_ehlcpSolSet`, `Complementarity.hasColumnNDW_iff_forall_finite_ehlcpSolSet` (`ExtendedHLCPFiniteness`) |
| Section 2, Corollary 2.5 (lines 234–236) | `hasColumnNDW_of_hasColumnW_ehlcp`, `hasColumnNDW_of_hasColumnW` |
| Section 3, Definition 5 & remarks (line 247) | `HasColumnSufficientW`, `hasColumnSufficientW_pair_iff_isXColumnSufficient`, `hasColumnSufficientW_one_pair_iff_isColumnSufficient` |
| Section 3, Proposition 3.1 (lines 250–262) | `HasColumnSufficientW.isXColumnSufficient_pair`, `exists_hasColumnSufficientW_and_not_zero_pair_fin_two` |
| Section 3, Theorem 3.2 (lines 264–331) | `HasColumnSufficientW.convex_ehlcpSolSet`, `exists_ne_mem_ehlcpSolSet_and_convex_example44Tuple` |
| Section 3, Theorem 3.3 (lines 334–357) | `HasColumnSufficientW.ehlcpSolSet_eq_singleton_of_isNonsingularMMatrix`, `HasColumnSufficientW.existsUnique_isEHLCPSolution_of_isNonsingularMMatrix` |
| Section 4, Theorem 4.1 (lines 363–387) | `Complementarity.hasColumnNDW_iff_forall_det_ne_zero` (with `isColumnRepresentative_iff_exists_isDiag_zero_one_sum_eq_one`) |
| Section 4, Theorem 4.2 (lines 389–429) | `hasColumnSufficientW_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`, `hasColumnW_iff_hasColumnSufficientW_and_hasColumnNDW`, `hasColumnW_csw_ndw_tfae` |
| Section 4, Theorem 4.3 (lines 433–441) | `hasColumnSufficientW_and_hasColumnW0_of_hasColumnW`, `HasColumnSufficientW.hasColumnW0`, `exists_hasColumnSufficientW_not_hasColumnW0_zero` |
| Section 4, Example 4.4 (lines 443–474) | `example44Tuple`, `hasColumnSufficientW_example44Tuple`, `example44SingRep`, `det_example44SingRep`, `not_hasColumnW_example44Tuple`, `hasColumnSufficientW_and_not_hasColumnW_example44Tuple` |
| Section 4, Remark 2 (lines 475–477) | `remark2Tuple`, `hasColumnW0_and_not_hasColumnSufficientW_remark2Tuple`, `exists_hasColumnW0_and_not_hasColumnSufficientW_pair_fin_two` |
| Section 4, Definition 6 (lines 479–484) | `HasConeColumnSufficientW`, `HasColumnSufficientW.hasConeColumnSufficientW` |
| Section 4, Theorem 4.5 (lines 485–515) | `HasConeColumnSufficientW.hasColumnSufficientW_of_isZMatrix`, `hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix`, `exists_hasConeColumnSufficientW_and_not_hasColumnSufficientW_fin_two` |
| Section 4, Corollary 4.6 (lines 517–519) | `HasConeColumnSufficientW.convex_ehlcpSolSet_of_isZMatrix`, `exists_ne_mem_ehlcpSolSet_and_convex_zMatrixConeWitness` |
