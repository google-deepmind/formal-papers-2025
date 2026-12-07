# A Note on the Solution of Circulant Real Linear Systems and its Sensitivity Analysis (`arXiv:2508.00863v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No statement discrepancies were found in the compiled TeX source of Alessandro Guazzini and Enrico Caricchio, *A Note on the Solution of Circulant Real Linear Systems and its Sensitivity Analysis* (`arXiv:2508.00863v4`). All definitions, lemmas, propositions, theorems, and corollaries (`\label{def.mat}`, and `\label{th.2}`) hold as stated.

## Source & Attribution

- **Title**: *A Note on the Solution of Circulant Real Linear Systems and its Sensitivity Analysis*
- **Author(s)**: Alessandro Guazzini, Enrico Caricchio
- **Copyright**: Copyright © 2025 Alessandro Guazzini, Enrico Caricchio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00863 (`arXiv:2508.00863v4`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in the compiled TeX source of `arXiv:2508.00863v4`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_00863`:

- **Section 2 — Closed-Form FFT Solution (`Papers/arxiv_2508_00863/Solution.lean`)**:
  - **Definition 1**: `circulantRealMatrix` (realized via `Matrix.rowCirculant a` with `(k, j)` entry `a (j - k)`), `IsCirculantLinearSystem`, and `circulantSol`.
  - **Proposition 1**: `fftMatrix`, `circulantEigenvalue`, `circulantRealMatrix_map_ofReal_eq_fft_mul_diagonal` (`A = F * Ψ * Fᴴ`), and `circulantEigenvalue_eq_sum_cos_sub_sin_I`.
  - **Corollary 1**: `circulantRealMatrix_inv_map_ofReal_eq_fft_mul_diagonal_inv` (`A⁻¹ = F * Ψ⁻¹ * Fᴴ` for invertible `A`).
  - **Theorem 1**: `circulantSol_apply_eq` and `isCirculantLinearSystem_sol_apply_eq`, expressing each entry `x l` in closed trigonometric form separating the zero mode `k = 0`, conjugate-paired modes `1 ≤ k ≤ ⌊(n - 1) / 2⌋`, and the parity mode `k = n / 2` when `n` is even.
  - **Proposition 2**: `circulantSol_const_apply` and `isCirculantLinearSystem_const_sol_apply`, giving `x l = β * (∑ j, a j)⁻¹` when `b j = β` for all `j`.

- **Section 3 — Diagonal Dominance and Sensitivity Sign Consistency (`Papers/arxiv_2508_00863/Sensitivity.lean`)**:
  - **Lemma 1**: `IsStrictlyDiagDominantCirculant` (`0 < a 0` and `∑_{j ≠ 0} |a j| < a 0`), `isStrictlyDiagDominantCirculant_iff_pos_and_isStrictlyRowDiagDominant` (bridging to `Matrix.IsStrictlyRowDiagDominant`), `IsStrictlyDiagDominantCirculant.isUnit`, and `re_circulantEigenvalue_pos_of_isStrictlyDiagDominant` (`0 < (circulantEigenvalue a k).re` for all `k`).
  - **Theorem 2**: `rhsOfParams`, `solOfParams`, `fderiv_solOfParams_single_apply` (`∂x_l / ∂b_{rl} = (A⁻¹)_{l, l} * ∂f_l / ∂b_{rl}`), `inv_circulantRealMatrix_diag_pos_of_isStrictlyDiagDominant` (`0 < (A⁻¹)_{l, l}`), and `partialDeriv_solOfParams_nonneg_iff` (`∂x_l / ∂b_{rl} ≥ 0 ↔ ∂f_l / ∂b_{rl} ≥ 0`), accompanied by the concrete `3 × 3` witness `circulant_sensitivity_threeByThree_witness`.
