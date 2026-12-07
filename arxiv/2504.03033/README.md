# Formalization of `arXiv:2504.03033v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Inverted relative dimension ratio in Section 2 (`main.tex`, line 66)**:
   - **Source statement**: At the conclusion of the subsemifield discussion in Section 2 (`main.tex`, line 66), the text reads: *"Hence, the fractional dimension $\frac{3}{7}$."*
   - **Note**: In Section 1 (`main.tex`, line 28), the dimension of a semifield $S$ of order $p^n$ with respect to a subsemifield $T$ of order $p^m$ is defined as $\frac{n}{m}$, which for $|S| = 2^7$ and $|T| = 2^3$ equals $\frac{7}{3}$ (as stated in the title, line 15, and Section 1, line 32). Line 66 writes the reciprocal $\frac{3}{7}$.
   - **Formalization resolution**: `Papers.arxiv_2504_03033.relativeDim_semifield128_subsemifield8` (`Papers/arxiv_2504_03033/MainTheorem.lean`) proves `relativeDim 7 3 = 7 / 3` and `isFractionalDim_semifield128` proves `IsFractionalDim 7 3`.

## Source & Attribution

- **Title**: *A semifield of order 128 and fractional dimension $\frac{7}{3}$ relative to one of its subsemifields*
- **Author(s)**: Ignacio Fernández Rúa, Elías Fernández-Combarro Álvarez
- **Copyright**: Copyright © 2025 Ignacio Fernández Rúa, Elías Fernández-Combarro Álvarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03033 (`arXiv:2504.03033v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, propositions, examples, and theorems are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified via `#print axioms` and `lake exe axioms --module`.

## Module Overview

- [`Papers/arxiv_2504_03033.lean`](Papers/arxiv_2504_03033/): top-level export module for `Papers.arxiv_2504_03033`.
- [`StandardBasis.lean`](Papers/arxiv_2504_03033/StandardBasis.lean): definitions of proper semifields (`IsProperSemifield`), subsemifields (`Subsemifield`), rational relative dimension (`relativeDim`, `IsFractionalDim`), finite-field non-fractionality (`finiteField_subfield_relativeDim_not_fractional`), cubical arrays (`cubicalArray`, `cubicalArray_unique`), and Proposition 1 (`\label{matrices}`, `exists_standardBasis_of_card_eq` and `SemifieldOfMatrices`).
- [`ExampleMatrices.lean`](Papers/arxiv_2504_03033/ExampleMatrices.lean): the seven explicit `7 × 7` matrices `A_1, ..., A_7` over `𝔽₂` (`matA`), proof that every nontrivial `𝔽₂`-linear combination is invertible (`isStandardBasis_matA`), irreducibility of `X^3 + X + 1` over `𝔽₂`, and block-diagonal powers of the companion matrix `C(X^3 + X + 1)` (`matA_upperLeft_eq_companion_pow`, `matA_lowerLeft_eq_zero`).
- [`MainTheorem.lean`](Papers/arxiv_2504_03033/MainTheorem.lean): construction of `Semifield128` of order `128`, non-associativity (`isProperSemifield_semifield128`) and non-commutativity (`not_comm_semifield128`), subsemifield `subsemifield8` of order `8` isomorphic to `GaloisField 2 3` (`subsemifield8RingEquivGaloisField`), fractional relative dimension `7 / 3` (`isFractionalDim_semifield128`), opposite semifield `Semifield128ᵐᵒᵖ` with transposed 3-cube in the Knuth orbit (`cubicalArray_basis128Op`, `leftMulMatOfBasis_basis128Op`), and main existence theorems (`exists_fractional_semifield_128_over_F8`, `cordero_chen_2013_problem_t_eq_7`).
- `## Formalization Notes`: minor source typographical discrepancy in Section 2 (`main.tex` line 66).
