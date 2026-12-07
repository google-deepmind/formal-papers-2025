# A lower bound on the number of bent squares (`arXiv:2508.14605`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Kristian Haugland, *"A lower bound on the number of bent squares"*,
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms and zero external megatheorems.

## Source & Attribution

- **Title**: *A lower bound on the number of bent squares*
- **Author(s)**: Jan Kristian Haugland
- **Copyright**: Copyright © 2025 Jan Kristian Haugland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14605 (`arXiv:2508.14605v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file**: `bent_squares_3.tex` (`arXiv:2508.14605`).
- **Unconditional asymptotic proof of Knuth's rate**: Section 4 cites Knuth's asymptotic formula
  for the number $m_n$ of $2$-regular binary $2^{n/2-1} \times 2^{n/2-1}$ matrices to obtain
  $\log_2 m_n = \frac{1}{2} n \cdot 2^{n/2} (1 + O(1/n))$. In `LowerBound.lean`, we prove this
  asymptotic equality unconditionally under standard Lean axioms (`twoRegularCount_logb_eq`) via
  the elementary permutation–derangement lower bound
  $(N!)^2 \leq 3 \cdot 2^N m_n$ (`factorial_sq_le_three_mul_pow_mul_twoRegularCount`) together
  with the row-support upper bound $m_n \leq 2^{2 r 2^r}$ (`twoRegularCount_le_pow`).

## Module Structure & Main Declarations

All declarations live strictly inside `namespace Papers.arxiv_2508_14605`:

1. [`Papers.arxiv_2508_14605.Defs`](Papers/arxiv_2508_14605/Defs.lean) (Sections 2–3):
   - Lexicographical indexing (`lexIdx`), half-coordinate splitting (`halfSplitEquiv`), affine
     Boolean functions (`IsAffineBoolean`), extended affine equivalence (`IsEAEquivalent`), and
     the unnormalized Walsh transform (`walshTransform`, `walshSpectrumVec`).
   - Bent Boolean functions (`IsBent`, `bentCount`), non-existence of bent functions in odd
     dimensions (`IsBent.even`, `bentCount_of_odd`), bridge to
     `BooleanFunction.IsBentFunction` (`isBent_iff_isBentFunction`).
   - Sylvester–Hadamard matrix identities on `Matrix.hadamardPowTwo` (`hadamardPowTwo_lexIdx`,
     `hadamardPowTwo_symm`, `hadamardPowTwo_mul_self`), and bent-square definitions
     (`signMatrix`, `bentSquareMatrix`, `IsWalshSpectrum`, `IsBentSquare`, `bentSquareCount`).
2. [`Papers.arxiv_2508_14605.BentSquares`](Papers/arxiv_2508_14605/BentSquares.lean) (Section 3):
   - Agievich's bijection (`isBent_iff_isBentSquare`, `bentSquareEquiv`,
     `bentCount_two_mul_eq_bentSquareCount`).
   - Type 1 vector characterization (`IsTypeOneVector`,
     `isTypeOneVector_iff_exists_isAffineBoolean`) and exact Type 1 bent square enumeration
     (`typeOneBentSquareEquiv`, `typeOneBentSquareCount_eq`, `pow_mul_factorial_le_bentCount`).
3. [`Papers.arxiv_2508_14605.TwoRegularMatrices`](Papers/arxiv_2508_14605/TwoRegularMatrices.lean) (Section 4):
   - The family $M_n$ (`IsTwoRegularBinary`, `twoRegularFinset`, `twoRegularCount`), vertical and
     horizontal signatures (`verticalSig`, `horizontalSig`, `sigCount`), and signature upper bound
     $s_n \leq (2^r - 1)^{2^r - 1}$ (`sigCount_le`).
   - Table 1 concrete $8 \times 8$ matrix witness (`tableOneMatrix`,
     `tableOneMatrix_isTwoRegularBinary`, `tableOneMatrix_sigs`).
   - Lemma `cauchy` (`card_mul_le_card_eq_pairs`, `card_eq_pairs_ge_div`).
   - Lemma `signs` (`entryGraph`, `entryGraph_isRegularOfDegree_two`,
     `entryGraph_isCycle_even_length`, `entryGraph_isBipartite`, `exists_balanced_partition`),
     together with balanced and uniform sign-assignment predicates (`IsBalancedSigning`,
     `IsUniformSigning`, `exists_two_balancedSignings`, `uniformSignings_distinct_and_not_balanced`).
4. [`Papers.arxiv_2508_14605.TypeTwo`](Papers/arxiv_2508_14605/TypeTwo.lean) (Section 3):
   - Canonical degree-2 monomial `degTwoMonomial` and EA-equivalence of all quadratic monomials
     `x_i x_j` ($i \neq j$) (`isEAEquivalent_degTwoMonomial_of_ne`).
   - Type 2 vector characterization (`IsTypeTwoVector`, `IsTypeTwoVector.card_nonzero_eq_four`,
     `IsTypeTwoVector.card_pos_eq_one_or_three`, `isTypeTwoVector_iff_exists_isEAEquivalent`).
5. [`Papers.arxiv_2508_14605.QuadrupleBound`](Papers/arxiv_2508_14605/QuadrupleBound.lean) (Section 4, Eq. `specific`):
   - Matching-signature quadruples (`IsMatchingQuadruple`, `matchingQuadrupleFinset`) and double
     Cauchy–Schwarz lower bound $m_n^4 \leq s_n^4 |Q_n|$
     (`pow_four_twoRegularCount_le_sigCount_mul_quadruple`).
   - Block construction (`blockSignedMatrix`) yielding 32 distinct Type 2 bent squares per
     matching quadruple (`thirtyTwo_mul_matchingQuadruple_le_bentCount`), positivity witness
     `twoBlockDiag` (`sigCount_pos`), and Equation `specific`
     (`bentCount_mul_sigCount_pow_four_ge`, `bentCount_ge_specific`).
6. [`Papers.arxiv_2508_14605.LowerBound`](Papers/arxiv_2508_14605/LowerBound.lean) (Sections 1 & 4, Eq. `mainresult`):
   - Elementary bounds on $m_n$ (`factorial_le_three_mul_numDerangements`,
     `factorial_sq_le_three_mul_pow_mul_twoRegularCount`, `twoRegularCount_le_pow`,
     `two_pow_mul_le_two_pow_mul_twoRegularCount`), asymptotic bounds on $s_n$ and $m_n$
     (`sigCount_logb_le`, `twoRegularCount_logb_eq`).
   - Exponential bound $2^{(n - 13) \cdot 2^{n/2}} \leq b_n$ for even $n \geq 14$
     (`bentCount_pow_lower_bound`) and **Theorem `mainresult`** (`bentCount_logb_ge`):
     for all even $n \geq 4$, $\log_2 b_n \geq n \cdot 2^{n/2} (1 + O(1/n))$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2508_14605'
```

## Formalization Notes

All formalizable compiled statements and proofs in `bent_squares_3.tex`
(`arXiv:2508.14605`) match the formalized Lean 4 statements directly.
