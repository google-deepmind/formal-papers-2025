# Prime and Co-prime Integer Matrices (`arXiv:2505.00862v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiang-Gen Xia and Guangpu Guo, *Prime and Co-prime Integer Matrices*
(`arXiv:2505.00862v4`).

## Formalization Notes

The following statement discrepancy was identified when formalizing Xiang-Gen Xia and Guangpu Guo,
*Prime and Co-prime Integer Matrices* (`arXiv:2505.00862v4`, `paper_2c.tex`):

### Section 3, Proposition 8 (`paper_2c.tex:670–688`)

- **Compiled statement**: Proposition 8 states that any nonsingular `D × D` integer matrix `A`
  can be uniquely factorized as a product of prime integer matrices up to reordering of the
  factors (where, per Section 2, `paper_2c.tex:288–293`, two integer matrices `M` and `N` are
  counted the same when `M = N U` for a unimodular integer matrix `U`).
- **Note**: While existence of a prime matrix factorization and uniqueness of
  both the number of non-unimodular prime factors and the multiset of their determinant absolute
  values hold in every dimension `D`, uniqueness of the prime factor matrices themselves up to
  right multiplication by unimodular matrices and permutation fails whenever `D ≥ 2`.
  Concretely, for `D = 2` and `A = \mathrm{diag}(2, 2)`,
  $$
  A
  = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}
    \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}
  = \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}
    \begin{pmatrix} 2 & 0 \\ -1 & 1 \end{pmatrix}.
  $$
  All four factor matrices have determinant `2` (a rational prime) and are therefore
  non-unimodular prime integer matrices. However,
  `Q₁ = [[1, 0], [1, 2]]` is not right-associated (`Q₁ = P * U` with `U` unimodular) to either
  `P₁ = [[2, 0], [0, 1]]` or `P₂ = [[1, 0], [0, 2]]` (every right multiple of `P₁` has even
  `(1, 1)` entry and every right multiple of `P₂` has even `(2, 1)` entry), and similarly
  `Q₂ = [[2, 0], [-1, 1]]` is not right-associated to `P₂`. In the source proof
  (`paper_2c.tex:676–687`), replacing each prime factor `P_i` by its Smith normal form
  `U_i \Lambda_i V_i` leaves unimodular matrices `V_i U_{i+1}` on the *left* of `\Lambda_{i+1}`,
  and left multiplication by a unimodular matrix need not preserve the right-associate class
  (or Hermite normal form) of `\Lambda_{i+1}`.
- **Lean formalization**:
  - Counterexample: [`proposition5_uniqueness_counterexample`](Papers/arxiv_2505_00862/GaussianIntegers.lean) exhibits the
    `2 × 2` factorization of `diag(2, 2)` above and proves that `Q₁` is not right-associated to
    `P₁` or `P₂` and `Q₂` is not right-associated to `P₂`.
  - Sharp positive statements: [`exists_prime_factorization`](Papers/arxiv_2505_00862/GaussianIntegers.lean) and
    [`exists_unimodular_mul_prime_factorization`](Papers/arxiv_2505_00862/GaussianIntegers.lean) establish existence of
    prime matrix factorizations; [`prime_factorization_det_multiset_unique`](Papers/arxiv_2505_00862/GaussianIntegers.lean)
    and [`prime_factorization_length_unique`](Papers/arxiv_2505_00862/GaussianIntegers.lean) establish uniqueness of the
    multiset of prime determinant absolute values and the number of non-unimodular prime factors.

## Source & Attribution

- **Title**: *Prime and Co-prime Integer Matrices*
- **Author(s)**: Xiang-Gen Xia, Guangpu Guo
- **Copyright**: Copyright © 2025 Xiang-Gen Xia, Guangpu Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00862 (`arXiv:2505.00862v4`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, corollaries, and worked examples in `arXiv:2505.00862v4` are
formalized in `namespace Papers.arxiv_2505_00862` and proved unconditionally **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). For Proposition 8,
which claims uniqueness of prime matrix factorizations up to reordering and right unimodular
multipliers, we prove existence of prime factorizations and uniqueness of the multiset of prime
determinant absolute values alongside a `2 × 2` counterexample showing that factor matrices
themselves are not unique up to right unimodular equivalence; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2505.00862.lean`](Papers/arxiv_2505_00862/) | Top-level entry module re-exporting all submodules. |
| [`Papers/arxiv-2505.00862/Defs.lean`](Papers/arxiv_2505_00862/Defs.lean) | Unimodular matrices, left divisibility, gcld, left coprimality, Bezout identity, right multiples, lcrm, equation `(1)`, right-associate equivalence, and Definition 1 (`IsPrimeMatrix`). |
| [`Papers/arxiv-2505.00862/PrimeMatrices.lean`](Papers/arxiv_2505_00862/PrimeMatrices.lean) | Smith diagonal decomposition, Propositions 1, 2, and 5, Corollaries 1 and 2, and the `2 × 2` commuting family `(2.2)`. |
| [`Papers/arxiv-2505.00862/HermiteNormalForm.lean`](Papers/arxiv_2505_00862/HermiteNormalForm.lean) | Existence and uniqueness of lower-triangular Hermite normal forms, `[M | N]` column reduction, Proposition 3, equation `(2.1)`, worked `4 × 4` example, Proposition 4, and the characterization of pairwise left co-prime prime matrices. |
| [`Papers/arxiv-2505.00862/GaussianIntegers.lean`](Papers/arxiv_2505_00862/GaussianIntegers.lean) | Gaussian integer matrix representation `(3.1)`, Propositions 6 and 7, counterexample `3`, worked example `4 ± 5i`, and Proposition 8 (existence, determinant multiset uniqueness, and `2 × 2` counterexample). |
| `## Formalization Notes` | Statement discrepancy and counterexample analysis for Proposition 8. |

## Source-to-Lean Correspondence

| Paper Reference | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2, Equation `(1)` | `isLCRM_flatten` | `Defs.lean` |
| Section 2, Definition 1 | `IsPrimeMatrix`, `IsConventionalPrime` | `Defs.lean` |
| Section 2, `[M | N]` coprimality | `isLeftCoprime_iff_exists_gl_concatCols` | `HermiteNormalForm.lean` |
| Section 2, Proposition 1 | `proposition1_different_prime_matrices_coprime` | `PrimeMatrices.lean` |
| Section 2, Proposition 2 | `proposition2_isPrimeMatrix_iff_det` | `PrimeMatrices.lean` |
| Section 2, Corollary 1 | `corollary1_smith_form_of_prime` | `PrimeMatrices.lean` |
| Section 2, Corollary 2 | `corollary2_pairwise_coprime_of_prime_det` | `PrimeMatrices.lean` |
| Section 2, Proposition 3 & `(2.1)` | `IsPrimeLowerHNF`, `primeLowerHNFMatrix`, `proposition7_hnf_of_nonunimodular_prime` | `HermiteNormalForm.lean` |
| Section 2, `4 × 4` HNF example | `example_four_by_four_prime_hnf` | `HermiteNormalForm.lean` |
| Section 2, Proposition 4 | `proposition8_coprime_of_different_hnf`, `proposition8_family_pairwise_coprime_of_different_hnf`, `pairwise_leftCoprime_prime_matrices_iff` | `HermiteNormalForm.lean` |
| Section 2, Proposition 5 & `(2.2)` | `proposition6_prod_eq_lcrm`, `commutingParamMatrix`, `commutingParamMatrix_prod_isLCRM` | `PrimeMatrices.lean` |
| Section 3, Equation `(3.1)` | `gaussianMatrix` | `GaussianIntegers.lean` |
| Section 3, Proposition 6 | `isPrimeMatrix_gaussianMatrix_iff`, `proposition3_prime_gaussianMatrix_imp_prime`, `proposition3_converse_counterexample` | `GaussianIntegers.lean` |
| Section 3, Proposition 7 | `proposition4_gaussian_coprime_iff_matrix_coprime`, `example_four_plus_five_i_coprime` | `GaussianIntegers.lean` |
| Section 3, Proposition 8 | `exists_prime_factorization`, `prime_factorization_det_multiset_unique`, `proposition5_uniqueness_counterexample` | `GaussianIntegers.lean` |
