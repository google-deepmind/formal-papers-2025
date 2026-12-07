# Remark on a Determinant Involving Prime Numbers (`arXiv:2512.20684v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huan Xiao, *Remark on a determinant involving prime numbers* (`arXiv:2512.20684v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Remark on a determinant involving prime numbers*
- **Author(s)**: Huan Xiao
- **Copyright**: Copyright © 2025 Huan Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20684 (`arXiv:2512.20684v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the entire compiled content of `Remark_on_a_determinant_involving_prime_numbers.tex` (`arXiv:2512.20684v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General determinant formula (`Papers.arxiv_2512_20684.RankOneDeterminant`)**:
  - Formalizes the $n \times n$ matrix `onesAddDiag a` with diagonal entries $1 + a_i$ and off-diagonal entries $1$.
  - Formalizes both elementary elimination steps of the paper's proof: subtracting row $1$ from rows $2, \dots, n$ (`rowReducedOnesAddDiag`, `det_onesAddDiag_eq_det_rowReduced`) and adding $(a_1 / a_i) c_i$ to column $1$ (`colReducedOnesAddDiag`, `det_rowReduced_eq_det_colReduced`), followed by upper-triangular determinant evaluation (`det_colReducedOnesAddDiag`).
  - Proves the Proposition (`det_onesAddDiag_eq_one_add_sum_inv_mul_prod`) over an arbitrary field $K$ whenever $\prod_{k=1}^n a_k \neq 0$, as well as its division-free extension (`det_onesAddDiag_commRing`) over any commutative ring $R$.
- **Prime-diagonal specialization (`Papers.arxiv_2512_20684.PrimeDeterminant`)**:
  - Defines the $n \times n$ matrix `primeDiagOnes n R` whose diagonal contains the first $n$ primes $p_1 = 2, p_2 = 3, \dots, p_n$ (`Nat.nth Nat.Prime`) and whose off-diagonal entries are $1$, together with its determinant `primeDet n R` ($D_n$).
  - Proves the Corollary (`primeDet_eq_one_add_sum_inv_mul_prod`) over any characteristic-zero field $K$, the commutative-ring closed form (`primeDet_eq_prod_add_sum_erase`), the recurrence `primeDet_succ` ($D_{n+1} = (p_{n+1} - 1) D_n + \prod_{k=1}^n (p_k - 1)$), and the first six values `2, 5, 22, 140, 1448, 17856` of OEIS A067549 (`primeDet_one` through `primeDet_six`).
- **Indexing convention**: In `Remark_on_a_determinant_involving_prime_numbers.tex`, sequences and matrix indices are $1$-indexed ($k = 1, \dots, n$, with $p_1 = 2, p_2 = 3, \dots$). In Lean 4, indices range over `Fin n` ($k = 0, \dots, n - 1$), and `Nat.nth Nat.Prime k` denotes the $(k + 1)$-st prime (`Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, etc.).

## Statement-to-Declaration Map

| Source reference (`arXiv:2512.20684v1`) | Lean declaration |
| :--- | :--- |
| Definition of $D_n$ (lines 48–56) | `Papers.arxiv_2512_20684.primeDiagOnes`, `Papers.arxiv_2512_20684.primeDet` |
| OEIS A067549 values $2, 5, 22, 140, 1448, 17856$ (line 57) | `Papers.arxiv_2512_20684.primeDet_one` – `Papers.arxiv_2512_20684.primeDet_six` |
| Recurrence relation for $D_n$ (line 58) | `Papers.arxiv_2512_20684.primeDet_succ` |
| Proposition: $d_n = \left(1 + \sum_{k=1}^n \frac{1}{a_k}\right) a_1 \cdots a_n$ (lines 60–70, eq. `(0.4)`) | `Papers.arxiv_2512_20684.det_onesAddDiag_eq_one_add_sum_inv_mul_prod` |
| Step 1 row reduction $r_i - r_1$ (lines 71–80, eq. `(0.1)`) | `Papers.arxiv_2512_20684.rowReducedOnesAddDiag`, `Papers.arxiv_2512_20684.det_onesAddDiag_eq_det_rowReduced` |
| Step 2 column reduction $c_1 + \frac{a_1}{a_i} c_i$ (lines 81–97, eqs. `(0.2)`–`(0.3)`) | `Papers.arxiv_2512_20684.colReducedOnesAddDiag`, `Papers.arxiv_2512_20684.det_rowReduced_eq_det_colReduced`, `Papers.arxiv_2512_20684.det_colReducedOnesAddDiag`, `Papers.arxiv_2512_20684.pivot_eq_mul_one_add_sum_inv` |
| Corollary: $D_n = \left(1 + \sum_{k=1}^n \frac{1}{p_k - 1}\right) \prod_{k=1}^n (p_k - 1)$ (lines 104–114, eq. `(0.5)`) | `Papers.arxiv_2512_20684.primeDet_eq_one_add_sum_inv_mul_prod` |

## Formalization Notes

None.

## Building

```bash
lake build
```
