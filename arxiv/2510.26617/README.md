# `arXiv:2510.26617v1` — On Diophantine Triples Containing a Triangular Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

- **Author**: Marija Bliznac Trebješanin
- **Title**: *On Diophantine triples containing a triangular number*
- **Source**: `arxiv_sub.tex` (`arXiv:2510.26617v1`, *Mathematica Slovaca*, DOI `10.1515/ms-2025-1077`)
- **Umbrella module**: `Papers.arxiv_2510_26617` (`Papers/arxiv_2510_26617.lean`)

## Source & Attribution

- **Title**: *On Diophantine triples containing a triangular number*
- **Author(s)**: Marija Bliznac Trebješanin
- **Copyright**: Copyright © 2025 Marija Bliznac Trebješanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26617 (`arXiv:2510.26617v1`); DOI: https://doi.org/10.1515/ms-2025-1077; Mathematica Slovaca (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

- Generalized $D(n)$-sets and $D(n)$-$m$-tuples: `Finset.IsDiophantineSet` and `Finset.IsDiophantineTuple` on `Finset ℕ` (`PaperLib.NumberTheory.DiophantineTuple.Basic`).
- Ordinary triangular numbers: `Nat.polygonalNumber 3` (`PaperLib.NumberTheory.PolygonalNumber.Defs`).

## Module Structure & Source Correspondence

| Module | Source lines / labels (`arxiv_sub.tex`) | Key declarations |
| :--- | :--- | :--- |
| `PaperLib.NumberTheory.DiophantineTuple.Basic` | Section 1, lines 38–41 | `Finset.IsDiophantineSet`, `Finset.IsDiophantineTuple`, `Finset.isDiophantineTuple_arkin_hoggatt_bergum`, `Finset.isDiophantineTuple_fermat` |
| `Papers.arxiv_2510_26617.DeshpandeQuadruple` | Section 1, lines 44–57; Section 2, line 130 | `Papers.arxiv_2510_26617.card_triangularGrid_eq_polygonalNumber_three`, `Papers.arxiv_2510_26617.sum_Icc_one_eq_polygonalNumber_three`, `Papers.arxiv_2510_26617.eight_mul_polygonalNumber_three_add_one`, `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_quadruple`, `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_triple`, `Papers.arxiv_2510_26617.not_isDiophantineTuple_intro_verbatim_one_one`, `Papers.arxiv_2510_26617.not_forall_isDiophantineTuple_intro_verbatim`, `Papers.arxiv_2510_26617.isDiophantineTuple_intro_repaired` |
| `Papers.arxiv_2510_26617.TriangularRecurrences` | Section 2, lines 71–96, 128 | `Papers.arxiv_2510_26617.polygonalNumber_three_eight_mul_add`, `Papers.arxiv_2510_26617.triParamR1`, `Papers.arxiv_2510_26617.isDiophantineTuple_pair_polygonalNumber_three`, `Papers.arxiv_2510_26617.isDiophantineTuple_triple_polygonalNumber_three_eight_r1`, `Papers.arxiv_2510_26617.triParamS`, `Papers.arxiv_2510_26617.triParamS_add_one`, `Papers.arxiv_2510_26617.triIndexN`, `Papers.arxiv_2510_26617.triParamT`, `Papers.arxiv_2510_26617.strictMono_triParamS`, `Papers.arxiv_2510_26617.strictMono_triIndexN` |
| `Papers.arxiv_2510_26617.TriangularClosedForms` | Section 2, lines 98–111 | `Papers.arxiv_2510_26617.triAlpha`, `Papers.arxiv_2510_26617.triBeta`, `Papers.arxiv_2510_26617.triLambdaOne`, `Papers.arxiv_2510_26617.triLambdaTwo`, `Papers.arxiv_2510_26617.coe_triParamS_eq_real`, `Papers.arxiv_2510_26617.coe_triIndexN_zero_ne_real_rhs`, `Papers.arxiv_2510_26617.not_forall_coe_triIndexN_eq_real`, `Papers.arxiv_2510_26617.coe_triIndexN_eq_real`, `Papers.arxiv_2510_26617.coe_triParamT_eq_real` |
| `Papers.arxiv_2510_26617.TriangularTriples` | Theorem 1 (`\label{tm_1}`, lines 63–65); Section 2, lines 80–85, 114–154; Remark, lines 156–160 | `Papers.arxiv_2510_26617.two_mul_triIndexN_add_one_mul_polygonalNumber_three`, `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul`, `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_zero_mul_add_two`, `Papers.arxiv_2510_26617.polygonalNumber_three_triIndexN_succ_mul_add_two`, `Papers.arxiv_2510_26617.triDiophantineTriple`, `Papers.arxiv_2510_26617.triDiophantineTriple_zero`, `Papers.arxiv_2510_26617.isDiophantineTuple_triDiophantineTriple`, `Papers.arxiv_2510_26617.infinite_isDiophantineTuple_polygonalNumber_three`, `Papers.arxiv_2510_26617.standing_hypotheses_witness`, `Papers.arxiv_2510_26617.triDiophantineTriple_ne_add_four_mul`, `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_15_90_of_pos`, `Papers.arxiv_2510_26617.ne_triDiophantineTriple_2_15_153_of_pos`, `Papers.arxiv_2510_26617.ne_triDiophantineTriple_1_63_370_of_pos` |

## Formalization Notes

All downstream proofs of Theorem 1 and the Section 2 construction hold in full generality under standard Lean axioms (`Papers.arxiv_2510_26617.standing_hypotheses_witness` confirms joint satisfiability of the standing hypotheses). Two minor statement discrepancies in `arxiv_sub.tex` (`arXiv:2510.26617v1`) are recorded with formal counterexamples and sharp repairs under standard Lean axioms, along with two minor typographical adjustments:

1. **Introductory $D(m^2)$-triple index (`arxiv_sub.tex`, Section 1, lines 55–57, `arXiv:2510.26617v1`)**:
   The text states that for each positive integer $m$ and any positive integer $n$, $\{T_n, T_{n+m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ is a $D(m^2)$-triple. Comparing with Section 2 (lines 71–73, where $2r_1 = n^2 + (4m+1)n + 2m$ and the initial triple is $\{T_n, T_{n+4m}, T_{8r_1}\}$), the middle index $n + m$ is a typographical slip for $n + 4m$: at $m = 1, n = 1$, the literal set $\{T_1, T_2, T_{32}\} = \{1, 3, 528\}$ gives $3 \cdot 528 + 1 = 1585$, which lies strictly between $39^2 = 1521$ and $40^2 = 1600$.
   - Counterexamples: `Papers.arxiv_2510_26617.not_isDiophantineTuple_intro_verbatim_one_one` (at $m = 1, n = 1$) and `Papers.arxiv_2510_26617.not_forall_isDiophantineTuple_intro_verbatim` (universal negation).
   - Sharp repair: `Papers.arxiv_2510_26617.isDiophantineTuple_intro_repaired` proves $\{T_n, T_{n+4m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ is a $D(m^2)$-triple for all $m > 0$ and $n > 0$.

2. **Index restriction $k \ge 1$ in the closed form for $N_k$ (`arxiv_sub.tex`, Section 2, line 108, `arXiv:2510.26617v1`)**:
   Line 99 explicitly restricts the closed form for $s_k$ to $k \ge 1$, whereas line 108 displays $N_k = \frac{8\alpha}{\alpha^2 - 1}(\lambda_1 \alpha^k - \lambda_2 \beta^k) - \frac{1}{2}$ without repeating $k \ge 1$. Since $N_0 = n$ is defined separately on line 80 and the recurrence $N_{k+2} = 8 s_k + N_k$ (line 88) begins at $k \ge 1$, evaluating the radical expression at $k = 0$ yields $0$ for all $m \in \mathbb{N}$ and $n > 0$ (since $\lambda_1 - \lambda_2 = \frac{1}{4}\sqrt{n(n+1)}$ and $\frac{8\alpha}{\alpha^2 - 1} = \frac{2}{\sqrt{n(n+1)}}$), which differs from $N_0 = n > 0$. Theorem 1 and all inductive reduction steps use the closed form solely for $k \ge 1$.
   - Counterexamples: `Papers.arxiv_2510_26617.coe_triIndexN_zero_ne_real_rhs` (at $k = 0$ for any $n > 0$) and `Papers.arxiv_2510_26617.not_forall_coe_triIndexN_eq_real` (universal negation).
   - Sharp repair: `Papers.arxiv_2510_26617.coe_triIndexN_eq_real` proves the closed form for all $n > 0$ and $k \ge 1$.

3. **Typographical variable-case and subscript adjustments (`arxiv_sub.tex`, lines 130 and 157)**:
   Line 130 writes $8 T_n + 1 = (2N + 1)^2$ with uppercase $N$ instead of lowercase $n$ (formalized consistently as `Papers.arxiv_2510_26617.eight_mul_polygonalNumber_three_add_one`), and the Remark on line 157 writes $T_{8r}$ as shorthand for $T_{8r_1}$ from line 73 (formalized via `Papers.arxiv_2510_26617.triParamR1`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2510_26617'
```
