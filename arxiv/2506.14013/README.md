# `arXiv:2506.14013` — Four Squares from Three Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

- **Authors**: Andrej Dujella, László Szalay
- **Title**: *Four squares from three numbers*
- **Source**: `four-squares.tex` (`arXiv:2506.14013v1`, 2025-06-16 snapshot; no separate arXiv version metadata file was staged alongside the source)
- **Root module**: `Papers.arxiv_2506_14013` (`Papers/arxiv_2506_14013.lean`)

## Formalization Notes

Two index discrepancies in Section 2 of `four-squares.tex` (the `n = 4` vs `n = 5` attribution of the numerical example on lines 186–188, and the negative-index notation `-A_{-n}` / `R_{-n}` for $n \le -1$ on lines 136 and 145) are documented with compiling Lean disproofs and exact values in [Formalization Notes](#formalization-notes).

Source file: `four-squares.tex`
(Andrej Dujella and László Szalay, *Four squares from three numbers*, 2025-06-16 snapshot; no separate arXiv version metadata file was staged alongside the source).

---

### 1. Index shift ($n = 4$ vs $n = 5$) in the Section 2 numerical example

1. **Exact source location**: `four-squares.tex`, Section 2, lines 186–188 (`arXiv:2506.14013`):
   > "For example, by taking $n=4$, we have $x=209$, $y=56$, and we get
   > $a=1435208$, $r=2347998213$, $b=3841321681771$, $c=3846019113405$,
   > and $abc+1=4604722693427179^2$."

2. **Mathematical counterexample**: Under the paper's definitions $P_0 = 0$, $P_1 = 1$, $P_n = 4 P_{n-1} - P_{n-2}$ (line 150) and $x = P_{n+1}$, $y = P_n$ (line 155), taking $n = 4$ indeed gives $x = P_5 = 209$ and $y = P_4 = 56$, from which $A_4 = x + 2y = 321$, $a_4 = 5x^2 - 12xy + 8y^2 = 103045 \ne 1435208$, $r_4 = 45133154$, $b_4 = 19768077927$, $c_4 = 19858447280$, and $a_4 b_4 c_4 + 1 = 6360164202601^2$. The printed quintuple $(1435208, 2347998213, 3841321681771, 3846019113405, 4604722693427179)$ arises instead at $n = 5$, where $x = P_6 = 780$ and $y = P_5 = 209$.

3. **Compiling Lean disproof** (`Papers/arxiv_2506_14013/Main.lean`, in `namespace Papers.arxiv_2506_14013`):
   - `not_fourSqTriple_four_eq_printed`: proves `fourSqTripleA 4 ≠ 1435208`, `fourSqPolyA 209 56 ≠ 1435208`, and `fourSqPolyA 780 209 = 1435208`.

4. **Sharp amended statements** (`Papers/arxiv_2506_14013/Main.lean`, in `namespace Papers.arxiv_2506_14013`):
   - `fourSqTriple_four_eq`: establishes the exact values at $n = 4$ ($x = P_5 = 209$, $y = P_4 = 56$).
   - `fourSqTriple_five_eq`: establishes the exact values at $n = 5$ ($x = P_6 = 780$, $y = P_5 = 209$), matching the printed quintuple.

---

### 2. Negative-index sign notation (`-A_{-n}` and `R_{-n}` for $n \le -1$)

1. **Exact source locations**: `four-squares.tex`, Section 2 (`arXiv:2506.14013`):
   - Line 136: *"while for $n \le -1$, the elements of the sequence $-A_{-n}$ are: $2, 9, 34, 127, 474, \ldots$."*
   - Line 145: *"so for $n \le -1$, the elements of the sequence $R_{-n}$ are: $1, 3, 12, 46, \ldots$."*

2. **Mathematical counterexample**: When $n \le -1$, the negated subscript $-n$ is $\ge 1$, so at $n = -1$ the literal expressions evaluate to $-A_{-(-1)} = -A_1 = -6 \ne 2$ and $R_{-(-1)} = R_1 = 8 \ne 1$. The listed sequences $2, 9, 34, 127, 474, \ldots$ and $1, 3, 12, 46, \ldots$ are $-A_n$ and $R_n$ for $n = -1, -2, -3, -4, \ldots$ (equivalently $-A_{-k}$ and $R_{-k}$ for $k \ge 1$).

3. **Compiling Lean disproofs** (`Papers/arxiv_2506_14013/Main.lean`, in `namespace Papers.arxiv_2506_14013`):
   - `not_neg_fourSqA_neg_indices`: proves `-fourSqA (-(-1)) ≠ 2 ∧ -fourSqA (-1) = 2`.
   - `not_fourSqR_neg_indices`: proves `fourSqR (-(-1)) ≠ 1 ∧ fourSqR (-1) = 1`.

4. **Sharp amended statements** (`Papers/arxiv_2506_14013/Sequences.lean`, in `namespace Papers.arxiv_2506_14013`):
   - `neg_fourSqA_values_neg`: proves `-fourSqA (-1) = 2`, `-fourSqA (-2) = 9`, `-fourSqA (-3) = 34`, `-fourSqA (-4) = 127`, `-fourSqA (-5) = 474`.
   - `fourSqR_values_neg`: proves `fourSqR (-1) = 1`, `fourSqR (-2) = 3`, `fourSqR (-3) = 12`, `fourSqR (-4) = 46`.

## Source & Attribution

- **Title**: *Four squares from three numbers*
- **Authors**: Andrej Dujella, László Szalay
- **Copyright**: Copyright © 2025 Andrej Dujella and László Szalay (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2506.14013](https://arxiv.org/abs/2506.14013) (`arXiv:2506.14013`, 2025-06-16 snapshot; MSC 2020: `11D09`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties or conditions of any kind (see Section 5 of `CC BY 4.0` at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2506_14013.lean`, `Papers/arxiv_2506_14013/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and mechanically verifying its mathematical definitions, theorem statements, and proofs in Lean 4 (together with the statement discrepancies documented in [Formalization Notes](#formalization-notes)). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Foundations (`0` `sorry`, under standard Lean axioms)**: Every declaration in `Papers.arxiv_2506_14013` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses.
- **Reused general foundations**:
  - Generalized $D(n)$-sets, $D(n)$-$m$-tuples, Fermat's quadruple, and the Arkin–Hoggatt–Bergum family: `Finset.IsDiophantineSet`, `Finset.IsDiophantineTuple`, `Finset.isDiophantineTuple_fermat`, `Finset.isDiophantineTuple_quadruple_family` (`PaperLib.NumberTheory.DiophantineTuple.Basic`).
  - Euler-regular $D(1)$-triples: `Finset.IsEulerRegularTriple`, `Finset.isEulerRegularTriple_euler_triple` (`PaperLib.NumberTheory.DiophantineTuple.RegularQuadruple`).
  - Second-order Lucas sequences and Binet/Cassini identities: `LinearRecurrence.lucasU`, `LinearRecurrence.sub_mul_lucasU_eq_sub_pow`, `LinearRecurrence.lucasU_sq_sub_mul` (`PaperLib.Algebra.LinearRecurrence.Lucas`).
- **Complete compiled-source coverage**:
  1. **Section 1 (Introduction & Theorem 1, `Main.lean`)**: `Papers.arxiv_2506_14013.IsFourSquareTriple` (with equivalence to `Finset.IsDiophantineTuple 1 3` + $1 < a, b, c$ + square $abc + 1$), the introductory $D(1)$-quadruple family, degenerate $a = 1$ family $\{1, k^2 - 1, (k + 1)^2 - 1\}$ ($k \ge 2$), verification of all 10 Brown triples, and both tuple (`infinite_isFourSquareTriple`) and `Finset` (`infinite_finset_isFourSquareTriple`) formulations of Theorem 1.
  2. **Section 2 (Recursive Sequences, `Sequences.lean`)**: two-sided integer recurrences $A_n$ (`fourSqA`), $R_n$ (`fourSqR`), and $P_n$ (`fourSqP`), uniqueness theorems, Binet formula over $\mathbb{R}$ (`fourSqP_binet`), homogeneous Pell identity $x^2 - 4xy + y^2 = 1$ (`fourSqP_hom`), representations $A_n = x + 2y$ and $R_n = \frac{1}{2}(5x - 3y - 1)$, and strict growth on $\mathbb{N}$.
  3. **Section 2 (Parametric Polynomial Family & Examples, `Construction.lean`, `Main.lean`)**: all 15 observed $(A^2 + 4, b, c)$ triples, polynomial expressions for $a, r, b, c, K$ over $\mathbb{Q}$ and $\mathbb{Z}$, the $abc$ factorization and $abc + 1 = K^2$ identity, the smaller-triple construction $r_{\mathrm{small}} = A_n^2 R_{n-1} - A_{n-1} - 2$ (`isFourSquareTriple_small_family` for $n \ge 1$), strict ordering $1 < a_n < b_n < c_n$, and exact numerical values at $n = 4$ and $n = 5$.

## Section-to-Module Mapping

All project declarations live in `namespace Papers.arxiv_2506_14013`.

| Compiled Source (`four-squares.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2506_14013.*`) |
|:--- |:--- |:--- |
| Sec. 1, lines 70–72 (Fermat quadruple & $D(1)$-quadruple family) | [`Main.lean`](Papers/arxiv_2506_14013/Main.lean) | `Finset.isDiophantineTuple_fermat` (`PaperLib`), `isDiophantineTuple_quadruple_family_one` |
| Sec. 1, lines 86–96 (`a = 1` degenerate family & Brown's 10 triples) | [`Main.lean`](Papers/arxiv_2506_14013/Main.lean) | `IsFourSquareTriple`, `isFourSquareTriple_iff_squares`, `isFourSquareTriple_iff_isDiophantineTuple`, `isFourSquare_one_iff_isDiophantineTuple`, `isDiophantineTuple_degenerate_one`, `infinite_degenerate_one_triples`, `isFourSquareTriple_brown_examples` |
| Sec. 1, Theorem 1 (`\label{tm1}`, lines 100–103) | [`Main.lean`](Papers/arxiv_2506_14013/Main.lean) | `infinite_isFourSquareTriple`, `infinite_finset_isFourSquareTriple` |
| Sec. 2, lines 107–130 (regular triples & 15 observed examples) | [`Main.lean`](Papers/arxiv_2506_14013/Main.lean) | `isEulerRegularTriple_of_regular`, `isFourSquareTriple_observed_examples` |
| Sec. 2, lines 132–161 (sequences $A_n, R_n, P_n$) | [`Sequences.lean`](Papers/arxiv_2506_14013/Sequences.lean) | `fourSqP`, `fourSqP_binet`, `fourSqP_hom`, `fourSqA`, `fourSqA_eq_fourSqP`, `fourSqR`, `two_mul_fourSqR_eq_fourSqP`, `coe_fourSqR_eq_rat`, `three_mul_fourSqP_lt_succ` |
| Sec. 2, lines 146, 162–181 (polynomial identities, $abc$, $abc + 1 = K^2$, small family) | [`Construction.lean`](Papers/arxiv_2506_14013/Construction.lean) | `fourSqARat`, `fourSqRRat`, `fourSqBRat`, `fourSqCRat`, `fourSqKRat`, `fourSqARat_mul_BRat_add_one`, `fourSqARat_mul_BRat_mul_CRat_eq`, `fourSqARat_mul_BRat_mul_CRat_add_one_eq_sq`, `fourSqRSmallRat`, `fourSqBSmallRat`, `fourSqCSmallRat`, `fourSqKSmallRat`, `fourSqPolyA`, `fourSqPolyR`, `fourSqPolyB`, `fourSqPolyC`, `fourSqPolyK`, `one_lt_fourSqPoly_ordered` |
| Sec. 2, lines 142, 146, 165–188 (constructed triples, small family, $n = 4$ / $n = 5$) | [`Main.lean`](Papers/arxiv_2506_14013/Main.lean) | `fourSqTripleA`, `fourSqTripleR`, `fourSqTripleB`, `fourSqTripleC`, `fourSqTripleK`, `fourSqTriple_sequence_formulas`, `isFourSquareTriple_fourSqTriple`, `isFourSquareTriple_small_family`, `strictMono_fourSqTripleA`, `fourSqTriple_four_eq`, `fourSqTriple_five_eq`, `not_fourSqTriple_four_eq_printed` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2506_14013'
```
