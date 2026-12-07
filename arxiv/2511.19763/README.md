# Formalization of `arXiv:2511.19763`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A quadratic form of $p = 3k + 1$ primes** by Bat-Od Battseren and Bayarmagnai Gombodorj (`arXiv:2511.19763`, dated `2025-11-24`).

## Formalization Notes

The notes below record statement and formula discrepancies observed while formalizing Bat-Od Battseren and Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$ primes* (`arXiv:2511.19763`, dated `2025-11-24`), against the compiled LaTeX source `prime_numbers_in_a_quadratic_form.tex` (lines `1–219`, strictly before `\end{document}`). All four literal formula discrepancies below appear to be typographical slips in the typeset source; the intended definitions given by the matrix identities $T_1, \dots, T_{10}$ and adjacent interval endpoints are fully sound and are verified in Lean.

### Note

#### 1. Upper bound of $S_3$ (Section 2, line 112)

- **Source location**: `prime_numbers_in_a_quadratic_form.tex` (`arXiv:2511.19763`, dated `2025-11-24`), Section 2, line 112.
- **Printed formula**:
  $$S_3 = \{ (x, y, z) \in S : 12(y - 2z) < 60x \le 5(3x - 4z) \}.$$
- **Note**: For every positive integer triple $(x, y, z) \in \mathbb{N}_{>0}^3$, $5(3x - 4z) = 15x - 20z < 60x$, so the printed set $S_3$ is empty (`Papers.arxiv_2511_19763.literal_S3_empty`). Consequently, triples in the gap between $S_2$ and $S_4$ fail all ten printed predicates: for the prime $p = 19$ ($p > 3$, $p \equiv 1 \pmod 3$), the element $(1, 8, 2) \in \mathrm{TripleSet}(19)$ belongs to the intended region $S_3$ (`inPart 2`) but satisfies none of `literalInPart 0` through `literalInPart 9`.
- **Lean counterexample**: `Papers.arxiv_2511_19763.literal_S3_empty` and `Papers.arxiv_2511_19763.erratum_S3_partition_gap_witness` in `Papers/arxiv_2511_19763/ErrataWitnesses.lean`.
- **Formalized statement**: Replacing `3x` with `3y` gives $12(y - 2z) < 60x \le 5(3y - 4z)$ (`Papers.arxiv_2511_19763.inPart_two` in `Papers/arxiv_2511_19763/TripleAction.lean`), matching the lower bound $7(3y - 4z) < 84x$ of $S_4$ ($7 \cdot 60x = 5 \cdot 84x$ and $7 \cdot 5 = 5 \cdot 7$) and restoring the partition (`Papers.arxiv_2511_19763.existsUnique_inPart`) and the map $T_3(S_3) \subseteq S_7$.

#### 2. Upper bound of $S_8$ (Section 2, line 117)

- **Source location**: `prime_numbers_in_a_quadratic_form.tex` (`arXiv:2511.19763`, dated `2025-11-24`), Section 2, line 117.
- **Printed formula**:
  $$S_8 = \{ (x, y, z) \in S : 3y - z < 6x \le 6y \}.$$
- **Note**: Because $S_{10} = \{(x, y, z) \in S : y = x\}$, any triple $(x, x, z) \in S_{10}$ with $x, z \ge 1$ satisfies $3x - z < 6x \le 6x$, so the printed $S_8$ overlaps $S_{10}$ along all of $S_{10}$ rather than forming a disjoint partition. Moreover, $T_8(x, x, z) = (0, x, 3x + z) \notin \mathbb{N}_{>0}^3$, so the action of $T_8$ does not preserve $S$ on $S_{10}$. For the prime $p = 7$ ($p > 3$, $p \equiv 1 \pmod 3$), $(1, 1, 4) \in \mathrm{TripleSet}(7)$ lies in both literal $S_8$ (`literalInPart 7`) and $S_{10}$ (`literalInPart 9`), and `applyMatT 7 (1, 1, 4) = (0, 1, 7) ∉ TripleSet 7`.
- **Lean counterexample**: `Papers.arxiv_2511_19763.erratum_S8_overlap_witness` in `Papers/arxiv_2511_19763/ErrataWitnesses.lean`.
- **Formalized statement**: Replacing `6x ≤ 6y` with strict inequality $3y - z < 6x < 6y$ (`Papers.arxiv_2511_19763.inPart_seven` in `Papers/arxiv_2511_19763/TripleAction.lean`) separates $S_8$ ($x < y$), $S_{10}$ ($y = x$), and $S_9$ ($y < x$) and ensures the first coordinate $-x + y$ of $T_8(x, y, z)$ is strictly positive.

#### 3. First coordinate of $g|_{S_4}$ (Section 2, line 127)

- **Source location**: `prime_numbers_in_a_quadratic_form.tex` (`arXiv:2511.19763`, dated `2025-11-24`), Section 2, line 127.
- **Printed formula**:
  $$g(x, y, z) = (-7x + 2 - 2z,\ -12x + 4y - 3z,\ 12x - 3y + 4z) \quad \text{on } S_4.$$
- **Note**: The factor `y` is omitted from the term `2y` in the first coordinate (the matrix $T_4 = XA^3$ on line 156 has first row $(-7, 2, -2)$). For the prime $p = 163$ ($p > 3$, $p \equiv 1 \pmod 3$), the triple $(1, 16, 10) \in \mathrm{TripleSet}(163)$ belongs to $S_4$ (`inPart 3`), and the literal formula produces `(-25, 22, 4)` with $-25 \le 0$ and quadratic form value $3(-25)^2 + 22 \cdot 4 = 1963 \ne 163$, whereas `applyMatT 3 (1, 16, 10) = (5, 22, 4) ∈ TripleSet 163` (`inPart 3`).
- **Lean counterexample**: `Papers.arxiv_2511_19763.erratum_g_S4_witness` in `Papers/arxiv_2511_19763/ErrataWitnesses.lean`.
- **Formalized statement**: $g|_{S_4}(x, y, z) = (-7x + 2y - 2z,\ -12x + 4y - 3z,\ 12x - 3y + 4z)$, matching $T_4 = XA^3$ (`Papers.arxiv_2511_19763.applyMatT_three` in `Papers/arxiv_2511_19763/Matrices.lean`).

#### 4. Third coordinate of $g|_{S_8}$ (Section 2, line 131)

- **Source location**: `prime_numbers_in_a_quadratic_form.tex` (`arXiv:2511.19763`, dated `2025-11-24`), Section 2, line 131.
- **Printed formula**:
  $$g(x, y, z) = (-x + y,\ y,\ 6x - 3y - z) \quad \text{on } S_8.$$
- **Note**: The sign of $z$ in the third coordinate is printed as `- z` rather than `+ z` (contrasting with $T_8 = XA^5$ on line 156, whose third row is $(6, -3, 1)$, and with the fixed-point solution $(1, 2, (p - 3)/2) \in S_8$ on line 187). For the prime $p = 7$ ($p > 3$, $p \equiv 1 \pmod 3$), $(1, 2, 2) \in \mathrm{TripleSet}(7)$ lies in strict $S_8$ (`inPart 7`), yet the literal formula yields `(1, 2, -2)` with $-2 \le 0$ and quadratic form value $3(1)^2 + 2(-2) = -1 \ne 7$, whereas `applyMatT 7 (1, 2, 2) = (1, 2, 2)`.
- **Lean counterexample**: `Papers.arxiv_2511_19763.erratum_g_S8_witness` in `Papers/arxiv_2511_19763/ErrataWitnesses.lean`.
- **Formalized statement**: $g|_{S_8}(x, y, z) = (-x + y,\ y,\ 6x - 3y + z)$, matching $T_8 = XA^5$ (`Papers.arxiv_2511_19763.applyMatT_seven` in `Papers/arxiv_2511_19763/Matrices.lean`).

### Formalization Notes

- **Explicit fixed-point exclusion for $S_7$ and $S_9$**: In the enumerated fixed-point list on lines 165–192 of Section 2, the paper covers $S_1, S_2, S_3, S_4, S_5, S_6, S_8, S_{10}$ and leaves $S_7$ and $S_9$ implicit (having noted $g(S_9) \subseteq S_1$ and $T_3 T_7 = I_3$ on lines 158–159). Both regions are ruled out explicitly in `Papers/arxiv_2511_19763/MainTheorem.lean` (`Papers.arxiv_2511_19763.no_fixedPoint_S7` and `Papers.arxiv_2511_19763.no_fixedPoint_S9`).

## Source & Attribution

- **Title**: *A quadratic form of $p = 3k + 1$ primes*
- **Authors**: Bat-Od Battseren, Bayarmagnai Gombodorj
- **Copyright**: Copyright © 2025 the authors (no explicit copyright notice appears in the compiled LaTeX source; original authorship and copyright are retained under the license below)
- **Source**: [https://arxiv.org/abs/2511.19763](https://arxiv.org/abs/2511.19763) (`arXiv:2511.19763v1`, dated `2025-11-24`; provenance recorded in `SOURCE_LICENSE.txt`; no separate `arxiv_metadata.json` or DOI is supplied in the staged source directory)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the original preprint and this formalization are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2511_19763.lean`, `Papers/arxiv_2511_19763/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, proofs, and table of prime examples from `prime_numbers_in_a_quadratic_form.tex` into Lean 4. It incorporates repairs to four typographical formula discrepancies documented in `## Formalization Notes` and explicit fixed-point elimination for regions $S_7$ and $S_9$. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All compiled mathematical results in `prime_numbers_in_a_quadratic_form.tex` (Sections 1 and 2, strictly before `\end{document}`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven external pillars or open-conjecture assumptions:

- **Section 1**: Fermat's sum-of-two-squares characterization ($p = x^2 + 4y^2 \iff p \equiv 1 \pmod 4$), the fixed-point congruence $|S| \equiv |S^G| \pmod q$ for finite $q$-groups, and the unique representation $p = x^2 + 3y^2$ ($x, y > 0$) for primes $p \equiv 1 \pmod 3$.
- **Section 2**: Unimodular $3 \times 3$ integer matrices $B, X, A = BX$ and piecewise matrices $T_1, \dots, T_{10}$ preserving $3x^2 + yz$; the triple set $S_p = \{(x, y, z) \in \mathbb{N}_{>0}^3 : 3x^2 + yz = p\}$; the coordinate-swap involution $g_0$; the repaired ten-region partition $S_1, \dots, S_{10}$ and second involution $g$; complete fixed-point analysis across all ten regions (including $S_7$ and $S_9$, whose explicit items are omitted in the paper's enumerated list); **Theorem A** ($p = a^2 + ab + b^2 \iff p = 3 \text{ or } p \equiv 1 \pmod 3$); and verification of all 16 table entries.
- **Discrepancy Witnesses**: Exact transcriptions of the four literal printed formula discrepancies (upper bounds of $S_3$ and $S_8$, and piecewise branches $g|_{S_4}$ and $g|_{S_8}$) together with compiling counterexamples on genuine `TripleSet p` inhabitants satisfying $p$ prime, $p > 3$, and $p \equiv 1 \pmod 3$.

## Module Structure & Theorem Correspondence

| Module | Source Reference (`.tex` lines) | Key Declarations (`Papers.arxiv_2511_19763.*`) |
|:--- |:--- |:--- |
| `Preliminaries` | Section 1, Theorem 1 (`81–83`) | `prime_eq_sq_add_four_mul_sq_iff` |
| `Preliminaries` | Section 1, Lemma 2 (`85–87`) | `primeGroup_card_modEq_fixedPoints` |
| `Preliminaries` | Section 1, Theorem 3 (`95–97`) | `existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one`, `prime_mod_three_eq_one_iff_existsUnique` |
| `Matrices` | Section 2, $B, X, A, T_1, \dots, T_{10}$ (`138–160`) | `matB`, `matX`, `matA`, `matT`, `applyMatT`, `quadForm3`, `quadForm3_applyMatT`, `matT_zero_mul_eight`..`matT_nine_eq_one` |
| `TripleAction` | Section 2, $S$, $g_0$, $G_0$ (`103–106`) | `TripleSet`, `tripleFinset`, `g0Equiv`, `g0Group`, `card_fixedPoints_g0Group_eq_one`, `odd_card_tripleSet` |
| `TripleAction` | Section 2, $S_1\dots S_{10}$, $g$, $G$ (`108–164`) | `inPart`, `existsUnique_inPart`, `partIndex`, `pairIndex`, `inPart_pairIndex_applyMatT`, `gEquiv`, `gGroup`, `odd_card_fixedPoints_gGroup` |
| `MainTheorem` | Section 2, fixed-point cases (`165–192`) | `no_fixedPoint_S1`..`no_fixedPoint_S9`, `fixedPoint_S8_mem`, `eq_of_mem_fixedPoints_S8`, `fixedPoint_S10_mem`, `eq_of_mem_fixedPoints_S10` |
| `MainTheorem` | Section 2, $S_5$ extraction & Theorem A (`91–93`, `193–212`) | `odd_card_fixedPoints_S5`, `exists_fixedPoint_S5`, `eq_sq_add_mul_add_sq_of_fixedPoint_S5`, `prime_eq_sq_add_mul_add_sq_iff`, `table_primes_verified` |
| `ErrataWitnesses` | Section 2, literal discrepancies (`110–131`) | `literalInPart`, `literalG4`, `literalG8`, `literal_S3_empty`, `erratum_S3_partition_gap_witness`, `erratum_S8_overlap_witness`, `erratum_g_S4_witness`, `erratum_g_S8_witness` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2511_19763
lake exe axioms --module Papers.arxiv_2511_19763
```
