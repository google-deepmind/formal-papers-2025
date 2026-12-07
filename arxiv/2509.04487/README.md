# Formalization of *A symmetry approach to number tricks* (`arXiv:2509.04487v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A symmetry approach to number tricks*
- **Author(s)**: Håkon Kolderup
- **Copyright**: Copyright © 2026 Håkon Kolderup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04487 (`arXiv:2509.04487v4`); DOI: https://doi.org/10.4171/EM/573; Elem. Math. (2026), published online first
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Håkon Kolderup's paper *A symmetry approach to number tricks* (`arXiv:2509.04487v4`, `number_tricks.tex`, compiled lines 1–1047 ending at `\end{document}`).

The formalization establishes:
- The action of the integral symmetric group ring $\mathbb{Z}[\mathfrak{S}_n]$ on $\mathbb{Z}^n$ and on decimal digit vectors $V_n = \{0, 1, \dots, 9\}^n$, together with big-endian positional evaluation $\Phi : \mathbb{Z}^n \to \mathbb{Z}$ and its bijection onto $n$-digit numbers $\mathbb{N}_n = \{0, 1, \dots, 10^n - 1\}$.
- Right-to-left decimal normalization $N : \mathbb{Z}^n \to V_n$, algorithmic carries $(c_1, \dots, c_n)$, carry vectors $\mathbf{c}(u) = N(u) - u$, and the commutativity of normalization with positional evaluation modulo $10^n$.
- Formal number tricks (`IsFormalNumberTrick`) and spectator-friendly number tricks (`IsSpectatorFriendly`), together with the equivalence between spectator-friendliness (for tricks with nonzero output) and vanishing final algorithmic carry $c_1 = 0$.
- The finite partition of $V_n$ into carry cells $U_{\mathbf{e}}$, their linear-inequality characterization, constancy of the carry vector on each cell, cancellation of zero-divisor relations $f \circ g = 0$ in $\mathbb{Z}[\mathfrak{S}_n]$, and the resulting number-trick constancy theorem.
- Independence of the carry-cell partition from the left factor $f$ and singleton-cell refinement under $g = 10^k \mathrm{id}$ ($k \ge 1$) from the Section 3 remark following `\label{thm:main}`.
- Subgroup norm and character-twisted subgroup norm null relations (`\label{ex:null-rels}`(e)–(f)), including the Klein four-subgroup trick in $\mathfrak{S}_4$ outputting $1782$ on $\{a < d, b < c\}$.
- All worked examples and carry tables in the paper: the classical $1089$-trick (across $a > c$, $a = c$, $a < c$, with algorithmic carries and spectator-friendliness classification), the reversed $1089$-trick (spectator friendly only on $\{a + c \le 8, b \ge 5\}$, outputting $99$), the $(12)$ and $(23)$ transposition tables, the $7$-cell $(123)$ rotation table, the general $n$-cycle repunit divisibility theorem, the generalized digit-reversal relation, Figure `\label{figure}`'s $\mathfrak{S}_3$ Cayley table, and multi-term null-relation tricks $\sum_i f_i \circ g_i = 0$ including the two-step $\mathfrak{S}_3$ example outputting $999$ and the four-digit $D_4$ example outputting $10989$.

## Module Structure

| Module | Mathematical Content | Source Correspondence (`number_tricks.tex`) |
| :--- | :--- | :--- |
| `PaperLib.NumberTheory.CarryNormalization.Basic` | General base-$b$ digit cubes, positional evaluation, right-to-left carry normalization, telescoping congruence, and base-power scaling injectivity | Foundational arithmetic preliminaries |
| `Papers.arxiv_2509_04487.Basic` | Digit vectors $V_n$, $n$-digit numbers $\mathbb{N}_n$, normalization $N$, carry vector $\mathbf{c}$, formal and spectator-friendly number tricks, $c_1 = 0$ characterization, normalization modulo $10^n$, and `\label{thm:main}` | Section 1 (`Notation`), Section 2, Section 3 (`\label{def:N}`, Remark) |
| `Papers.arxiv_2509_04487.CellStructure` | Carry map $\Psi_g$, independence of carry cells from $f$, and maximal singleton refinement for $10^k \mathrm{id}$ ($k \ge 1$) | Section 3 Remark following `\label{thm:main}` (lines 892–899) |
| `Papers.arxiv_2509_04487.Examples` | Classical and reversed $1089$ tricks, `{a = b}` counterexample, noncommutativity witness, and $(12)$ / $(23)$ transposition tables | Section 2 (`\label{ex:1089-cells}`, `\label{ex:null-rels}`(a)), Section 3, Section 4 |
| `Papers.arxiv_2509_04487.SubgroupExamples` | Subgroup norms $N_H$, character norms $N_{H,\chi}$, and Klein four-subgroup trick outputting $1782$ on $\{a < d, b < c\}$ | Section 2 (`\label{ex:null-rels}`(e)–(f)) |
| `Papers.arxiv_2509_04487.NullRelationExamples` | $(123)$ rotation carry table ($7$ cells), general $n$-cycle repunit divisibility, generalized reversal tricks, $\mathfrak{S}_3$ Cayley table, and multi-term null-relation tricks including $\mathfrak{S}_3$ ($999$) and $D_4$ ($10989$) | Section 2 (`\label{ex:null-rels}`(b)–(d)), Section 4 (`\label{table}`, final examples) |
| `Papers.arxiv_2509_04487` | Top-level umbrella re-exporting `Basic`, `CellStructure`, `Examples`, `SubgroupExamples`, and `NullRelationExamples` | Full compiled paper (`arXiv:2509.04487v4`) |

## Formalization Notes

- **Typographical cell label following Definition `\label{def:trick}` (`number_tricks.tex:676`, `arXiv:2509.04487v4`)**: Immediately after `\label{def:trick}`, the text illustrates non-spectator-friendly triples for $\tau = (13)$, $f = 1 + \tau$, $g = 1 - \tau$ by writing "If on the other hand $U$ is $\{a = b\}$ or $\{a < c\}$..." (whereas `\label{ex:1089-cells}` at line 663 partitions $\mathbb{N}_3$ into $\{a > c\} \sqcup \{a = c\} \sqcup \{a < c\}$). On $\{v \in V_3 : a = b\}$, `trickEval 3 f1089 g1089` takes distinct values (`1089` at `![2, 2, 1]` and `0` at `![2, 2, 2]`), so it is not constant and does not form a formal number trick; `Papers.arxiv_2509_04487.ex_1089_eq_ab_not_formalNumberTrick` proves this counterexample, while the intended diagonal cell $\{a = c\}$ is formalized as a non-spectator-friendly formal number trick in `Papers.arxiv_2509_04487.ex_neg_eq`, `Papers.arxiv_2509_04487.ex_1089_isFormalNumberTrick`, and `Papers.arxiv_2509_04487.ex_1089_spectatorFriendly`.
