# Formalization of `arXiv:2512.21401` ("Properties of plactic monoid centralizers")

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Properties of plactic monoid centralizers*
- **Author(s)**: Bruce E. Sagan, Chenchen Zhao
- **Copyright**: Copyright © 2025 Bruce E. Sagan, Chenchen Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21401 (`arXiv:2512.21401`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Bruce E. Sagan and Chenchen Zhao, *"Properties of plactic monoid centralizers"* (`arXiv:2512.21401`, submitted 2025-12-24, `arXiv:2512.21401v1`; compiled source `ppm.tex`), placing all paper declarations inside `namespace Papers.arxiv_2512_21401`.

- **Axiom profile**: Every formalized theorem, proposition, lemma, corollary, and counterexample is verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero conjectural axioms.
- **Completeness & repair**: All 26 proved propositions, lemmas, theorems, and corollaries from `ppm.tex` are formalized in full, and all 3 open conjectures are formalized as `Prop` definitions (`Plactic.SaganWilsonStabilityConjecture`, `Plactic.MPackedStableConjecture`, `Plactic.LogConcavePackedCentralizerConjecture` in `PaperLib.Combinatorics.Plactic.Centralizer`, restated in `Defs.lean`). Lemma 3.2 (`ppm.tex:1015-1020`) is false as literally stated when $i > m$; we formalize a concrete counterexample (`lem_lwi_counterexample`), the negation of the literal statement (`lem_lwi_literal_false`), and its sharp repair for $1 \le i \le m$ (`lem_lwi`), which proves 100% of Section 3 (`lem_rowOf_permWord_pow_succ`, `lem_Pduk`, `thm_permWord_isKStable`, `prop_decreasingWord_stronglyStable`). See [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2512_21401/`)

- `Papers.arxiv_2512_21401` ([`Papers/arxiv_2512_21401.lean`](Papers/arxiv_2512_21401/)): root export re-importing all paper modules below.
- `Papers.arxiv_2512_21401.Defs` ([`Defs.lean`](Papers/arxiv_2512_21401/Defs.lean)): letter multiplicities (`mult`), alphabet bounds (`isWordBounded`), letter-bounded restrictions (`restrictLe`), 1-indexed tableau rows (`rowOf`), row maxima (`rowMaxBounded`), singleton column counts (`singletonColCount`), Greene invariants (`lwi`, `lwiEnding`), permutation words (`IsPermWord`), refined centralizer counts (`centralizerDistinctCard`), standardization (`stdWord`), open conjectures, and cited Sagan–Wilson propositions (`prop_C_singleton`, `prop_row_cond`, `prop_C_one`, `prop_staircase`).
- `Papers.arxiv_2512_21401.TwoLetterPart1` ([`TwoLetterPart1.lean`](Papers/arxiv_2512_21401/TwoLetterPart1.lean)): strong stability of $a^n$ (Corollary 2.2), structural lemmas on binary insertion tableaux and column decompositions, and the restriction lemma (Lemma 2.3).
- `Papers.arxiv_2512_21401.TwoLetter` ([`TwoLetter.lean`](Papers/arxiv_2512_21401/TwoLetter.lean)): left-$1^k$ prepend/cancellation, binary row bound (Lemma 2.6), second-row concatenation formula (Lemma 2.7), the three binary centralizer characterizations (Theorems 2.8–2.10), singleton column invariances (Lemmas 2.11–2.12), strong stability of all binary words (Theorem 2.13), and concrete witness `twoLetter_centralizer_witness`.
- `Papers.arxiv_2512_21401.PermutationsPhi` ([`PermutationsPhi.lean`](Papers/arxiv_2512_21401/PermutationsPhi.lean)): Greene's theorem (Theorem 3.1), counterexample/refutation and sharp repair of Lemma 3.2, and the exact diagonal-slice formula `lwi (wordPow u k) i = permPhi u m i k` for $k \ge m - 1$ (`lem_lwi_wordPow_succ_eq`).
- `Papers.arxiv_2512_21401.Permutations` ([`Permutations.lean`](Papers/arxiv_2512_21401/Permutations.lean)): staircase prepend and left cancellation (Lemma 3.3), row recurrence (Lemma 3.4), tableau identity `P(u^{k+1}) = P(\delta_m u^k)` (Lemma 3.5), $m$-stability of permutations (Theorem 3.7), failure of strong stability for `u = [1, 2, 3, 4]` (`permWord_not_stronglyStable`), and strong stability of $\delta_m$ (Proposition 3.9).
- `Papers.arxiv_2512_21401.CoefficientsPart1` ([`CoefficientsPart1.lean`](Papers/arxiv_2512_21401/CoefficientsPart1.lean)): `dropFirstRow` Young-diagram API and RSK / $(P, \omega)$-partition decompositions of $c_{n,m}(1)$ (`centralizerCard_one_eq_sum_ssyt`, `centralizerCard_one_eq_sum_boundedSSYT`, `centralizerCard_one_eq_sum_pPartitionPoly`).
- `Papers.arxiv_2512_21401.Coefficients` ([`Coefficients.lean`](Papers/arxiv_2512_21401/Coefficients.lean)): evaluation of $c_{n,2}(1)$ (`centralizerCard_two_eq_choose`), polynomiality of $c_{n,m}(1)$ (Proposition 4.1), binomial-basis coefficient properties (Theorem 4.2 (a)–(e)), refined counts $c_{n,m,k}(1) = b_{n,k}\binom{m-1}{k-1}$ (Theorem 4.3), shifted decomposition (Corollary 4.4), and shifted coefficient properties (Theorem 4.5 (a)–(d)).

### Shared Upstream Libraries

Built on `Mathlib`, `TauCeti` (Young tableaux, RSK, hook-length formula, Kostka numbers), and reusable `PaperLib` modules:
- `PaperLib.Combinatorics.Plactic.Basic`, `ColumnInsertion`, `Knuth`, `Greene`, `TableauEquiv`
- `PaperLib.Combinatorics.Plactic.Centralizer`, `DecreasingCentralizer`, `PPartition`

## Source-to-Lean Correspondence

| `ppm.tex` Reference | Statement Summary | Lean Declaration (`Papers.arxiv_2512_21401.*`) |
| :--- | :--- | :--- |
| Conjecture 1.1 (`ppm.tex:630-632`, `[SW25, Conjecture 7.2]`) | Every word $u \in \mathbb{P}^*$ is stable | `stabilityConjecture` |
| Proposition 2.1 (`ppm.tex:660-663`, `[SW25, Theorem 5.2]`) | Every singleton $a \in \mathbb{P}$ is strongly stable | `prop_C_singleton` |
| Corollary 2.2 (`ppm.tex:665-668`) | $u = a^n$ ($n \ge 1$) is strongly stable | `cor_wordPow_singleton_stronglyStable` |
| Lemma 2.3 (`ppm.tex:689-699`) | Row invariance under restricting $w$ to $\{1, 2\}$ | `lem_w_bar`, `rowOf_append_restrictLe_two` |
| Proposition 2.4 (`ppm.tex:728-733`, `[SW25, Lemma 3.3]`) | Decreasing subsequence forces $\max R_i(w) \le m$ | `prop_row_cond` |
| Proposition 2.5 (`ppm.tex:744-751`, `[SW25, Corollary 4.3]`) | Equivalent conditions for $w \in C(1)$ | `prop_C_one` |
| Lemma 2.6 (`ppm.tex:760-761`) | $w \in C(u)$ for mixed binary $u \implies \max R_i(w) \le 2$ | `lem_rowMaxBounded_of_mem_centralizer_binary` |
| Lemma 2.7 (`ppm.tex:781-787`) | $\#R_2(wu) = \#R_2(w) + \#R_2(u) + \min(c_1(u), c_2(w))$ | `lem_length_rowOf_two_append` |
| Theorem 2.8 (`ppm.tex:808-813`) | Characterization of $C(u)$ for $1 \le m_1(u) < m_2(u)$ | `thm_centralizer_binary_lt` |
| Theorem 2.9 (`ppm.tex:862-867`) | Characterization of $C(u)$ for $1 \le m_1(u) = m_2(u)$ | `thm_centralizer_binary_eq` |
| Theorem 2.10 (`ppm.tex:898-903`) | Characterization of $C(u)$ for $1 \le m_2(u) < m_1(u)$ | `thm_centralizer_binary_gt` |
| Lemma 2.11 (`ppm.tex:928-929`) | $c_1(u^k) = c_1(u)$ when $1 \le m_1(u) \le m_2(u)$ | `lem_singletonColCount_one_wordPow` |
| Lemma 2.12 (`ppm.tex:955-956`) | $c_2(u^k) = c_2(u)$ when $1 \le m_2(u) \le m_1(u)$ | `lem_singletonColCount_two_wordPow` |
| Theorem 2.13 (`ppm.tex:969-972`) | Every binary word $u \in [2]^n$ is strongly stable | `thm_twoLetter_stronglyStable` |
| Theorem 3.1 (`ppm.tex:1001-1011`, Greene's theorem) | $\sum_{j=1}^i \lambda_j = \mathrm{lwi}_i(u)$ | `thm_greene` |
| Lemma 3.2 (`ppm.tex:1015-1020`) | Disproof for $i > m$ + sharp repair for $1 \le i \le m$ | `lem_lwi_counterexample`, `lem_lwi_literal_false`, `lem_lwi` |
| Lemma 3.3 (`ppm.tex:1061-1068`) | $R_i(\delta_m v) = i R_i(v)$ for $v \in [m]^*$, $i \in [m]$ | `lem_rowOf_decreasingWord_append` |
| Lemma 3.4 (`ppm.tex:1078-1084`) | $R_i(u^{k+1}) = i R_i(u^k)$ for $u \in \mathfrak{S}_m$, $k \ge m$ | `lem_rowOf_permWord_pow_succ` |
| Lemma 3.5 (`ppm.tex:1197-1204`) | $P(u^{k+1}) = P(\delta_m u^k)$ for $u \in \mathfrak{S}_m$, $k \ge m$ | `lem_Pduk`, `knuthEquiv_wordPow_succ_decreasingWord` |
| Proposition 3.6 (`ppm.tex:1209-1212`, `[SW25, Theorem 5.3]`) | $w \in C(\delta_m) \iff \max R_i(w) \le m$ for $1 \le i \le m$ | `prop_staircase`, `prop_staircase_perm` |
| Theorem 3.7 (`ppm.tex:1214-1215`) | Every $u \in \mathfrak{S}_m$ is $m$-stable | `thm_permWord_isKStable` |
| Conjecture 3.8 (`ppm.tex:1265-1267`) | Every $m$-packed word is $m$-stable | `mPackedStableConjecture` |
| Example + Proposition 3.9 (`ppm.tex:1269-1281`) | $1234$ not strongly stable; $\delta_m$ is strongly stable | `permWord_not_stronglyStable`, `prop_decreasingWord_stronglyStable` |
| Proposition 4.1 (`ppm.tex:1296-1299`, `[SW25, Corollary 6.6(a)]`) | $c_{n,m}(1)$ is polynomial of degree $n - 1$, lc $1/(n-1)!$ | `prop_cnm_one_poly` |
| Theorem 4.2 (`ppm.tex:1345-1360`) | Properties (a)–(e) of binomial coefficients $a_k$ | `thm_cnm_one_coeffs_exists`, `thm_cnm_one_coeffs` |
| Theorem 4.3 (`ppm.tex:1446-1449`) | $c_{n,m,k}(1) = b_{n,k} \binom{m - 1}{k - 1}$ | `thm_centralizerDistinctCard_one` |
| Corollary 4.4 (`ppm.tex:1463-1469`) | $c_{n,m}(1) = \sum_{k=1}^n b_{n,k} \binom{m - 1}{k - 1}$ ($m \ge n$) | `cor_cnm_one_neweq` |
| Theorem 4.5 (`ppm.tex:1473-1487`) | Properties (a)–(d) of shifted coefficients $b_{n,k}$ | `thm_packedCentralizerOneCard_props`, `thm_cnm_one_shifted_coeffs` |
| Conjecture 4.6 (`ppm.tex:1555-1557`) | Sequence $\{b_{n,k}\}_{k \ge 1}$ is log-concave | `logConcavePackedCentralizerConjecture` |

## Formalization Notes

- **Proof-prose notes (`ppm.tex` Section 4)**:
  - At `ppm.tex:1307`, the definition of the poset $\mathfrak{P}_\lambda$ writes $i' \ge i$ and $j' \ge j$ whereas Figure 2 (`ppm.tex:1312-1343`) and the single-column proof step in Theorem 4.2 (e) (`ppm.tex:1420`) use the dual order $i' \le i$ and $j' \le j$ (`OrderDual ↥μ.cells` with `YoungDiagram.rowRightToLeftLabeling`).
  - In the TikZ figure for Figure 2 (`ppm.tex:1339`), the right-hand label reads `=\fP_{(3,3,2)}` rather than `=\fP_{(3,2,2)}` as in the caption.
  - At `ppm.tex:1396`, the quoted display writes $c_{m,n}(1)$ for $c_{n,m}(1)$ (`[SW25, eq. (2)]`).

Source: Bruce E. Sagan and Chenchen Zhao, *"Properties of plactic monoid centralizers"*, `arXiv:2512.21401` (`arXiv:2512.21401v1`, submitted 2025-12-24; compiled source `ppm.tex`).

### 1. Missing upper bound `i ≤ m` in Lemma 3.2 (`ppm.tex:1015-1020`)

- **Compiled statement (`ppm.tex:1015-1020`, `arXiv:2512.21401v1`)**:
  > *If $u \in \mathfrak{S}_m$ and $i, k \ge 1$ then*
  > $$\mathrm{lwi}_i(u^{k+1}) \ge \mathrm{lwi}_i(u^k) + i.$$

- **Discrepancy**:
  The inequality requires $i \le m$. The paper's own proof at `ppm.tex:1048` constructs the $i$-increasing subsequence $z^{(1)} m \uplus z^{(2)} (m - 1) \uplus \dots \uplus z^{(i)} (m - i + 1)$ in $u^{k+1}$, which implicitly presupposes $m - i + 1 \ge 1$, i.e., $i \le m$. When $i > m$, appending a single copy of $u$ adds only $m$ letters to the word length, so $\mathrm{lwi}_i(u^{k+1})$ cannot increase by $i$ once all letters of $u^k$ are already covered. For example, taking $m = 1$, $u = [1] \in \mathfrak{S}_1$, $i = 2$, and $k = 1$ satisfies all standing and local hypotheses of Section 3 (`ppm.tex:994`, `1015-1020`), yet
  $$\mathrm{lwi}_2([1]^2) = 2 < 1 + 2 = \mathrm{lwi}_2([1]^1) + 2.$$

- **Formal disproof and sharp repair (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)**:
  - Concrete counterexample (`m = 1, u = [1], i = 2, k = 1`): `Papers.arxiv_2512_21401.lem_lwi_counterexample` ([`PermutationsPhi.lean`](Papers/arxiv_2512_21401/PermutationsPhi.lean)).
  - Formal negation of the literal statement: `Papers.arxiv_2512_21401.lem_lwi_literal_false` ([`PermutationsPhi.lean`](Papers/arxiv_2512_21401/PermutationsPhi.lean)).
  - Sharp repair adding `i ≤ m`: `Papers.arxiv_2512_21401.lem_lwi` ([`PermutationsPhi.lean`](Papers/arxiv_2512_21401/PermutationsPhi.lean)). In the paper, Lemma 3.2 is invoked only for $i \in [m]$ in the proof of Lemma 3.4 (`ppm.tex:1078-1177`, line `1171`), so the sharp repair suffices to formalize every downstream result of Section 3 (`lem_rowOf_permWord_pow_succ`, `lem_Pduk`, `thm_permWord_isKStable`, `prop_decreasingWord_stronglyStable`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2512_21401
lake exe axioms --module Papers.arxiv_2512_21401
```
