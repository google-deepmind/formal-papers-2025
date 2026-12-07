# Two Combinatorial Puzzles Arising from the Theory of Kohnert Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the paper *Two combinatorial puzzles arising from the theory of Kohnert polynomials* (`arXiv:2509.17170v1`). All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: Two combinatorial puzzles arising from the theory of Kohnert polynomials
- **Authors**: Theo Koss, Nicholas Mayers, and Alex Moon
- **Copyright**: Copyright © 2025 the authors, retained under the CC BY 4.0 license.
- **Source**: [arXiv:2509.17170v1](https://arxiv.org/abs/2509.17170) (`arXiv:2509.17170v1`, submitted 21 September 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind, as described in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2509_17170.lean` and all modules under `Papers/arxiv_2509_17170/`), together with `Papers/arxiv_2509_17170/README.md`, is an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, proofs, and worked examples of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Given a finite diagram $D \subseteq \mathbb{Z}_{>0} \times \mathbb{Z}_{>0}$ of unit cells in the first quadrant, a Kohnert move $\mathcal{K}(D, r)$ moves the rightmost cell in row $r$ down to the first empty position below it in the same column (if one exists). Iterating Kohnert moves yields the finite Kohnert poset $\mathcal{P}(D) = (\mathrm{KD}(D), \preceq)$ and its set $\mathrm{Min}(D)$ of minimal diagrams. The paper solves two optimization puzzles:

1. **Maximum moves ($\mathrm{MC}(D)$ and poset rank $\mathrm{rk}(D)$)**:
   $$\mathrm{MC}(D) = \mathrm{rk}(D) = \sum_{(r, c) \in D} \mathrm{room}_D(r, c),$$
   where $\mathrm{room}_D(r, c) = r - \max_{\tilde{c} \ge c} |\mathrm{blockers}_{D, \tilde{c}}(r, c)|$, achieved by repeatedly moving the cell in the lowest movable row.
2. **Minimum moves ($\mathrm{mc}(D)$)**:
   $$\mathrm{mc}(D) = |\mathrm{empty}(D)| - \max_{\widehat{D} \in \mathrm{Min}(D)} |\mathrm{empty}(\widehat{D})| = \sum_{i=1}^{n} \bigl(r_i - h(D, c_i)\bigr),$$
   where $c_1 < \cdots < c_n$ are the nonempty columns of $D$, $(r_i, c_i)$ is the topmost cell in column $c_i$, and $h(D, c) = \min\bigl(r, \max(m_c, M)\bigr)$ characterizes the highest row occupied in column $c$ across $\mathrm{Min}(D)$, achieved by lowering topmost cells column-by-column from right to left.

All definitions, lemmas, propositions, theorems, puzzle algorithms, and worked examples from Sections 2, 3, and 4 of `arXiv:2509.17170v1` are formalized in `namespace Papers.arxiv_2509_17170`. Three minor discrepancies in the preprint are documented with Lean counterexample witnesses and repaired statements in [`Errata.lean`](Papers/arxiv_2509_17170/Errata.lean) and under `## Formalization Notes` below.

## Formalization Notes

All citations refer to the compiled source `Paper.tex` (`arXiv:2509.17170v1`). Compiling counterexamples and repaired statements live in [`Errata.lean`](Papers/arxiv_2509_17170/Errata.lean).

1. **Missing boundary case $M = r > m_c$ in the piecewise definition of $h(D, c)$**:
   - **Source location**: `Paper.tex`, Section 4, lines 591–595 (`arXiv:2509.17170v1`).
   - **Discrepancy**: For a nonempty column $c$ of $D$ with $m_c = \mathrm{colCount}(D, c)$, $M = \max\{m_i \mid c < i \le n\}$, and topmost row $r$, the source writes
     $$h(D, c) = \begin{cases} r, & M > r \\ m_c, & m_c \ge M \\ M, & r > M > m_c. \end{cases}$$
     When $M = r > m_c$, none of the three conditions $M > r$, $m_c \ge M$, or $r > M > m_c$ holds. In fact, Case 1 of Lemma 4.4 (`\label{lem:minprophelp2}`, line 737) uses $M \ge r_{j-1}$, showing that the intended first condition is $M \ge r$ (equivalently $h(D, c) = \min(r, \max(m_c, M))$).
   - **Lean witness**: `Papers.arxiv_2509_17170.erratumPiecewiseBoundaryDiagram` (`{(2, 1), (1, 2), (2, 2)}` at $c = 1$, where $r = 2$, $M = 2$, $m_1 = 1$), `Papers.arxiv_2509_17170.erratumPiecewiseBoundary_fails_source_cases`, `Papers.arxiv_2509_17170.erratumPiecewiseBoundary_minMaxTopRow_eq`, and the repaired lemma `Papers.arxiv_2509_17170.minMaxTopRow_eq_piecewise_repaired`.

2. **Stopping condition in the Maximum Kohnert Move Puzzle algorithm box**:
   - **Source location**: `Paper.tex`, Section 3, line 578 (`arXiv:2509.17170v1`).
   - **Discrepancy**: Step $i$ of the algorithm box states: *"If $\mathcal{K}(D_i, r) = D_0$ for all $r > 0$, then $D_i$ is minimal and the puzzle has been solved."* Here $D_0$ is the initial diagram (written $D_1 = D$ on line 576), whereas minimality of $D_i$ is the condition $\mathcal{K}(D_i, r) = D_i$ for all $r > 0$. Whenever $D$ is not already minimal, any $D_i \in \mathrm{Min}(D)$ differs from $D$ and cannot satisfy $\mathcal{K}(D_i, r) = D$.
   - **Lean witness**: `Papers.arxiv_2509_17170.erratumMaxAlgoDiagram` (`{(2, 1)}`, whose unique minimal diagram $D_1 = \{(1, 1)\}$ satisfies $\mathcal{K}(D_1, r) = D_1 \neq D_0$ for all $r > 0$), `Papers.arxiv_2509_17170.erratumMaxAlgo_minimal_ne_initial`, and `Papers.arxiv_2509_17170.greedyMaxChain_last_isMinimalDiagram`.

3. **Row range in Example 4.3**:
   - **Source location**: `Paper.tex`, Section 4, line 623 (`arXiv:2509.17170v1`).
   - **Discrepancy**: The prose states that $\widehat{D}_1$ is formed from $\widehat{D}_2$ by successively applying one Kohnert move at rows $3$ down to $1$ in decreasing order. In Example 4.3 (`exampleDiagramLower`), column $1$ of $\widehat{D}_2$ contains cells $(3, 1)$ and $(4, 1)$, so its topmost cell is in row $4$. Applying moves at rows $3$ down to $1$ leaves $\widehat{D}_2 = \{(3, 1), (4, 1), \dots\}$ unchanged (including cell $(4, 1)$) rather than producing the diagram $\widehat{D}_1 = \{(2, 1), (3, 1), \dots\}$ shown in Figure 6, which requires moves at rows $4$ down to $1$.
   - **Lean witness**: `Papers.arxiv_2509_17170.erratumExLower_rows3_ne` and `Papers.arxiv_2509_17170.erratumExLower_rows4_eq`.

### Minor Typographical and Scope Notes

- **Proof of Proposition 3.4 (`\label{prop:upperboundtight}`, `Paper.tex:398,402`)**: On line 398, $(\tilde{c}, \tilde{r}) \in D_N$ is written with row and column coordinates reversed in place of $(\tilde{r}, \tilde{c}) \in D_N$; in Case 1 (line 402), the first subcase inequality is printed as $r_m < \widehat{r}$ instead of $\widehat{r} < r_m$ (the complementary subcase immediately following is $\widehat{r} > r_m$), and $r_{m+1}$ is printed as $r_m + 1$ in two places. The proposition statement itself is unaffected.
- **Proof of Lemma 4.4 (`\label{lem:minprophelp2}`, `Paper.tex:737,745`)**: In Case 1 (line 737), $h(\widehat{D}_{j-1}, j-1)$ is written in place of $h(D, j-1)$ (both equal $r_{j-1}$ here), and Case 3 (line 745) concludes with "property $(iii)$" in place of "property $(ii)$".
- **Theorem 4.6 (`\label{thm:maxmin}`, `Paper.tex:776`)**: Cardinality bars are omitted around $\mathrm{empty}(\tilde{D})$ in $\max\{\mathrm{empty}(\tilde{D}) \mid \tilde{D} \in \mathrm{Min}(D)\}$.
- **Figure 7 (`\label{fig:mcex}`, `Paper.tex:823,887–894`)**: The prose on line 823 describes the numbers printed below each column in Figure 7 as the maximum number of cells in a column strictly to the right, whereas the printed bottom labels `(4, 4, 3, 3, 2, 2, 2, 2)` equal $M_j = \max\{m_i \mid j \le i \le n\}$ (columns weakly to the right, `maxColCountFrom`). The cell labels $h(D, c)$ and $\mathrm{mc}(D) = 23$ match Theorem 4.1 (`minKohnertMoves_exampleDiagramMin`).
- **Total extension**: Theorem 4.1, Lemma 4.2, and Lemma 4.4 are stated in the paper for $1 \le j \le n$ (or nonempty columns $c$); the Lean formalization extends `maxColCountFrom`, `minMaxTopRow`, and `rightLowered` uniformly to all $j : \mathbb{N}_+$ (returning `0` when column $j$ is empty or beyond the rightmost column).

## Module Structure

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2509_17170.lean`](Papers/arxiv_2509_17170/) | Root umbrella | Re-exports all paper modules |
| [`Defs.lean`](Papers/arxiv_2509_17170/Defs.lean) | Section 2 | `Diagram`, `emptyPositions`, `rowWeight`, `colWeight`, `kohnertMove`, `KohnertStep`, `KohnertLe`, `IsMinimalDiagram`, `IsValidKohnertSeq` |
| [`Basic.lean`](Papers/arxiv_2509_17170/Basic.lean) | Section 2 | Basic move invariants, `kohnertDiagrams` (`KD(D)`), `minimalDiagrams` (`Min(D)`), `maxKohnertMoves` (`MC(D)`), `minKohnertMoves` (`mc(D)`) |
| [`Poset.lean`](Papers/arxiv_2509_17170/Poset.lean) | Section 2 | `KohnertPoset`, `kohnertPosetRank`, `maxKohnertMoves_eq_kohnertPosetRank` (Lemma 2.3), Figure 1 & Examples 2.1–2.2 |
| [`Labelings.lean`](Papers/arxiv_2509_17170/Labelings.lean) | Section 3 | `Labeling`, `superStandardLabeling`, `IsStrictLabeling`, `IsFlaggedLabeling`, `IsColEquiv`, `standardLabeling`, `standardCellRow`, `isFlaggedLabeling_standardLabeling`, Figure 4 nonstandard counterexample |
| [`Room.lean`](Papers/arxiv_2509_17170/Room.lean) | Section 3 | `blockers`, `maxBlockers`, `room`, `IsInZoneOfAttack`, `movedRows`, Eq. (1), `room_le_of_kohnertLe` (Lemma 3.2), `card_movedRows_le_room` (Prop. 3.3) |
| [`MaxMoves.lean`](Papers/arxiv_2509_17170/MaxMoves.lean) | Section 3 | `greedyMaxChain`, `greedyMaxSeq`, `card_movedRows_greedyMaxChain_eq_room` (Prop. 3.4), `maxKohnertMoves_eq_sum_room` & `kohnertPosetRank_eq_sum_room` (Theorem 3.1), `length_greedyMaxSeq_eq_maxKohnertMoves`, Example 3.5 |
| [`MinBounds.lean`](Papers/arxiv_2509_17170/MinBounds.lean) | Section 4 | `maxColCountFrom`, `maxColCountRight`, `minMaxTopRow`, Lemma 4.2, `rightLowered`, `rightLoweredAll`, `minPuzzleSeq` |
| [`RightLowering.lean`](Papers/arxiv_2509_17170/RightLowering.lean) | Section 4 | `IsTopmostSeq`, Lemma 4.4 (`mem_rightLowered_iff_of_lt`, `mem_of_kohnertLe_rightLowered_iff_of_ge`, `topRowNat_rightLowered_eq_minMaxTopRow`), `rightLoweredAll_mem_minimalDiagrams`, `isValidKohnertSeq_minPuzzleSeq` |
| [`MinMoves.lean`](Papers/arxiv_2509_17170/MinMoves.lean) | Section 4 | `minMaxTopRow_eq_max_minimalDiagrams` (Prop. 4.5), `max_card_emptyPositions_minimalDiagrams` (Theorem 4.6), Lemma 4.7, `minKohnertMoves_eq_card_emptyPositions_sub_max` (Theorem 4.8), `minKohnertMoves_eq_sum_topRow_sub_minMaxTopRow` (Theorem 4.1), `applyMoves_minPuzzleSeq_mem_minimalDiagrams`, `length_minPuzzleSeq_eq_minKohnertMoves`, Examples 4.3 & 4.9 |
| [`Errata.lean`](Papers/arxiv_2509_17170/Errata.lean) | Sections 3–4 | Disproofs and repaired statements for the three minor source discrepancies |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2509_17170'
```
