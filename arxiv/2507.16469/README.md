# On the Representation Number of Grid Graphs and Cylindric Grid Graphs (`arXiv:2507.16469v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the representation number of grid graphs and cylindric grid graphs*
- **Author(s)**: Nawaf Shafi Alshammari, Sergey Kitaev, Artem Pyatkin
- **Copyright**: Copyright © 2025 Nawaf Shafi Alshammari, Sergey Kitaev, Artem Pyatkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16469 (`arXiv:2507.16469v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, and theorems in `Papers.arxiv_2507_16469` and the supporting reusable library module `PaperLib.Combinatorics.SimpleGraph.WordRepresentable` are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Two compiled-statement discrepancies found during formalization—specifically the row-quantifier scope of property `(2)` in Lemma 5 and the boundary case $n = 3$ for $\mathcal{R}(C_n) = 2$ in Section 1—are documented with compiling counterexamples and exact repaired statements in [Formalization Notes](#formalization-notes). The open lower-bound conjecture from Section 4 is defined as the canonical `Prop` predicate `SimpleGraph.ToroidalGridWordRepConjecture` in `PaperLib.Combinatorics.SimpleGraph.WordRepresentable` and bridged via `toroidalGridWordRepConjecture_iff` rather than assumed as an axiom.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `PaperLib.Combinatorics.SimpleGraph.WordRepresentable` | Reusable word-representability theory (`AlternatesIn`, `occPos`, `Represents`, `IsKRepresentable`, `WordRepresentable`, `repNumber`), cyclic rotation invariance, $2$- and $3$-uniform interleaving criteria, hereditary monotonicity, extremal benchmarks, and `ToroidalGridWordRepConjecture`. |
| `Papers/arxiv_2507_16469/Defs.lean` | Graph definitions (`gridGraph`, `ladderGraph`, `cylindricGridGraph`, `prismGraph`, `toroidalGridGraph`), equivalence with `Combinatorics.Grid.rectGridGraph`, induced subgraph embeddings, `HasOccFactor`, Observation 4 (`occPos_gt_pred_of_adj`), `rowSubword`, and base path word `pathWord` ($W$). |
| `Papers/arxiv_2507_16469/LowerBounds.lean` | 2-uniform rotated chord-diagram lemmas, Lemma 3 ($\mathcal{R}(\mathrm{Gr}_{3,3}) \ge 3$), non-2-representability of prisms ($\mathcal{R}(\mathrm{Pr}_n) \ge 3$ for $n \ge 3$), and hereditary lower bounds for grids and cylindric grids ($m \ge 2$). |
| `Papers/arxiv_2507_16469/GridUpper.lean` | Recursive substitution construction `gridWord`, full proof of the repaired Lemma 5 (row subwords across all rows, contiguous top-row factors, and 3-representability of $\mathrm{Gr}_{m,n}$ for $n \ge 3$). |
| `Papers/arxiv_2507_16469/GridCounterexample.lean` | Compiling counterexample on `gridGraph 6 6` (`not_exists_represents_gridGraph_six_six_all_rows_factors`) showing that simultaneous all-row factor preservation in Lemma 5 cannot hold for $m = n = 6$. |
| `Papers/arxiv_2507_16469/CylindricThree.lean` | Theorem 6 ($\mathrm{CGr}_{m,3}$ is 3-representable for $m \ge 1$) and Section 4 toroidal 3-representations (`toroidalThreeThreeWord`, `toroidalThreeFourWord`) plus `toroidalGridWordRepConjecture_iff`. |
| `Papers/arxiv_2507_16469/CylindricGeneral.lean` | Base cycle words `oddCycleWord` (`Od`) and `evenCycleWord` (`Ev`), rotation relation, properties (1)–(3), and Theorem 7 ($\mathrm{CGr}_{m,n}$ is 3-representable for $m \ge 1, n \ge 4$). |
| `Papers/arxiv_2507_16469/RepresentationNumbers.lean` | Theorem 1 (`repNumber_gridGraph`, `repNumber_rectGridGraph`), Theorem 2 (`repNumber_cylindricGridGraph`, `repNumber_cylindricGridGraph_of_two_le`, `repNumber_prismGraph`), small-case benchmarks ($P_n$, $C_n$, ladder graphs), exact toroidal values $\mathcal{R}(\mathrm{TGr}_{3,3}) = \mathcal{R}(\mathrm{TGr}_{3,4}) = 3$, and concrete figure examples. |
| `Papers/arxiv_2507_16469.lean` | Top-level entry module re-exporting all seven paper modules. |

## Main Formalized Results

All public declarations below live in namespace `Papers.arxiv_2507_16469`:

- **Theorem 1** (`repNumber_gridGraph`, `repNumber_rectGridGraph`): For all $m, n \ge 3$, $\mathcal{R}(\mathrm{Gr}_{m,n}) = 3$.
- **Theorem 2** (`repNumber_cylindricGridGraph`, `repNumber_cylindricGridGraph_of_two_le`, `repNumber_prismGraph`): For all $m \ge 2$ and $n \ge 3$ (in particular $m, n \ge 3$ and prisms $m = 2$), $\mathcal{R}(\mathrm{CGr}_{m,n}) = 3$.
- **Lemma 3** (`three_le_repNumber_gridGraph_three_three`, `not_isKRepresentable_gridGraph_three_three_two`): $\mathcal{R}(\mathrm{Gr}_{3,3}) \ge 3$.
- **Observation 4** (`occPos_gt_pred_of_adj`): Edge occurrence-order inequalities $x^{i+1} > y^i$ and $y^{i+1} > x^i$.
- **Lemma 5 (repaired)** (`exists_represents_gridGraph_subword_and_top_factors`, `isKRepresentable_gridGraph_three`): $\mathrm{Gr}_{m,n}$ is $3$-representable for every $n \ge 3$ via a word whose row subwords all equal $W$ and whose top row retains the contiguous factors needed for recursion.
- **Theorem 6** (`represents_cylThreeWord`, `isKRepresentable_cylindricGridGraph_three_col`): $\mathrm{CGr}_{m,3}$ is $3$-representable for all $m \ge 1$.
- **Theorem 7** (`represents_cylGenWord`, `isKRepresentable_cylindricGridGraph_three`): $\mathrm{CGr}_{m,n}$ is $3$-representable for all $m \ge 1$ and $n \ge 4$.
- **Benchmarks & Section 4** (`repNumber_pathGraph`, `repNumber_cycleGraph`, `repNumber_cycleGraph_three`, `repNumber_ladderGraph`, `repNumber_toroidalGridGraph_three_three`, `repNumber_toroidalGridGraph_three_four`, `figure_examples_repNumber`).

## Formalization Notes

The items below record statement discrepancies between the compiled LaTeX source (`Grids-final.tex`, `arXiv:2507.16469v1`) and what holds under the standing assumptions, together with compiling Lean 4 counterexamples and the verified repaired statements.

1. **Lemma 5 (`\label{main}`, `Grids-final.tex:197-202`) — Quantifier scope of property (2) across rows**
   - **Compiled statement**: Lemma 5 states that for every $n \ge 3$, $\mathrm{Gr}_{m,n}$ has a $3$-uniform word-representant such that *for every $j = 1, \dots, m$*, both (1) the induced row subword $W_j$ coincides with $W$, and (2) the word contains the contiguous two-letter factors $x_{j,2t+1}^2 x_{j,2t}^3$ ($1 \le t \le \lfloor n/2 \rfloor - 1$) and $x_{j,n}^2 x_{j,n-1}^3$.
   - **Discrepancy**: In the recursive substitution proof (`Grids-final.tex:218-227`), extending $w_{m-1}$ to $w_m$ splits the contiguous factors of row $m-1$ (for example, $x_{m-1,2t+1}^2 x_{m-1,2t}^3$ is replaced by Eq. (1), inserting letters of row $m$ between $x_{m-1,2t+1}^2$ and $x_{m-1,2t}^3$). While property (1) is preserved for every row $j = 1, \dots, m$, property (2) is maintained on the final row $j = m$ rather than simultaneously on all rows $j = 1, \dots, m$.
   - **Counterexample**: Under all standing assumptions ($3 \le m \le n$), `Papers.arxiv_2507_16469.not_exists_represents_gridGraph_six_six_all_rows_factors` in `Papers/arxiv_2507_16469/GridCounterexample.lean` proves that no word representing `gridGraph 6 6` ($\mathrm{Gr}_{6,6}$) can satisfy both (1) and (2) simultaneously for every row $j \in \{1, \dots, 6\}$.
   - **Verified repair**: Restricting property (2) to the final row ($j = m$)—which is all that the induction step uses to build row $m + 1$ and verify $x_{m-1, 2t+3}^2 > x_{m-1, 2t+1}^3$ (`Grids-final.tex:249-250`, where row $m - 1$ only requires non-contiguity or where `gridWord` preserves row-$m$ contiguity directly while row $m-1$'s interval order follows from the substitution)—repairs the statement cleanly; see `exists_represents_gridGraph_subword_and_top_factors` and `isKRepresentable_gridGraph_three` in `Papers/arxiv_2507_16469/GridUpper.lean`.

2. **Section 1 (`Grids-final.tex:141`) — Cycle boundary case $n = 3$ for $\mathcal{R}(C_n) = 2$**
   - **Compiled statement**: Line 141 states that the circle graphs, excluding complete graphs, are precisely the graphs of representation number $2$, and immediately continues: "In particular, $\mathcal{R}(P_n)=\mathcal{R}(\mathrm{Gr}_{1,n})=2$ and $\mathcal{R}(C_n)=\mathcal{R}(\mathrm{CGr}_{1,n})=2$ for $n\geq 3$."
   - **Discrepancy**: For $n = 3$, the cycle $C_3 = \mathrm{CGr}_{1,3}$ is isomorphic to the complete graph $K_3$, so it is excluded by the complete-graph exception and has representation number $1$ rather than $2$.
   - **Counterexample & verified repair**: `repNumber_cycleGraph_three` and `repNumber_cylindricGridGraph_one_three` in `Papers/arxiv_2507_16469/RepresentationNumbers.lean` prove $\mathcal{R}(C_3) = \mathcal{R}(\mathrm{CGr}_{1,3}) = 1$, while `repNumber_cycleGraph` and `repNumber_cylindricGridGraph_one` establish $\mathcal{R}(C_n) = \mathcal{R}(\mathrm{CGr}_{1,n}) = 2$ for all $n \ge 4$ (alongside $\mathcal{R}(P_n) = \mathcal{R}(\mathrm{Gr}_{1,n}) = 2$ for all $n \ge 3$ in `repNumber_pathGraph` and `repNumber_gridGraph_one`).
