# Computing an Optimal Single Machine Schedule with Sequence-Dependent Setup Times Using Shortest Path Computations (`arXiv:2507.20611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominik Leib, Till Heller, and Raphael Kühn, *"Computing an optimal single machine schedule with sequence dependent setup times using shortest path computations"* (`arXiv:2507.20611v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and indexing discrepancies identified in the source archive (`arXiv:2507.20611v2`) during formalization.

1. **Case-sensitive `\input` filename in `main.tex` (line 122)**:
   `main.tex` includes `\input{Theoretical_Results}` using PascalCase, whereas the source file in the source archive is named `theoretical_results.tex` in lowercase, causing LaTeX compilation to fail on case-sensitive filesystems.

2. **Layer index offset, `0`/`1`-color-change schedules, clamped budget, and computable rational solver in `algorithm.tex` (lines 42–46)**:
   In Section 4 (`algorithm.tex`, line 42), the text states that each $s - t_l$ path ($l \in \{1, \dots, \hat{k}-1\}$) corresponds to a schedule with $l - 1$ color changes and that every canonical schedule corresponds to an $s - t_k$ path. In the constructed graph (`algorithm-firstlayer.pdf`), a path to $t_l$ ($l \in \{1, \dots, \hat{k}-1\}$) traverses layer $0$ plus $l$ card layers and therefore yields $l + 2$ blocks and $l + 1 \in \{2, \dots, \hat{k}\}$ color changes (`path_to_schedule_sound` and `exists_path_of_canonical_schedule` index layers by $r \in \{0, \dots, \hat{k}-2\}$ corresponding to $r + 2 \in \{2, \dots, \hat{k}\}$ color changes). Furthermore, feasible schedules with $0$ or $1$ color changes ($1$ or $2$ blocks) are not represented in the $l \ge 1$ card layers and must be checked separately (via `zeroChangeCandidate` and `oneChangeCandidates` in `Papers/arxiv_2507_20611/Algorithm.lean`). In addition, since every schedule of $|P|$ jobs has at most $|P|$ blocks ($|P| - 1$ color changes), we clamp the effective budget to `min kHat P.card` (`isOptimalSchedule_min_card_iff`), yielding unconditional $O(N^3)$ vertex and directed-edge bounds `|V| ≤ (min kHat P.card + 1) * (2 * P.card ^ 2 + 2 * P.card + 2)` and `|E| ≤ 3 * |V|`. For real-valued `Finset (Job Bool)`, `solveTwoColorScheduling` eliminates `Classical.choose` on `Quiver.shortestPathDist` by using the constructive topological DAG walk `shortestPathDAG` (remaining `noncomputable` only due to `Finset.toList` and real comparisons), while for rational temperatures `List (ℚ × Bool)` the computable DP solver `solveTwoColorRat` is proved both optimal (`solveTwoColorRat_optimal`) and polynomial-time computable on a multi-tape Turing machine (`solveTwoColorRat_computableInPolyTime`, `Turing.MultiTapeTM.ComputableInPolyTime`).

3. **Card-transition index swap and terminal-vs-entering job weight in `algorithm.tex` (line 30) and `algorithm-cardtransition.pdf`**:
   In `algorithm.tex` (line 30), the target vertex increments for card-to-card transitions are swapped between white and black cards: the text writes $(i, j) \to (i+1, j)$ for transitions originating on a white card and $(i, j) \to (i, j+1)$ for transitions originating on a black card, whereas starting a new black block from $(i, j)$ consumes $p^1_{j+1}$ and transitions to $(i, j+1)$ on the black card (`whiteCardToBlackCard`), and starting a new white block consumes $p^0_{i+1}$ and transitions to $(i+1, j)$ on the white card (`blackCardToWhiteCard`). In addition, both `algorithm.tex` (line 30) and `algorithm-cardtransition.pdf` label the transition arc weight as $|t(p^1_j) - t(p^0_i)|$, using the *previous* block's terminal job index rather than the entering job ($|t(p^1_{j+1}) - t(p^0_i)|$ for white-to-black and $|t(p^0_{i+1}) - t(p^1_j)|$ for black-to-white). As formalized in `section4_errata_counterexample` (`Papers/arxiv_2507_20611/Algorithm.lean`), on the 4-job instance $P = \{(1, \text{white}), (4, \text{black}), (6, \text{white}), (15, \text{black})\}$ with $\hat{k} = 3$, the literal formula $|t(p^1_j) - t(p^0_i)|$ assigns the identical path weight $15$ to both the optimal schedule $[(1, \text{white}), (4, \text{black}), (6, \text{white}), (15, \text{black})]$ (`totalTempChange = 14`) and the strictly suboptimal schedule $[(4, \text{black}), (1, \text{white}), (15, \text{black}), (6, \text{white})]$ (`totalTempChange = 26`).

## Source & Attribution

- **Title**: *Computing an optimal single machine schedule with sequence dependent setup times using shortest path computations*
- **Author(s)**: Dominik Leib, Till Heller, Raphael Kühn
- **Copyright**: Copyright © 2025 Dominik Leib, Till Heller, Raphael Kühn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20611 (`arXiv:2507.20611v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, intermediate structural lemmas (Lemmas 3.2(a), 3.2(b), 3.3, and 3.4), the main canonical structure theorem (Theorem 3.1), the layered shortest-path graph reduction and polynomial-time solvability theorem (Corollary 4.1, including constructive DAG shortest paths, clamped vertex/edge bounds, rational optimality, and formal multi-tape Turing machine polynomial-time complexity), and the Section 5 three-color counterexample from `arXiv:2507.20611v2` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Illustrative schematic figures (Figures 1 and 2 in `introduction.tex` and `problem_formulation.tex`) are non-theorem visual illustrations and are outside the mathematical scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2507_20611/Basic.lean) | Job carrier, cost functionals (`totalColorChange`, `totalTempChange`), feasibility/optimality, budget clamping (`isOptimalSchedule_min_card_iff`), existence of optimal schedules, and four-point inequality |
| [`Blocks.lean`](Papers/arxiv_2507_20611/Blocks.lean) | Maximal monochromatic block decomposition (`blocks`), internal sorting (`sortBlockAsc`, `sortBlockDesc`), and Lemma 3.2(a)–(b) |
| [`NoIntersection.lean`](Papers/arxiv_2507_20611/NoIntersection.lean) | Lemma 3.3 (`lemma_no_intersection_blocks`): temperature-interval disjointness across same-colored blocks |
| [`Outlook.lean`](Papers/arxiv_2507_20611/Outlook.lean) | Section 5 nominal color-change equivalence and three-color counterexample (`threeColorCounterexample_isOptimal`) |
| [`ExternalOrder.lean`](Papers/arxiv_2507_20611/ExternalOrder.lean) | Lemma 3.4 (`lemma_blocks_ordered_externally`), Theorem 3.1 (`theorem_main`), and border-block orientation formulas |
| [`ShortestPathGraph.lean`](Papers/arxiv_2507_20611/ShortestPathGraph.lean) | Section 4 layered card digraph `G = (V, E)`, `O(kHat * N^2)` vertex bound, conservativity (`Quiver.IsConservativeWeight`), and forward path soundness |
| [`PathCompleteness.lean`](Papers/arxiv_2507_20611/PathCompleteness.lean) | Horizontal chain walks and backward path completeness (`exists_path_of_canonical_schedule`) |
| [`ShortestPathDAG.lean`](Papers/arxiv_2507_20611/ShortestPathDAG.lean) | Directed out-edge enumeration, `O(kHat * N^2)` edge-count bound (`scheduleGraphEdgeCount_le`), DAG topological order, and constructive shortest-path DP (`shortestPathDAG`) |
| [`RationalSolver.lean`](Papers/arxiv_2507_20611/RationalSolver.lean) | Computable rational DP solver (`solveTwoColorRat`) over `List (ℚ × Bool)` and multi-tape Turing machine binary/list encodings |
| [`RationalDP.lean`](Papers/arxiv_2507_20611/RationalDP.lean) | Rational-to-real correspondence, DP table/cell invariants (`TableCellSound`, `ExitSound`), and one-step DP optimality bounds |
| [`RationalOptimality.lean`](Papers/arxiv_2507_20611/RationalOptimality.lean) | Optimality theorem (`solveTwoColorRat_optimal`) connecting `solveTwoColorRat` to the layered shortest-path graph |
| [`ComplexityDP.lean`](Papers/arxiv_2507_20611/ComplexityDP.lean) | Multi-tape Turing machine polynomial-time certificates (`ComputableInPolyTime`) for DP table initialization, step updates, and exit collection |
| [`Complexity.lean`](Papers/arxiv_2507_20611/Complexity.lean) | Table-cell length bounds and formal polynomial-time runtime theorem `solveTwoColorRat_computableInPolyTime` |
| [`Algorithm.lean`](Papers/arxiv_2507_20611/Algorithm.lean) | Corollary 4.1 (`corollary_polynomial_time_solvable` via `shortestPathDAG`, clamped bounds, rational optimality, and `ComputableInPolyTime`) and Section 4 witness |

## Theorem & Definition Index

| Paper Reference (`arXiv:2507.20611v2`) | Lean 4 Declaration (`namespace Papers.arxiv_2507_20611`) | Module |
|:--- |:--- |:--- |
| Section 2 (`problem_formulation.tex`) | `Job`, `IsPositiveTemp`, `totalColorChange`, `totalTempChange`, `IsSchedule`, `IsFeasibleSchedule`, `IsOptimalSchedule`, `isOptimalSchedule_min_card_iff`, `exists_isOptimalSchedule_of_feasible` | `Basic.lean` |
| Section 3 (`theoretical_results.tex`) | `blocks`, `IsInternallySortedInc`, `IsInternallySortedDec`, `IsInternallySorted`, `sortBlockAsc`, `sortBlockDesc` | `Blocks.lean` |
| Lemma 3.2(a) | `lemma_internal_ordering_block_a`, `lemma_internal_ordering_block_a_eq` | `Blocks.lean` |
| Lemma 3.2(b) | `lemma_internal_ordering_block_b` | `Blocks.lean` |
| Lemma 3.3 | `BlocksDisjointTemp`, `lemma_no_intersection_blocks` | `NoIntersection.lean` |
| Lemma 3.4 | `BlocksOrderedExternallyInc`, `lemma_blocks_ordered_externally` | `ExternalOrder.lean` |
| Theorem 3.1 | `theorem_main` | `ExternalOrder.lean` |
| Border-block formulas | `orientFirstBlock`, `orientLastBlock`, `firstBlock_best_orientation_cost`, `lastBlock_best_orientation_cost` | `ExternalOrder.lean` |
| Section 4 layered graph | `sortedColorJobs`, `ScheduleGraphVertex`, `ScheduleGraphEdge`, `scheduleEdgeWeight`, `scheduleGraphVertex_card_le`, `scheduleGraph_isConservativeWeight` | `ShortestPathGraph.lean` |
| Section 4 path soundness (`algorithm.tex`, line 42) | `pathJobs`, `path_to_schedule_sound`, `target_path_to_schedule_sound` | `ShortestPathGraph.lean` |
| Section 4 path completeness (`algorithm.tex`, line 42) | `exists_path_of_canonical_schedule` | `PathCompleteness.lean` |
| Section 4 edge bound & constructive DAG DP | `scheduleGraphOutEdges`, `scheduleGraphEdgeCount`, `scheduleGraphEdgeCount_le`, `shortestPathDAG`, `shortestPathDAG_sound`, `shortestPathDAG_le`, `shortestPathDAG_eq_shortestPathDist` | `ShortestPathDAG.lean` |
| Computable rational solver | `toRealJob`, `solveTwoColorRat` | `RationalSolver.lean` |
| Rational solver optimality | `solveTwoColorRat_optimal` | `RationalOptimality.lean` |
| Formal polynomial-time complexity | `solveTwoColorRat_computableInPolyTime` | `Complexity.lean` |
| Corollary 4.1 (`algorithm.tex`, lines 44–46) | `solveTwoColorScheduling`, `corollary_polynomial_time_solvable` | `Algorithm.lean` |
| Section 5 (`outlook.tex`) | `totalColorChange_eq_nominal_count`, `threeColorCounterexample_isOptimal`, `threeColorCounterexample_unique_up_to_reverse`, `threeColorCounterexample_no_uniform_inner_order` | `Outlook.lean` |
