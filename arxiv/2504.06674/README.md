# The Row Left Rank of a Quaternion Unit Gain Graph in Terms of Maximum Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Non-triviality (`G ≠ ⊥` / `0 < r`) hypothesis in Lemma 2.8 and the connected case of Lemma 2.9**
   - **Source locations**: Section 2, Lemma 2.8 (citing Cheng, Liu, and Liu) and the connected clause of Lemma 2.9 of `arXiv:2504.06674v1`.
   - **Source statement**: Lemma 2.8 states that every connected simple graph $G$ of rank $r$ has a connected induced subgraph $H$ with $|V(H)| = r(H) = r$. Lemma 2.9 states the same for every connected quaternion unit gain graph $G^\varphi$ of rank $r$.
   - **Note**: The 1-vertex edgeless simple graph $K_1$ satisfies the paper's standing assumptions (connected simple graph on $n = 1$ vertex), has adjacency rank $r(K_1) = 0$, and therefore admits no connected induced subgraph $H$ of order $0$, because an empty graph ($V(H) = \varnothing$) is not connected (`SimpleGraph.Connected` requires `Nonempty`). Likewise, the 1-vertex edgeless quaternion unit gain graph $K_1^\varphi$ is connected with $r(K_1^\varphi) = 0$ and admits no connected induced subgraph of order $0$. Equivalently, the connected conclusion requires at least one edge ($G \neq \perp$, equivalently $r > 0$), which holds automatically in every downstream application in Sections 3–4 (no isolated vertices or $\Delta \ge 2$).
   - **Formalization repair**: [`lemma_2_10`](Papers/arxiv_2504_06674/FullRankSubgraph.lean) (formalizing Lemma 2.8) and [`lemma_2_8_connected`](Papers/arxiv_2504_06674/FullRankSubgraph.lean) (formalizing the connected case of Lemma 2.9) include the explicit hypothesis `G ≠ ⊥` (respectively `Φ.graph ≠ ⊥`).
   - **Counterexamples**: [`lemma_2_10_k1_counterexample`](Papers/arxiv_2504_06674/Witnesses.lean) and [`lemma_2_8_k1_counterexample`](Papers/arxiv_2504_06674/Witnesses.lean) construct $K_1 = (\bot : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,1))$ and $K_1^\varphi$, proving connectedness, rank $0$, and the nonexistence of any connected $0$-vertex full-rank induced subgraph.

## Source & Attribution

- **Title**: *The row left rank of a quaternion unit gain graph in terms of maximum degree*
- **Author(s)**: Yong Lu, Qi Shen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.06674 (`arXiv:2504.06674v1`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Root module**: [`Papers/arxiv_2504_06674.lean`](Papers/arxiv_2504_06674/) (`Papers.arxiv_2504_06674`)
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axioms.

## Scope

This formalization covers all definitions, examples, lemmas, and main theorems of Sections 1–4 of the preprint (`arXiv:2504.06674v1`), built over `Mathlib`, `TauCeti`, [`PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NoncommMatrix/DivisionRingRank.lean), [`PaperLib.LinearAlgebra.NoncommMatrix.RankOperations`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NoncommMatrix/RankOperations.lean), [`PaperLib.Combinatorics.SimpleGraph.PendantPruning`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PendantPruning.lean), and [`PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/TreeMatchingRank.lean).

Notes on domain formalization:
- In Theorems 3.2 and 3.3 (`theorem_3_2` and `theorem_3_3`), the rational-division inequalities and equalities `n / Δ` carry an explicit `[Nonempty V]` hypothesis so the maximum degree `Δ` is strictly positive; the multiplicatively cleared natural-number forms `theorem_3_2_mul` (`Fintype.card V ≤ Φ.rowLeftRank * Φ.graph.maxDegree`) and `theorem_3_3_mul` require no nonemptiness assumption beyond having no isolated vertices.
- In Lemma 2.8 (`lemma_2_10`) and the connected case of Lemma 2.9 (`lemma_2_8_connected`), the connected full-rank induced subgraph statement carries `G ≠ ⊥` / `Φ.graph ≠ ⊥` (equivalently `0 < r`), excluding the 1-vertex edgeless graph `K_1` (see `## Formalization Notes`).

## Mathematical Carriers

All constructions operate directly on canonical types:

- **Quaternions and noncommutative matrix rank**: Edge gains lie in Mathlib's real Hamilton quaternions `ℍ := Quaternion ℝ` with norm `‖q‖ = 1` (`U(ℍ)`), adjacency matrices are `Matrix V V ℍ` (`QuatUnitGainGraph.adjMatrix`), and row left rank is the left `ℍ`-module dimension `Module.finrank ℍ A.leftRowSpace` (`Matrix.divRingRank`), proved equal to the right `ℍᵐᵒᵖ`-column rank over any division ring.
- **Underlying graphs, paths, cycles, trees, and matchings**: Built directly on Mathlib and TauCeti `SimpleGraph V` (`SimpleGraph.Connected`, `SimpleGraph.IsTree`, `SimpleGraph.IsPendant`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `completeBipartiteGraph`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.maxMatchingSize`).

## Module Organization and Source Mapping

| Module | Manuscript Sections & Results | Principal Formalized Content |
|:--- |:--- |:--- |
| [`PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NoncommMatrix/DivisionRingRank.lean) | Sec. 1–2 | Noncommutative matrix rank over division rings (`divRingRank`, rank-nullity, row-left = column-right rank, invertible principal submatrices, pivot deflation) |
| [`PaperLib.LinearAlgebra.NoncommMatrix.RankOperations`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NoncommMatrix/RankOperations.lean) | Sec. 2 | Block diagonal/anti-diagonal rank additivity, conjugate-transpose invariance, vertex-deletion & pendant-pivot identities, Hermitian full-rank principal submatrix selection & basis exchange |
| [`PaperLib.Combinatorics.SimpleGraph.PendantPruning`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PendantPruning.lean) | Sec. 2, 4 | Pendant vertices `IsPendant` and acyclic pruning |
| [`PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/TreeMatchingRank.lean) | Sec. 4 (Lemmas 4.1, 4.3) | Tree/forest rank `2 * maxMatchingSize`, PM-tree longest-path degrees, dual-pendant existence and alternating-path exchange |
| [`Basic.lean`](Papers/arxiv_2504_06674/Basic.lean) | Sec. 1–2 (Lemma 1.1, Example 1.2, Definition 2.2) | `QuatUnitGainGraph`, Hermitian `adjMatrix`, four matrix ranks, switching invariance, `Walk.walkGain`, Cycle Types 1–4 (`CycleType`), `lemma_1_1`, `example_1_1` |
| [`Preliminaries.lean`](Papers/arxiv_2504_06674/Preliminaries.lean) | Sec. 2 (Lemmas 2.1, 2.3, 2.4, 2.5, 2.6) | Vertex deletion & induced monotonicity, pendant-pivot rank identity, component additivity & zero-rank characterization, ranks of `P_n^φ` and `C_n^φ` (Types 1–4) |
| [`FullRankSubgraph.lean`](Papers/arxiv_2504_06674/FullRankSubgraph.lean) | Sec. 2 (Lemmas 2.7, 2.8, 2.9) | Existence of full-rank induced subgraphs of order `r` for general and connected simple and quaternion unit gain graphs |
| [`LowerBound.lean`](Papers/arxiv_2504_06674/LowerBound.lean) | Sec. 3 (Lemma 3.1, Theorems 3.2, 3.3) | Complete bipartite rank `r(K_{a,b}^φ) = 2` iff all `4`-cycles are Type 1; general lower bound `r(Φ) ≥ n / Δ` and component-wise `K_{Δ,Δ}^φ` extremal characterization |
| [`ConnectedLowerBound.lean`](Papers/arxiv_2504_06674/ConnectedLowerBound.lean) | Sec. 4 (Lemmas 4.1, 4.2, 4.3, `Δ = 1` remark, Theorems 4.4, 4.5) | Tree/PM-tree rank (`r(T^φ) = r(T) = 2 m(T)`), longest-path degrees, `connected_maxDegree_one` (`Δ = 1`), connected lower bound `r(Φ) ≥ (n - 2) / (Δ - 1)` for `Δ ≥ 2`, `IsDualPendant`, `exists_isDualPendant`, and characterization of Type 1 `C_n^φ` and Type 1 `K_{n/2,n/2}^φ` |
| [`Witnesses.lean`](Papers/arxiv_2504_06674/Witnesses.lean) | Sec. 2–4 | Concrete nontrivial quaternion witnesses for Cycle Types 1–4, connected `Δ = 1` (`r(P_2^φ) = 2`), Type 1/2 `K_{2,2}^φ` and `K_{3,3}^φ`, `P_4^φ` PM-tree & dual pendant, sharpness examples, and `K_1` counterexamples for Lemmas 2.8 and 2.9 |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_06674
lake exe axioms --module Papers.arxiv_2504_06674
```
