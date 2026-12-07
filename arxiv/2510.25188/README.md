# Formalization of `arXiv:2510.25188v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source
`Planar-Brace.tex` of Koustav De,
*"A Tight Lower Bound on Cubic Vertices and Upper Bounds on Thin and Non-thin edges in Planar
Braces"* (`arXiv:2510.25188v1`), together with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2510_25188/Errata.lean)
and the amended statements proved in [`HeLuThinEdges.lean`](Papers/arxiv_2510_25188/HeLuThinEdges.lean) and
[`PlanarBraces.lean`](Papers/arxiv_2510_25188/PlanarBraces.lean).

1. **Missing vertex-order bound `6 ≤ |V(G)|` in Theorem 2.1
   (`Planar-Brace.tex`, lines 191–194; proof lines 217–247).**
   - *Source statement*: Asserts unconditionally that the set of planar braces without any cubic
     vertices is empty.
   - *Discrepancy*: The proof appeals at line 225 to the minimum degree bound $\delta(G) \ge 3$,
     which holds for braces with more than $4$ vertices (`6 ≤ |V(G)|` since braces have even
     order). However, the $4$-cycle `SimpleGraph.cycleGraph 4` ($C_4$), which line 106 explicitly
     cites as the minimum brace, is a finite planar brace with degree $2$ at every vertex and hence
     zero cubic vertices.
   - *Counterexample & repair*: `Papers.arxiv_2510_25188.erratum_brc_without_cubic_counterexample`
     verifies that `cycleGraph 4` is a finite topologically planar brace with `cubicVertices = ∅`.
     Under the intended hypothesis `6 ≤ Nat.card V` (or `∀ v, 4 ≤ (G.neighborSet v).ncard`), the
     claim holds and is proved in `not_exists_planar_brace_without_cubic_of_six_le`,
     `planar_brace_six_le_no_cubic_empty`, and `not_exists_planar_brace_min_degree_four`.

2. **Missing vertex-order bound `6 ≤ |V(G)|` in Theorem 1.2
   (`Planar-Brace.tex`, lines 128–131).**
   - *Source statement*: States the He–Lu thin-edge lower bound
     $|E_T(G)| \ge \frac{2 - 5k}{2}|V(G)| + 1$ for any brace $G$ with $n_3 = k|V(G)|$ and $k < 0.4$.
   - *Discrepancy*: Thin edges are defined in the text (lines 106 and 189) for braces on at least
     six vertices. Without `6 ≤ |V(G)|`, `cycleGraph 4` ($|V| = 4$, $n_3 = 0$, $k = 0 < 0.4$) has
     only $4$ thin edges, which is strictly less than $\frac{2 - 0}{2}\cdot 4 + 1 = 5$.
   - *Counterexample & repair*: `Papers.arxiv_2510_25188.erratum_helu_thin_bound_small_counterexample`
     confirms the failure on `cycleGraph 4`, and `two_mul_ncard_thinEdges_ge` /
     `ncard_thinEdges_ge_of_cubic_lt` prove the He–Lu bound under `6 ≤ Nat.card V`.

3. **Empty non-cubic set case in Corollary 2
   (`Planar-Brace.tex`, lines 203–206; proof lines 311–317).**
   - *Source statement*: Claims that for every planar brace $G$ on $n$ vertices, the subgraph
     $G_{NT}$ spanned by nonthin edges with both endpoints in $S_1 = \{v \mid d(v) \ge 4\}$ is a
     forest with at most $n - 9$ edges.
   - *Discrepancy*: Line 312 bounds the edge count of the forest $G_{NT}$ by $|S_1| - 1$, which
     requires $S_1 \ne \emptyset$. When $S_1 = \emptyset$ (every vertex is cubic, or $|V| \le 4$),
     $G_{NT}$ has $0$ edges while $n - 9 < 0$ for all $n \le 8$. In particular, the $3$-cube
     `SimpleGraph.hypercubeGraph 3` ($Q_3$) is a finite planar brace on $8 \ge 6$ vertices whose
     nonthin non-cubic forest has $0 > 8 - 9 = -1$ edges.
   - *Counterexample & repair*: `Papers.arxiv_2510_25188.erratum_nonthin_bound_counterexample`
     refutes the unguarded `n - 9` inequality on `SimpleGraph.hypercubeGraph 3`. The sharp bound
     `((nonthinNoncubicEdgeSet G).ncard : ℤ) ≤ (Nat.card V : ℤ) - 9` holds whenever
     `6 ≤ Nat.card V` and `G.nonCubicVertices.Nonempty`
     (`nonthinNoncubicGraph_isAcyclic_and_ncard_le`), as well as unconditionally for
     `9 ≤ Nat.card V` (`nonthinNoncubicGraph_isAcyclic_and_ncard_le_of_nine_le`).

4. **Reversed upper bound in Theorem 2.3
   (`Planar-Brace.tex`, lines 208–211; proof lines 337–345).**
   - *Source statement*: Concludes that for every planar brace satisfying $n_3 < 0.4|V(G)|$, the
     number of thin edges satisfies both $|E_T| \ge |V(G)| - \frac{5}{2}n_3 + 1$ and
     $|E_T| \le |V(G)| - 19$.
   - *Discrepancy*: In the proof (lines 338–344), $n_3 \ge 8$ bounds the He–Lu lower-bound formula
     $f(n_3) = |V(G)| - \frac{5}{2}n_3 + 1$ from above by $|V(G)| - 19$, not $|E_T|$ itself; the
     inequality $|E_T| \ge f(n_3) \le |V(G)| - 19$ does not imply $|E_T| \le |V(G)| - 19$. For
     every $r \ge 6$, the prism-grid `boxGridGraph r` ($C_4 \mathbin{\square} P_r$) is a planar
     brace on $4r \ge 24$ vertices with $n_3 = 8 < 0.4(4r)$ cubic vertices and at least $4r$ thin
     edges, exceeding $4r - 19$.
   - *Counterexample & repair*: `Papers.arxiv_2510_25188.erratum_thin_edge_upper_bound_counterexample`
     proves that `boxGridGraph 6` has $24 \ge 6$ vertices, $8 < 0.4 \cdot 24$ cubic vertices, and
     at least $24 > 5 = 24 - 19$ thin edges. The amended statement
     `planar_brace_thinEdges_analysis` proves the He–Lu lower bound, the $|V(G)| - 19$ upper bound
     on that lower-bound expression, and the valid Euler upper bound $|E_T| \le 2|V(G)| - 4$.

## Source & Attribution

- **Title**: *A Tight Lower Bound on Cubic Vertices and Upper Bounds on Thin and Non-thin edges in Planar Braces*
- **Author(s)**: Koustav De
- **Copyright**: Copyright © 2025 Koustav De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25188 (`arXiv:2510.25188v1`, 2025-10-29); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural preliminaries, propositions, theorems,
corollaries, tightness witnesses, and cited He–Lu auxiliary theorems from
`Planar-Brace.tex` (`arXiv:2510.25188v1`),
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero external theorem axioms and zero `sorry`s.

Notes on scope and source boundary conditions:
- The external figure file `Tight_Cut.pdf` referenced in Figure 1 is absent
  from the arXiv source archive; the corresponding separating-but-not-tight cut is witnessed on the
  standard triangular prism $K_3 \mathbin{\square} K_2$
  (`SimpleGraph.exists_isSeparatingCut_not_isMatchingTightCut`).
- The Carvalho–Lucchesi–Murty conjecture (Conjecture 1) is defined as a universe-polymorphic
  `Prop` (`SimpleGraph.CarvalhoLucchesiMurtyConjecture`) and is not assumed as an axiom.
- Four statement discrepancies in `arXiv:2510.25188v1` (missing `6 ≤ |V(G)|` or `S₁ ≠ ∅`
  hypotheses and a reversed upper bound in Theorem 2.3) are amended in the
  formalized statements and accompanied by compiling counterexamples; see `## Formalization Notes`.

## Module Map

### Paper-Independent Foundations (`PaperLib`)

- [`PaperLib/Combinatorics/SimpleGraph/MatchingCovered.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MatchingCovered.lean):
  `SimpleGraph.IsPerfectMatchingSet`, `SimpleGraph.IsMatchingCovered`, `Graph.IsMatchingCovered`,
  and parity/bipartition consequences (`isMatchingCovered_cycleGraph_four`,
  `not_isMatchingCovered_pathGraph_four`).
- [`PaperLib/Combinatorics/SimpleGraph/MatchingCuts.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MatchingCuts.lean):
  `SimpleGraph.shoreContraction`, `SimpleGraph.IsSeparatingCut`,
  `SimpleGraph.isSeparatingCut_iff_forall_exists_isPerfectMatching` (Proposition 1),
  `SimpleGraph.IsMatchingTightCut`, `SimpleGraph.IsBipartiteWith.isMatchingTightCut_iff_of_odd`
  (Proposition 2), `SimpleGraph.IsBrick`, `SimpleGraph.IsBrace`,
  `isBrace_cycleGraph_four`, and `exists_isSeparatingCut_not_isMatchingTightCut`.
- [`PaperLib/Combinatorics/SimpleGraph/Brace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Brace.lean):
  Lovász–Plummer neighborhood surplus (`SimpleGraph.isBrace_iff_setNeighborSet_ncard`,
  Theorem 1.3), shore vanishing (`IsBrace.eq_empty_of_setNeighborSet_subset`,
  Corollary 1), minimum degree `3` (`IsBrace.three_le_ncard_neighborSet`),
  2-extendability (`SimpleGraph.IsTwoExtendable`,
  `isBrace_iff_isBipartite_and_isTwoExtendable`, Definition 4), single-edge deletion
  (`IsBrace.isMatchingCovered_deleteEdges_singleton`), thin/nonthin edges and $S$-cuts
  (`SimpleGraph.IsThinEdge`, `SimpleGraph.IsSCut`, `IsSCut.card_inter_and_cross_eq`,
  Proposition 3), `SimpleGraph.CarvalhoLucchesiMurtyConjecture`
  (Conjecture 1), and cubic/non-cubic vertex sets (`SimpleGraph.cubicVertices`,
  `SimpleGraph.nonCubicVertices`, `isBrace_completeBipartiteGraph_three`).

### Paper Formalization (`Papers/arxiv_2510_25188`)

- [`Papers/arxiv_2510_25188.lean`](Papers/arxiv_2510_25188/): Root umbrella re-exporting all paper modules.
- [`BoxGridBraces.lean`](Papers/arxiv_2510_25188/BoxGridBraces.lean): Prism-grid graphs `boxGridGraph r := cycleGraph 4 □ pathGraph r`,
  explicit isomorphism `hypercubeThreeIsoBoxGridTwo` (`Q₃ ≃g boxGridGraph 2`), topological
  planarity (`isTopologicallyPlanar_boxGridGraph`, `isTopologicallyPlanar_hypercubeGraph_three`),
  bracehood (`isBrace_boxGridGraph`, `isBrace_hypercubeGraph_three`), degree profile
  (`ncard_cubic_boxGridGraph`), and cycle-layer thin-edge witness
  (`cycleEdge_tightCut_le_three_boxGridGraph`).
- [`HeLuThinEdges.lean`](Papers/arxiv_2510_25188/HeLuThinEdges.lean): Direct proof of the He–Lu nonthin non-cubic forest
  theorem (`isAcyclic_nonthinNoncubicGraph`, `isAcyclic_nonthinNoncubicInducedGraph`,
  Theorem 1.1) via He–Lu Lemmas 8–9, and the thin-edge lower bound
  (`two_mul_ncard_thinEdges_ge`, `ncard_thinEdges_ge_of_cubic_lt`, Theorem 1.2
  for `6 ≤ |V(G)|`).
- [`PlanarBraces.lean`](Papers/arxiv_2510_25188/PlanarBraces.lean): Planar bipartite edge and average-degree bounds
  (`planar_bipartite_edgeSet_ncard_le`, `planar_bipartite_avg_degree_lt_four`,
  Theorem 1.5), non-existence of planar braces without cubic vertices for
  `6 ≤ |V(G)|` (`not_exists_planar_brace_without_cubic_of_six_le`, `planar_brace_six_le_no_cubic_empty`,
  Theorem 2.1), tight lower bound `8 ≤ n_3`
  (`eight_le_ncard_cubicVertices_of_planar_brace`, Theorem 2.2) with $Q_3$
  and `boxGridGraph r` witnesses, nonthin non-cubic edge bound
  (`nonthinNoncubicGraph_isAcyclic_and_ncard_le`, `nonthinNoncubicGraph_isAcyclic_and_ncard_le_of_nine_le`,
  Corollary 2), and thin-edge analysis (`planar_brace_thinEdges_analysis`,
  `eight_div_card_le_cubic_ratio`, Theorem 2.3).
- [`Errata.lean`](Papers/arxiv_2510_25188/Errata.lean): Compiling counterexamples for the four compiled statement
  discrepancies (`cycleGraph 4`, `SimpleGraph.hypercubeGraph 3`, and `boxGridGraph 6`).

## Theorem Correspondence

| Source Statement | Formal Declaration(s) | Status |
|:--- |:--- |:--- |
| Definition 4 | `SimpleGraph.IsTwoExtendable`, `isBrace_iff_isBipartite_and_isTwoExtendable` | Proved |
| Proposition 1 | `SimpleGraph.isSeparatingCut_iff_forall_exists_isPerfectMatching` | Proved |
| Conjecture 1 | `SimpleGraph.CarvalhoLucchesiMurtyConjecture` | Defined (`Prop`) |
| Theorem 1.1 | `Papers.arxiv_2510_25188.isAcyclic_nonthinNoncubicGraph` | Proved |
| Theorem 1.2 | `Papers.arxiv_2510_25188.ncard_thinEdges_ge_of_cubic_lt` | Repaired (`6 ≤ \|V\|`) |
| Theorem 1.3 | `SimpleGraph.isBrace_iff_setNeighborSet_ncard` | Proved |
| Corollary 1 | `SimpleGraph.IsBrace.eq_empty_of_setNeighborSet_subset` | Proved |
| Proposition 2 | `SimpleGraph.IsBipartiteWith.isMatchingTightCut_iff_of_odd` | Proved |
| Proposition 3 | `SimpleGraph.IsSCut.card_inter_and_cross_eq` | Proved |
| Theorem 1.5 | `Papers.arxiv_2510_25188.planar_bipartite_edgeSet_ncard_le` | Proved |
| Theorem 2.1 | `Papers.arxiv_2510_25188.not_exists_planar_brace_without_cubic_of_six_le` | Repaired (`6 ≤ \|V\|`) |
| Theorem 2.2 | `Papers.arxiv_2510_25188.eight_le_ncard_cubicVertices_of_planar_brace` | Proved (+ tightness on $Q_3$) |
| Corollary 2 | `Papers.arxiv_2510_25188.nonthinNoncubicGraph_isAcyclic_and_ncard_le` | Repaired (`S₁ ≠ ∅` / `9 ≤ \|V\|`) |
| Theorem 2.3 | `Papers.arxiv_2510_25188.planar_brace_thinEdges_analysis` | Repaired (`\|E_T\| ≤ 2\|V\| - 4`) |
