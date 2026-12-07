# Formalization of *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods* (`arXiv:2511.10717v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms of Samuel Schneider and Torsten Ueckerdt, *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods* (`arXiv:2511.10717v1`, `main.tex`).

## Formalization Notes

Source: Samuel Schneider and Torsten Ueckerdt, *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods*, `arXiv:2511.10717v1` (`main.tex`), formalized under standard Lean axioms.

### 1. Small-Order Boundary Cases ($n \in \{4, 5\}$) in Theorem 2

- **Source location**: `main.tex`, Theorem 2 (lines 85–88), together with the proof steps on lines 95–100 and lines 118–123 (`arXiv:2511.10717v1`).
- **Source statement**: For every $3$-connected $n$-vertex graph $G$ in which every open neighborhood $G[N(v)]$ contains a cycle, $|E(G)| \ge \frac{15}{8}n$.
- **Mathematical note**: Under the standard definition of $k$-vertex-connectivity ($|V(G)| > k$ and $G - S$ connected for every $S \subseteq V(G)$ with $|S| < k$), the bound $|E(G)| \ge \frac{15}{8}n$ requires $n \ge 6$; up to graph isomorphism there are two small-order exceptions:
  1. **$n = 4$ ($G \cong K_4$)**: The complete graph $K_4$ is $3$-connected and every vertex neighborhood induces a triangle $K_3$, while $|E(K_4)| = 6 < \frac{15}{8} \cdot 4 = \frac{15}{2}$. In the proof step on lines 97–100, if two adjacent degree-$3$ vertices $u, v \in V_3$ satisfy that $N(u)$ and $N(v)$ induce triangles, then $N(u) \cap N(v)$ has size $2$ and separates $\{u, v\}$ from $V(G) \setminus (\{u, v\} \cup (N(u) \cap N(v)))$ whenever $n \ge 5$; when $n = 4$, no vertices remain outside $\{u, v\} \cup (N(u) \cap N(v))$ and $G - (N(u) \cap N(v)) \cong K_2$ remains connected.
  2. **$n = 5$ ($G \cong K_5 - e \cong K_3 \vee \overline{K_2}$)**: Deleting a single edge from $K_5$ yields a $3$-connected $5$-vertex graph in which the two degree-$3$ endpoints of the missing edge have neighborhood $K_3$ and the three degree-$4$ vertices have neighborhood $K_4 - e$ (containing triangles), while $|E(K_5 - e)| = 9 < \frac{15}{8} \cdot 5 = \frac{75}{8}$. In the twin-vertex reduction on lines 118–123, deleting one of the two degree-$3$ vertices $u, v \in V_3$ with $N(u) = N(v)$ yields $G - u \cong K_4$, which is indeed $3$-connected with cyclic neighborhoods, reducing $n = 5$ to the $n = 4$ exception above.

  For $n = 6$, even when twin degree-$3$ vertices reduce $G$ to $G - u \cong K_5 - e$, one has $|E(G)| = |E(G - u)| + 3 = 9 + 3 = 12 \ge \frac{15}{8} \cdot 6 = \frac{45}{4}$, so induction proceeds unconditionally from $n = 6$ onward.
- **Lean counterexamples** (`Papers/arxiv_2511_10717/DegreeThreeReduction.lean`):
  - `Papers.arxiv_2511_10717.counterexample_completeGraph_fin4`: verifies that `⊤ : SimpleGraph (Fin 4)` is $3$-vertex-connected, every induced neighborhood contains a cycle, and `(((⊤ : SimpleGraph (Fin 4)).edgeSet.ncard : ℚ) < (15 / 8 : ℚ) * Nat.card (Fin 4))` (`6 < 15 / 2`).
  - `Papers.arxiv_2511_10717.counterexample_k5MinusEdge`: verifies that `Papers.arxiv_2511_10717.k5MinusEdge : SimpleGraph (Fin 5)` is $3$-vertex-connected, every induced neighborhood contains a cycle, and `((k5MinusEdge.edgeSet.ncard : ℚ) < (15 / 8 : ℚ) * Nat.card (Fin 5))` (`9 < 75 / 8`).
- **Sharp amended statements and full classification** (`Papers/arxiv_2511_10717/EdgeLowerBound.lean`):
  - Sharp threshold bound ($n \ge 6$): `Papers.arxiv_2511_10717.ncard_edgeSet_ge_fifteen_eighths_natCard`, `Papers.arxiv_2511_10717.ncard_edgeSet_ge_fifteen_eighths_natCard_real`, `Papers.arxiv_2511_10717.fifteen_mul_natCard_le_eight_mul_ncard_edgeSet`, `Papers.arxiv_2511_10717.card_edgeFinset_ge_fifteen_eighths_card`, and `Papers.arxiv_2511_10717.card_edgeFinset_ge_fifteen_eighths_card_real`.
  - Complete classification across all finite orders $n$: `Papers.arxiv_2511_10717.ncard_edgeSet_ge_fifteen_eighths_or_iso_k4_or_iso_k5MinusEdge`, `Papers.arxiv_2511_10717.ncard_edgeSet_ge_fifteen_eighths_of_not_iso`, and `Papers.arxiv_2511_10717.fifteen_mul_natCard_le_or_iso_k4_or_iso_k5MinusEdge` prove without any lower bound on $|V(G)|$ that every finite $3$-connected graph with cyclic neighborhoods either satisfies $|E(G)| \ge \frac{15}{8}|V(G)|$, is isomorphic to $K_4$, or is isomorphic to $K_5 - e$ (via `Papers.arxiv_2511_10717.iso_completeGraph_fin4_of_adj_degThreeSet` and `Papers.arxiv_2511_10717.iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet`).

## Source & Attribution

- **Title**: *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods*
- **Authors**: Samuel Schneider, Torsten Ueckerdt
- **Copyright**: Copyright © 2025 Samuel Schneider, Torsten Ueckerdt (retained from the original preprint under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2511.10717 (`arXiv:2511.10717v1`, `math.CO`, submitted 2025-11-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without warranties or conditions of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_10717.lean` and `Papers/arxiv_2511_10717/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its definitions, statements, constructions, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, construction, equation, and theorem in `main.tex` (`arXiv:2511.10717v1`) is formalized inside `namespace Papers.arxiv_2511_10717` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported `megatheorem`s and zero open-conjecture hypotheses.

## Canonical Carriers

All statements and constructions are formulated directly on canonical `SimpleGraph` carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Vertex connectivity**: `SimpleGraph.IsVertexConnected G 3` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`), requiring $|V(G)| \ge 4$ and preconnectedness of `G.induce Sᶜ` for every vertex set $S$ with $|S| < 3$.
- **Cyclic open neighborhoods**: `∃ (u : G.neighborSet v) (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle` (equivalently `¬ (G.induce (G.neighborSet v)).IsAcyclic` via `SimpleGraph.IsAcyclic`).
- **Vertex separators, independent cuts, forest cuts, and book graphs**: `SimpleGraph.IsVertexSep`, `Papers.arxiv_2511_10717.IsIndependentCut`, `Papers.arxiv_2511_10717.IsForestCut`, and `SimpleGraph.bookGraph` (`PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph`) for the $(n - 2)$-triangle book graph sharing one spine edge.
- **Cartesian products and clique replacement**: `SimpleGraph.boxProd` (`□`) for prism graphs $C_t \mathbin{\square} K_2$ (`Papers.arxiv_2511_10717.prismGraph t`) and `Papers.arxiv_2511_10717.cliqueReplacement H` on `Σ w : W, Option (H.neighborSet w)` for replacing each vertex of a $3$-regular graph $H$ by a copy of $K_4$ with incident edges attached to distinct vertices of each $K_4$.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2511_10717`:

- `Papers/arxiv_2511_10717.lean`: Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2511_10717/Defs.lean` (`main.tex`, lines 69–79, 91–93, 119):
  - Definitions and characterizations of independent cuts (`IsIndependentCut`) and forest cuts (`IsForestCut`), plus tightness of the $(n - 2)$-triangle book graph `SimpleGraph.bookGraph` having $2n - 3$ edges (`ncard_edgeSet_bookGraph_eq_two_mul_natCard_sub_three`) and no independent cut (`not_isIndependentCut_bookGraph`).
  - Minimum-degree, triangle-neighborhood, and simplicial-vertex-deletion lemmas (`three_le_ncard_neighborSet_of_isVertexConnected_three`, `isClique_neighborSet_of_ncard_eq_three`, `isVertexConnected_induce_compl_singleton_of_isClique_neighborSet`).
- `Papers/arxiv_2511_10717/DegreeThreeReduction.lean` (`main.tex`, Theorem 2 lines 91–123, Figure 1, Figure 2):
  - Small-order boundary graphs $K_4$ (`⊤ : SimpleGraph (Fin 4)`) and $K_5 - e$ (`k5MinusEdge : SimpleGraph (Fin 5)`), proving `counterexample_completeGraph_fin4`, `counterexample_k5MinusEdge`, and `not_forall_ncard_edgeSet_ge_fifteen_eighths`.
  - Degree partition into `degThreeSet` ($V_3$) and `degAtLeastFourSet` ($V_{\ge 4}$).
  - Adjacent degree-$3$ size-$2$ separator lemma (`exists_isVertexSep_inter_neighborSet_of_adj_degThreeSet`), `Fin 6` witness (`twoK4SharedEdge`, `witness_adj_degThreeSet_sep_fin6`), isomorphism with $K_4$ (`iso_completeGraph_fin4_of_adj_degThreeSet`), and independence of $V_3$ for $n \ge 5$ (`isIndepSet_degThreeSet_of_five_le_natCard`).
  - Twin degree-$3$ vertex deletion $G - u$ preserving $3$-connectivity and cyclic neighborhoods, isomorphism with $K_5 - e$ at $n = 5$, and joint witness (`isVertexConnected_three_induce_compl_singleton_of_eq_neighborSet`, `not_isAcyclic_neighborSet_induce_compl_singleton_of_eq_neighborSet`, `ncard_edgeSet_eq_induce_compl_singleton_add_three`, `iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet`, `witness_twin_degThreeSet_k5MinusEdge`).
- `Papers/arxiv_2511_10717/EdgeLowerBound.lean` (`main.tex`, Theorem 2 and Equations (1)–(2), lines 85–90, 125–146):
  - Distinct-neighborhood degree bounds (`three_le_ncard_neighborSet_diff_degThreeSet`, `three_add_ncard_inter_degThreeSet_le`) and double-counting bounds (`three_mul_natCard_add_three_mul_degThree_le_two_mul_edges` for Equation (1), `four_mul_natCard_le_two_mul_edges_add_degThree` and `four_mul_natCard_sub_degThree_le_two_mul_edges_int` for Equation (2)).
  - Main lower bound $|E(G)| \ge \frac{15}{8}n$ for $n \ge 6$ (`ncard_edgeSet_ge_fifteen_eighths_natCard`, `ncard_edgeSet_ge_fifteen_eighths_natCard_real`, `card_edgeFinset_ge_fifteen_eighths_card`, `card_edgeFinset_ge_fifteen_eighths_card_real`) and complete all-$n$ classification (`ncard_edgeSet_ge_fifteen_eighths_or_iso_k4_or_iso_k5MinusEdge`, `ncard_edgeSet_ge_fifteen_eighths_of_not_iso`).
- `Papers/arxiv_2511_10717/CliqueReplacement.lean` (`main.tex`, Theorem 3 and Figure 3, lines 153–170):
  - General clique replacement `cliqueReplacement H`, proving preservation of $k$-vertex-connectivity (`isVertexConnected_cliqueReplacement`), cyclic neighborhoods (`exists_isCycle_neighborSet_cliqueReplacement`), $|V(G)| = 4|V(H)|$, $|E(G)| = |E(H)| + 6|V(H)| = \frac{15}{2}|V(H)| = \frac{15}{8}|V(G)|$ for $3$-regular $H$ (`isVertexConnected_three_and_edge_eq_cliqueReplacement`).
- `Papers/arxiv_2511_10717/ExtremalConstruction.lean` (`main.tex`, Theorem 3, lines 148–170):
  - Box-product connectivity lift $G_0 \mathbin{\square} K_2$ (`isVertexConnected_three_boxProd_completeGraph_fin2`) and prism graphs $C_t \mathbin{\square} K_2$ (`prismGraph`, $t \ge 3$).
  - Infinite extremal family (`exists_prism_blowup_fin`, `exists_infinite_isVertexConnected_three_edge_ncard_eq_fifteen_eighths`), $n = 8$ and $n = 16$ constructions (`doubleK4MatchingGraph`, `witness_doubleK4MatchingGraph_distinct_degThreeSet`, `exists_k4_blowup_fin16`), and exact characterizations `exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_iff` and `exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_of_natCard_iff` ($8 \mid n$ and $n > 0$).

## Source Notes & Refinements

See `## Formalization Notes` for details on the two small-order boundary cases $K_4$ ($n = 4$, $6 < \frac{15}{2}$ edges) and $K_5 - e$ ($n = 5$, $9 < \frac{75}{8}$ edges) in Theorem 2, together with their Lean counterexamples and the sharp $n \ge 6$ bound and all-$n$ classification.
