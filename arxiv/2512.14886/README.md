# Chordal Signed Graphs and Signed Bigraphs (`arXiv:2512.14886`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of Jing Huang and Ying Ying Ye, *"Chordal signed graphs and signed bigraphs"* (`arXiv:2512.14886v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `megatheorem` dependencies.

## Source & Attribution

- **Title**: *Chordal signed graphs and signed bigraphs*
- **Author(s)**: Jing Huang, Ying Ying Ye
- **Copyright**: Copyright © 2026 Jing Huang, Ying Ying Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14886 (`arXiv:2512.14886v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All 15 numbered lemmas, theorems, and corollaries of `signed_jan2026.tex` (Sections 2–5), together with the foundational definitions and signed-chordality / strict-chordal-digraph equivalence from Section 1, are formalized under standard Lean axioms. Two intermediate statements in Section 4 (Lemma 8 and Corollary 1) require minor hypothesis repairs as stated in `arXiv:2512.14886v3`; both are accompanied by concrete finite counterexamples and sharp repaired theorems, leaving the main theorem (Theorem 4) and its corollary (Corollary 2) intact (see [Formalization Notes](#formalization-notes)). In addition, the informal statement of Theorem 2 in Section 2 of `signed_jan2026.tex` writes *"signed complete graph"* where the surrounding text and Figure 2 specify *"signed complete bigraph"*; our formalization proves the intended signed complete bigraph characterization.

### Shared Library Foundations (`PaperLib/Combinatorics/SignedGraph/`)

- `PaperLib.Combinatorics.SignedGraph.SignedSimple`: `SimpleGraph.SignedSimpleGraph`, positive/negative adjacency, induced subgraphs, edge deletion, embeddings, isomorphisms, and partial sign templates (`Template`, `Realizes`, `MatchesTemplate`, `ContainsTemplate`).
- `PaperLib.Combinatorics.SignedGraph.Bipartite`: signed bigraphs (`IsSignedBigraph`, `IsSignedBigraphWith`), positive bicliques (`IsPositiveBiclique`), signed simplicial edges (`IsSignedSimplicialEdge`), chordal signed bigraphs (`IsChordalSignedBigraph`), `2K_2`-free non-separable bigraphs (`IsNonSeparableBigraph`, `IsSeparableBigraph`), and canonical orderings (`IsCanonicalOrdering`).
- `PaperLib.Combinatorics.SignedGraph.Chordal`: signed simplicial vertices (`IsSignedSimplicial`), chordal signed graphs (`IsChordalSigned`), signed perfect elimination orderings (`tfae_isChordalSigned`), and the equivalence with strict chordal digraphs (`ofDigraph`, `isChordalSigned_ofDigraph_iff`).

### Paper Modules (`Papers/arxiv_2512_14886/`)

All paper declarations live in `namespace Papers.arxiv_2512_14886` and are re-exported by `Papers/arxiv_2512_14886.lean`.

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Forbidden.lean` | Finite-list graph/template constructors (`graphOfList`, `mkNegTemplate`), templates `F1`–`F6`, minimal complete graphs `Fstar1`–`FstarStar4`, auxiliary configurations `Z1`, `Z2`, `W1`–`W6`, even cycles `C2k` ($k \ge 3$), `D`, infinite tadpole families `tadpoleTemplate`, sums `sumTemplate`, joins `joinTemplate`, and `IsCalFFree`. |
| `ForbiddenProps.lean` | Section 5 structural remarks: every template in $\mathcal{F}$ lacks signed simplicial edges (`IsChordalSignedBigraph.isCalFFree`), and deleting a signed simplicial edge preserves `IsCalFFree` (`IsCalFFree.deleteEdges_singleton_of_isSignedSimplicialEdge`). |
| `ForbiddenBip.lean` | Bipartite template-matching constructors (`containsTemplate_*_of`, `containsTemplateAt_*_of`) for finite templates. |
| `CompleteBigraph.lean` | Section 2: Lemma 1 (`comp_lem`), Theorem 1 (`isChordalSignedBigraph_iff_of_isCompleteBetween`, `isChordalSignedBigraph_iff_of_toSimpleGraph_eq_completeBipartiteGraph`), minimality of `Fstar1`–`FstarStar4`, and Theorem 2 (`isChordalSignedBigraph_iff_minForb_of_isCompleteBetween`). |
| `NonSeparableZ.lean` | Section 3: Lemma 2 (`basic_non_sep`), Lemma 3 (`nonseparableZ1`), and Lemma 4 (`nonseparableZ2`). |
| `NonSeparable.lean` | Section 3: Theorem 3 (`isChordalSignedBigraph_iff_of_isNonSeparableBigraph`). |
| `Separators.lean` | Section 4.1: `MinimallySeparates`, Lemma 5 (`minimallySeparates_positiveBiclique_and_commonNeighbor`), Lemma 7 (`exists_isSignedSimplicialEdge_of_minimallySeparates`), counterexample `s2_5_counterexample`, and repaired Corollary 1 (`s2_5_repaired`). |
| `TadpoleCases.lean` | Section 4.2: separator-aware `Z1`/`Z2` elimination (`nonseparableZ1_with_sep`, `nonseparableZ2_with_sep`) and Cases 1–2 of Lemma 6 (`s1_case1`, `s1_case2`). |
| `TadpoleWitnesses.lean` | Section 4.2: complete-bigraph specialization, Case 3 (`s1_case3`), and Lemma 6 (`exists_W_of_nonSeparable_chordal`). |
| `TadpoleExtend.lean` | Section 4.2: Lemma 9 (`tadpole_extension_of_adj_head`, `tadpole_extension_pos_inr`, `tadpole_extension_head`). |
| `TadpoleBridge.lean` | Section 4.2: tadpole truncation and path prepending, bipartite common-neighbor extraction across a minimal separator (`exists_common_neighbors_of_minSep`, `exists_common_neighbor_of_minSep`), and non-separable side tadpole extraction (`exists_tadpole_at_separator_of_nonSeparable`). |
| `Tadpoles.lean` | Section 4.2: counterexample `s2_counterexample` to unguarded Lemma 8, repaired Lemma 8 (`exists_tadpole_end_adj_of_unique_signedSimplicialEdge`), and separator tadpole extraction (`exists_tadpole_at_separator`). |
| `TadpoleCombinators.lean` | Section 5: tadpole sum/join assembly combinators and chordless-bridge positivity and extension (`chordless_bridge_pos_chords_and_ext`). |
| `MainAssembly.lean` | Section 5: contradiction from two induced tadpoles meeting a minimal separator solely at their ends (`contradiction_of_tadpoles_across_separator`). |
| `Main.lean` | Section 5: Theorem 4 (`isChordalSignedBigraph_iff_isCalFFree`), Corollary 2 (`not_isChordalSignedBigraph_iff_exists_induce_no_simplicial`, `isChordalSignedBigraph_iff_forall_induce_exists_simplicial`), and non-degenerate witnesses (`separable_chordal_witness`, `separable_nonChordal_witness`). |

## Formalization Notes

This section records two discrepancies encountered in intermediate statements of Section 4 (as well as one minor wording slip in Section 2) of Jing Huang and Ying Ying Ye, *"Chordal signed graphs and signed bigraphs"* (`arXiv:2512.14886v3`, `signed_jan2026.tex`). All are local, repairable issues; the main forbidden-subgraph characterization (Theorem 4) and its corollary (Corollary 2) hold as stated and are proved in full.

### 1. Lemma 8 (Section 4 of `signed_jan2026.tex`)

- **Compiled statement**: Let $\widehat{G}$ be a connected chordal signed separable bigraph in which no two signed simplicial edges induce a $2K_2$. Then, for any signed simplicial edge $e$ of $\widehat{G}$, there is an induced tadpole whose end is incident with $e$.
- **Discrepancy**: In the proof, when $S$ minimally separates $\widehat{H}_1$ and $\widehat{H}_2$ with $|V(\widehat{H}_1)| = 2$ (so $\widehat{H}_1$ consists of $e$ alone) and $\widehat{G}_2 = \widehat{G}[V(\widehat{H}_2) \cup S]$ is separable, the text deduces that $e$ is the unique signed simplicial edge of $\widehat{G}$. That implication fails when $\widehat{G}$ has a second signed simplicial edge that shares an edge with $e$ (so the two signed simplicial edges do not induce a $2K_2$).
- **Formalized counterexample**: `Papers.arxiv_2512_14886.s2_counterexample` (`Papers/arxiv_2512_14886/Tadpoles.lean`) constructs an 8-vertex connected chordal separable signed bigraph `Papers.arxiv_2512_14886.s2Ex` (with positive edges and two negative edges `(2, 6)`, `(2, 7)`). Its signed simplicial edges are `s(0, 1)` and `s(4, 3)`, which are joined by the edge `1 — 3` and therefore do not induce a $2K_2$; yet no induced tadpole in `s2Ex` has its end incident with `s(0, 1)`.
- **Repair**: Strengthening the hypothesis to require that $e$ is the unique signed simplicial edge of $\widehat{G}$ restores the claim and suffices for both the inductive step of Lemma 8 and the auxiliary-graph application in Theorem 4. The repaired theorem is proved as `Papers.arxiv_2512_14886.exists_tadpole_end_adj_of_unique_signedSimplicialEdge`, and the direct separator extraction needed in Section 5 is proved as `Papers.arxiv_2512_14886.exists_tadpole_at_separator` (`Papers/arxiv_2512_14886/Tadpoles.lean`).

### 2. Corollary 1 (Section 4 of `signed_jan2026.tex`)

- **Compiled statement**: Let $\widehat{G}$ be a signed separable bigraph and $S$ a set that minimally separates $\widehat{H}_1$ and $\widehat{H}_2$. If either $\widehat{G}[V(\widehat{H}_1) \cup S]$ or $\widehat{G}[V(\widehat{H}_2) \cup S]$ contains an induced graph in $W_5 \cup W_6$ with $x, x'$ being the only vertices in $S$, then $\widehat{G}$ contains an induced graph in $F_5 \cup D$.
- **Discrepancy**: The conclusion relies on Lemma 5 to produce a common neighbor of $x$ and $x'$ in the opposite component, which requires $\widehat{G}$ to contain no induced even cycle $C_{2k}$ ($k \ge 3$). Without forbidding $C_{2k}$ ($k \ge 3$), $x$ and $x'$ need not share a neighbor in the opposite component and $\widehat{G}$ can avoid both $F_5$ and $D$.
- **Formalized counterexample**: `Papers.arxiv_2512_14886.s2_5_counterexample` (`Papers/arxiv_2512_14886/Separators.lean`) constructs a 10-vertex separable signed bigraph `Papers.arxiv_2512_14886.ex` in which $S = \{2, 3\}$ minimally separates $H_1 = \{0, 1, 4\}$ and $H_2 = \{5, 6, 7, 8, 9\}$, $\widehat{G}[H_1 \cup S]$ contains $W_6$ meeting $S$ precisely at $\{2, 3\}$, and `ex` avoids both $F_5$ and $D$ (containing an induced $C_8$ instead).
- **Repair**: Adding the hypothesis that $\widehat{G}$ is $\{C_{2k} : k \ge 3\}$-free restores the implication. The repaired statement is proved as `Papers.arxiv_2512_14886.s2_5_repaired` (`Papers/arxiv_2512_14886/Separators.lean`).

### 3. Theorem 2 wording note (Section 2 of `signed_jan2026.tex`)

- The informal statement of Theorem 2 writes *"signed complete graph"* where the preceding discussion and caption of Figure 2 specify *"signed complete bigraph"*. The formalization in `Papers/arxiv_2512_14886/CompleteBigraph.lean` (`isChordalSignedBigraph_iff_minForb_of_isCompleteBetween` and `isChordalSignedBigraph_iff_minForb_of_toSimpleGraph_eq_completeBipartiteGraph`) proves the intended signed complete bigraph characterization.
