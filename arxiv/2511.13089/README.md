# Formalization of arXiv:2511.13089

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerry Toft, *A new minor-closed class of transversal matroids*
(`arXiv:2511.13089v1`, submitted 2025-11-17).

This formalization verifies all sound definitions, preliminaries (Lemmas 2.1–2.10), Figure 1
examples, single-element contraction lemmas (Lemmas 3.1–3.4, 3.6–3.7), the sufficient direction of
Theorem 1.1, the full constructive presentation theorem (Theorem 1.2), a sharp repaired version of
Lemma 3.5, and the complete minor-closure theory of path-circular matroids (Lemmas 4.1–4.3 and
Theorem 1.3), all under standard Lean axioms only.

During formalization, **Lemma 3.5** (`lem: tree necessary`, `transversal2.tex:562`) and the
forward ($\Rightarrow$) direction of **Theorem 1.1** (`thm: contraction`,
`transversal2.tex:137`) were found to be false as stated in `arXiv:2511.13089v1`: an explicit
10-element connected, loopless, coloopless transversal matroid with maximal presentation of size
equal to its rank has a minimal presenting graph containing a 3-cycle (not a tree), yet its
single-element contraction is transversal. Both statements are formally refuted in
[`ContractionCounterexample.lean`](Papers/arxiv_2511_13089/ContractionCounterexample.lean), and the remaining results
(Theorem 1.1 ($\Leftarrow$), Theorem 1.2, Lemmas 4.1–4.3, and Theorem 1.3) are completely
independent of Lemma 3.5 and proved in full.

## Source & Attribution

- **Title**: *A new minor-closed class of transversal matroids*
- **Author(s)**: Gerry Toft
- **Copyright**: Copyright © 2025 Gerry Toft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13089 (`arXiv:2511.13089v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma 3.5 (`lem: tree necessary`, `transversal2.tex:562`, `arXiv:2511.13089v1`) and Theorem 1.1 (`thm: contraction`, `transversal2.tex:137`, `arXiv:2511.13089v1`)**:
   - *Counterexample*: Both Lemma 3.5 and the forward ($\Rightarrow$) direction of Theorem 1.1 are
     formally refuted by `Papers.arxiv_2511_13089.disproof_lemma_3_5` and
     `Papers.arxiv_2511_13089.disproof_theorem_1_1` (with standing-hypothesis non-vacuity witness
     `Papers.arxiv_2511_13089.nonvacuity_lemma_3_5_and_theorem_1_1_hypotheses`). On the 10-element
     ground set `{0, …, 9}` with presentation
     `A = ({0,1,2,3}, {0,4,5,6}, {0,7,8,9}, {0,…,9})` of the transversal matroid $N = M[\mathcal A]$
     (rank 4, connected, loopless, coloopless, with $\mathcal A$ maximal) and $e = 0$, every minimal
     $(0, \mathcal A)$-presenting graph consists of a triangle on `{0, 1, 2}` plus one pendant edge
     to `3` (hence contains a cycle), yet $N^* \setminus 0$ is co-transversal (equivalently $N / 0$ is
     transversal, presented by `({1,2,3,4,5,6}, {4,5,6,7,8,9}, {1,2,3,7,8,9})`).
   - *Proof gap*: In the proof of Lemma 3.5 (`transversal2.tex:567`), for a minimal cyclic flat $F$
     of $M \setminus e$ whose induced subgraph $H_F = G[\mathcal A_e(F \cup \{e\})]$ contains a
     cycle $C$, the argument shows that no edge $\{i, j\}$ of $C$ can satisfy
     $\operatorname{cl}_{M \setminus e}(A_i \cup A_j \setminus \{e\}) = F$. However, a bridge
     (cut-edge) of $H_F$ outside $C$ can satisfy
     $\operatorname{cl}_{M \setminus e}(A_i \cup A_j \setminus \{e\}) = F$, allowing
     $\alpha_{M \setminus e}(F) = 0$ even when $H_F$ contains a cycle. On the 10-element matroid in
     `disproof_lemma_3_5` and `disproof_theorem_1_1`, the pendant edge `{0, 3}` has
     deletion-closure $F = \{1, \dots, 9\}$, yielding $\alpha_{M \setminus 0}(F) = 0$ and a
     transversal contraction $M^* / 0$.
   - *Downstream impact*: Only the forward ($\Rightarrow$) direction of Theorem 1.1
     (`thm: contraction`, `transversal2.tex:137`) depends on Lemma 3.5 and is omitted here
     (replaced by `Papers.arxiv_2511_13089.disproof_theorem_1_1`). The reverse ($\Leftarrow$)
     direction of Theorem 1.1 (`Papers.arxiv_2511_13089.isTransversalMatroid_contractElem_of_isTree`),
     **Theorem 1.2** (`Papers.arxiv_2511_13089.isPresentation_contractElem_of_isTree`),
     **Lemmas 3.1–3.4, 3.6–3.7**, **Lemmas 4.1–4.3**, and **Theorem 1.3**
     (`Papers.arxiv_2511_13089.IsPathCircularMatroid.isMinor`) do not depend on Lemma 3.5 and are
     formalized in full.
   - *Sharp repair*: When $H_F$ has strictly fewer bridges than its cyclomatic number
     $|E(H_F)| - |V(H_F)| + 1$ (in particular, whenever $H_F$ is bridgeless, as in Figure 1(a)),
     we prove $\alpha_{M \setminus e}(F) < 0$ and hence $M \setminus e$ is not co-transversal
     (`not_isCotransversalMatroid_deleteElem_of_cycle_bridge_lt`,
     `not_isCotransversalMatroid_deleteElem_of_bridgeless_cycle`,
     `fig1a_contract_not_isTransversalMatroid`).
   - *Note on Theorem 1.1 $(\Leftarrow)$*: The sufficient direction ("if $G$ is a tree, then $M / e$
     is transversal") holds in full and is proved as `isTransversalMatroid_contractElem_of_isTree`.
     When $e$ is a loop of $M$, $\{i : e \in A_i\}$ is empty so $V(G) = \emptyset$; in our
     formalization, `SimpleGraph.IsTree` requires a nonempty vertex set, matching the $k \ge 1$
     standing assumption in Section 3 (`transversal2.tex:430`).

2. **Lemma 2.9 (`lem: alpha_construction`, `transversal2.tex:416`, `arXiv:2511.13089v1`)**:
   The statement omits the standing rank-cardinality hypothesis $|\mathcal A| = r^*(M)$ (used in
   Lemmas 2.3–2.5 and 2.7). Without $|\mathcal A| = r^*(M)$, a maximal presentation may repeat cyclic
   flats or include extra copies of $\emptyset$ beyond $\alpha_M(F)$: we formalize both counterexample
   witnesses (`exists_isMaximalPresentation_ncard_ne_masonAlpha` on $U_{1,2}$ with $A = (\{0,1\}, \emptyset)$,
   and `exists_nonempty_isMaximalPresentation_ncard_ne_masonAlpha` on $U_{0,2}$ with nonempty sets)
   alongside the sharp theorem `ncard_eq_masonAlpha_of_isMaximalPresentation` under
   `Fintype.card ι = M✶.rank`.

3. **Section 4 contraction construction (`transversal2.tex:689–691`, `arXiv:2511.13089v1`)**:
   When the endpoints $u_1, u_k$ of the contracted path $p = (u_1, \dots, u_k)$ are adjacent in $G$
   ($k \ge 3$), the literal vertex-deletion step in `transversal2.tex:689` omits the edge
   $\{u_{1,2}, u_{k-1,k}\}$ in $G'$. Moreover, when another path $q \in \mathcal P \setminus \{p\}$
   contains both $u_1$ and $u_k$ (e.g., on $G = C_5$ with $p = (0,1,2,3)$ and $q = (0,4,3)$), the
   literal substitution rule in `transversal2.tex:691` drops $u_k$ without covering $u_{k-1,k}$,
   breaking the presentation identity of Lemma 4.3. We commit the concrete $C_5$ discrepancy witness
   `exists_literalContractedVerts_discrepancy` and formalize the repaired graph `contractedGraph`
   and path map `contractedPaths` (splitting $q \cap V(p)$ into maximal contiguous subpaths and
   including the wrap-around edge $\{u_{1,2}, u_{k-1,k}\}$ when $G.\mathrm{Adj}\; u_1\; u_k$), under
   which Lemmas 4.1 and 4.3 and Theorem 1.3 hold unconditionally.

4. **Section 4 coloop/unused-vertex reduction (`transversal2.tex:687`, `arXiv:2511.13089v1`) and small path lengths**:
   Even when $M(\mathcal P)$ has no coloops, $|V(G)| > r(M(\mathcal P))$ can occur if $G$ contains
   unused vertices $v$ with $N(v) = \emptyset$. We first prune all unused vertices
   (`isPathCircularCollection_pruneUnused`), after which absence of coloops forces
   $|V(G)| = r(M(\mathcal P))$ by the Hall-defect characterization
   `exists_isColoop_of_rank_lt_card`. Null paths ($k = 0$, loops) and single-vertex paths ($k = 1$)
   are handled explicitly in `contractedGraph`, `contractedPaths`, Lemma 4.1, and Lemma 4.3.

5. **Lemma 4.2 proof argument (`transversal2.tex:798`, `arXiv:2511.13089v1`)**:
   The statement of Lemma 4.2 holds in full, but the step in `transversal2.tex:798` asserting that a
   path containing $u_{i_2}$ and $u_1$ must contain $u_1, \dots, u_{i_2}$ can fail when $G$ contains
   a cycle. Our proof establishes the convexity property
   `IsPathCircularCollection.mem_left_or_right_of_between` by walking from $u_{i_2}$ along $q$ until
   the first visit to $\{u_1, u_k\}$, which stays monotonically on $p$ by the degree-2 condition.

## Module Overview

- [`Papers/arxiv_2511_13089.lean`](Papers/arxiv_2511_13089/) — root export umbrella for all 9 modules.
- [`CotransversalMason.lean`](Papers/arxiv_2511_13089/CotransversalMason.lean) — Section 2 (`prelims`): transversal/co-transversal matroids, Hall's theorem (Lemma 2.1), restriction/deletion presentations (Lemma 2.2), co-transversal rank and independence (Lemmas 2.3–2.5), cyclic flats (Lemma 2.6), presentation replacement (Lemma 2.7), maximal presentations (Lemma 2.8), Mason's $\alpha$-function and criterion (Lemmas 2.9–2.10), plus Lemma 2.9 sharpness witnesses.
- [`PathCircularGraph.lean`](Papers/arxiv_2511_13089/PathCircularGraph.lean) — Section 1 path-circular definitions: `GraphPath`, `IsPathCircularCollection`, `pathCircularMatroid`, `IsPathCircularMatroid`, deletion closure, bicircular and cycle specializations, and prefix/suffix convexity.
- [`PresentingGraph.lean`](Papers/arxiv_2511_13089/PresentingGraph.lean) — Section 1 `(e, A)`-presenting and minimal presenting graphs, Figure 1(a)–(c) characterizations, and Section 3 Lemmas 3.1–3.3.
- [`ContractionTheorem.lean`](Papers/arxiv_2511_13089/ContractionTheorem.lean) — Section 3 Lemmas 3.4, 3.6, and 3.7, closure-system equivalence of fixed-map and all-bijections minimality, Theorem 1.2 (`thm: construction`), Theorem 1.1 ($\Leftarrow$), and Figure 1(b) contraction benchmark.
- [`ContractionCounterexample.lean`](Papers/arxiv_2511_13089/ContractionCounterexample.lean) — Sharp repaired Lemma 3.5 (bridgeless/excess-cycle criteria + Figure 1(a) non-transversality) and the 10-element disproofs of Lemma 3.5 and Theorem 1.1 ($\Rightarrow$) plus standing-hypothesis non-vacuity.
- [`PathCircularContractionDefs.lean`](Papers/arxiv_2511_13089/PathCircularContractionDefs.lean) — Section 4 `ContractedVert`, `contractedGraph`, `contractedPath`, `contractedPaths`, `literalContractedVerts`, `ValidContractedList`, and Cases A and 0/1.
- [`PathCircularContraction.lean`](Papers/arxiv_2511_13089/PathCircularContraction.lean) — Case B analysis and full `contractedVertsList_valid` invariant for `2 ≤ p.verts.length`.
- [`PathCircularLemmas.lean`](Papers/arxiv_2511_13089/PathCircularLemmas.lean) — Contracted-path vertex-membership identities, Lemma 4.1 (`lem: p' path circular`), $C_5$ literal-rule discrepancy witness, Lemma 4.2 (`lem: path minimal graph`), unused-vertex pruning, Hall-defect coloop theorem, and coloop-addition closure.
- [`PathCircularMinors.lean`](Papers/arxiv_2511_13089/PathCircularMinors.lean) — Lemma 4.3 (`lem: contraction`), Theorem 1.3 (`thm: minors`), full minor closure `IsPathCircularMatroid.isMinor`, and a non-degenerate non-bicircular, non-multipath contraction benchmark.

## Paper-to-Lean Map

| Paper Item (`transversal2.tex`) | Status | Lean Declaration (`Papers.arxiv_2511_13089.*`) |
| --- | --- | --- |
| Def. $(e,\mathcal A)$-presenting & minimal graph (L62–72) | Formalized | `IsPresentingMap`, `IsPresentingGraph`, `IsMinimalPresentingGraph` |
| Fig. 1(a)–(c) minimal presenting graphs (L73–135) | Formalized | `fig1a_unique`, `fig1a_isMinimalPresentingGraph`, `fig1b_isMinimalPresentingGraph`, `fig1b_eq_pathGraph_of_isMinimal`, `fig1c_isMinimalPresentingGraph_iff` |
| Theorem 1.1 (`thm: contraction`, L137) ($\Leftarrow$) | Proved | `isTransversalMatroid_contractElem_of_isTree` |
| Theorem 1.1 (`thm: contraction`, L137) ($\Rightarrow$) | **Refuted** | `disproof_theorem_1_1` (+ `nonvacuity_lemma_3_5_and_theorem_1_1_hypotheses`) |
| Theorem 1.2 (`thm: construction`, L141) | Proved | `isPresentation_contractElem_of_isTree` (+ `fig1b_contract_presentation`) |
| Def. path-circular collection & matroid (L157–166) | Formalized | `GraphPath`, `IsPathCircularCollection`, `pathCircularMatroid`, `IsPathCircularMatroid` |
| Bicircular & multi-path specializations (L166) | Proved | `isPathCircularCollection_of_length_le_two`, `isPathCircularCollection_cycleGraph` |
| Theorem 1.3 (`thm: minors`, L238) | Proved | `IsPathCircularMatroid.deleteElem`, `IsPathCircularMatroid.contractElem`, `IsPathCircularMatroid.isMinor` |
| Lemma 2.1 (`lem: Hall`, L258) | Proved | `hasTransversal_iff_forall_finset_ncard_ge`, `hasTransversal_iff_forall_ncard_biUnion_ge` |
| Lemma 2.2 (`lem: deletion presentation`, L267) | Proved | `IsPresentation.restrict`, `IsPresentation.delete` |
| Lemma 2.3 (`lem: rank_general`, L277) | Proved | `cotransversal_rk_eq_sInf` |
| Lemma 2.4 (`lem: rank`, L286) | Proved | `cotransversal_rk_eq_of_isFlat` |
| Lemma 2.5 (`lem: independent`, L292) | Proved | `cotransversal_indep_iff` |
| Lemma 2.6 (`lem: flats`, L318) | Proved | `eq_biUnion_presentedSubsets_of_isCyclicFlat`, `exists_eq_biUnion_of_isCyclicFlat` |
| Lemma 2.7 (`lem: move between presentation`, L358) | Proved | `IsPresentation.replace`, `IsPresentation.update` |
| Lemma 2.8 (`lem: closure is maximal`, L400) | Proved | `isMaximalPresentation_dual_closure` |
| Lemma 2.9 (`lem: alpha_construction`, L416) | Proved (sharp) | `ncard_eq_masonAlpha_of_isMaximalPresentation` (+ 2 counterexamples without `|A| = r*(M)`) |
| Lemma 2.10 (`lem: alpha`, L422) | Proved | `isCotransversalMatroid_iff_forall_masonAlpha_nonneg` |
| Lemma 3.1 (`lem: flat connected`, L437) | Proved | `IsPresentingMap.connected_induce_of_isCyclicFlat` |
| Lemma 3.2 (`lem: flat deletion`, L446) | Proved | `deleteElem_rk_add_presentedSubsets_le`, `deleteElem_rk_add_presentedSubsets_eq_of_isCyclicFlat` |
| Lemma 3.3 (`lem: deletion alpha`, L473) | Proved | `masonAlpha_deleteElem_eq_ncard_of_le_one`, `masonAlpha_deleteElem_eq_ncard_edges_of_one_lt` |
| Lemma 3.4 (`lem: tree sufficient`, L522) | Proved | `isCotransversalMatroid_deleteElem_of_isTree`, `isPresentation_contractedClosurePresentation_of_isTree` |
| Lemma 3.5 (`lem: tree necessary`, L562) | **Refuted + Repaired** | `disproof_lemma_3_5`, `not_isCotransversalMatroid_deleteElem_of_cycle_bridge_lt`, `not_isCotransversalMatroid_deleteElem_of_bridgeless_cycle`, `fig1a_contract_not_isTransversalMatroid` |
| Lemma 3.6 (`lem: extend presentation`, L585) | Proved | `extendPresentation_isMinimalPresentingGraph_of_not_mem`, `extendPresentation_isMinimalPresentingGraph_of_mem` |
| Lemma 3.7 (`lem: simplify presentation`, L613) | Proved | `simplifyPresentation_step` |
| Section 4 contraction construction (L689–691) | Repaired + witness | `contractedGraph`, `contractedPaths`, `exists_literalContractedVerts_discrepancy` |
| Lemma 4.1 (`lem: p' path circular`, L777) | Proved | `isPathCircularCollection_contractedPath`, `isPathCircularCollection_contractedPaths` |
| Lemma 4.2 (`lem: path minimal graph`, L793) | Proved | `pathGraph_isPresentingMap_pathCircular`, `pathGraph_isMinimalPresentingGraph_pathCircular` |
| Lemma 4.3 (`lem: contraction`, L815) | Proved | `pathCircularMatroid_contractElem_eq` (+ `pathCircular_contraction_benchmark`) |
