# On the stress transit function (`arXiv:2502.09153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the stress transit function* by Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh.

## Formalization Notes

The notes below record two statement discrepancies identified during the Lean 4 formalization of *On the stress transit function* (`arXiv:2502.09153v1`, `main.tex`), together with Lean counterexamples on genuine simple graphs and the exact amended formulations proved in the codebase, followed by complexity-model notes for the algorithmic results.

---

### 1. Section 2, Theorem 12 (`\label{thm: extreme}`, `main.tex:249`)

#### Source statement (`arXiv:2502.09153v1`, `main.tex:249`)

> Let $G$ be a graph and $K$ an s-convex set of $G$. Then $v$ is an extreme vertex of $K$ if and only if $d_{G-\{v\}}(x,y) \leq 2$ for any $x,y \in N_{G[K]}(v)$.

#### Note

The necessity direction holds for every `s`-convex set $K$: if $v$ is `s`-extreme in $K$, then $v \in K$ and every pair of neighbors $x, y \in N_{G[K]}(v)$ satisfies $d_{G - \{v\}}(x, y) \le 2$. However, the converse does not hold for an arbitrary `s`-convex subset $K \subseteq V(G)$: when $v \in S_G(a, b)$ for some $a, b \in K \setminus \{v\}$, the two neighbors $x, y \in N_G(v)$ produced by Lemma 11 (`\label{l:neighbors}`) lie on a shortest $a,b$-path in $G$, which need not be contained in $K$ unless $K = V(G)$ or $K$ is geodesically convex.

#### Lean counterexample

In `Papers/arxiv_2502_09153/ExtremeGeodetic.lean`, `Papers.arxiv_2502_09153.exists_isStressConvex_not_isStressExtremeIn_of_edist_le_two` exhibits the $5$-vertex simple graph $G$ on `Fin 5` with edges $\{0,1\}, \{0,2\}, \{1,3\}, \{2,3\}, \{3,4\}$, the subset $K = \{0, 3, 4\}$, and the vertex $v = 3 \in K$:

- $K$ is `s`-convex in $G$ because $S_G(0, 3) = \{0, 3\} \subseteq K$, $S_G(0, 4) = \{0, 3, 4\} = K$, and $S_G(3, 4) = \{3, 4\} \subseteq K$.
- The unique neighbor of $v = 3$ in $G[K]$ is $4$, so $d_{G - \{3\}}(x, y) = 0 \le 2$ holds vacuously for all $x, y \in N_{G[K]}(3)$.
- Yet $3 \in S_G(0, 4)$ while $0, 4 \in K \setminus \{3\}$, so $K \setminus \{3\} = \{0, 4\}$ is not `s`-convex and $3$ is not `s`-extreme in $K$.

#### Repaired Lean formulations

- `Papers.arxiv_2502_09153.isStressExtremeIn_imp_edist_le_two` (`ExtremeGeodetic.lean`): necessity for any `s`-convex set $K$.
- `Papers.arxiv_2502_09153.isStressExtreme_iff_edist_le_two` (`ExtremeGeodetic.lean`): full equivalence for $K = V(G)$ (`IsStressExtreme G v`).
- `Papers.arxiv_2502_09153.isStressExtremeIn_iff_edist_le_two_of_isGeodesicallyConvexSet` (`ExtremeGeodetic.lean`): full equivalence whenever $K$ is geodesically convex.

---

### 2. Section 3, Corollary 24 (`main.tex:462`)

#### Source statement (`arXiv:2502.09153v1`, `main.tex:462`)

> For integers $m,n\geq 2$ we have $sn(P_m\Box P_n) = 2\cdot \min{\{m,n\}}$ and $sh(P_m\Box P_n)=4$.

#### Note

The formula $sh(P_m \Box P_n) = 4$ holds for all integers $m, n \ge 2$, and $sn(P_m \Box P_n) = 2 \cdot \min\{m, n\}$ holds whenever $m \neq n$ or $m$ is even. When $m = n \ge 3$ is odd, however, concentric corner layers
$$\{(k, k), (k, m - 1 - k), (m - 1 - k, k), (m - 1 - k, m - 1 - k)\} \quad \bigl(0 \le k < (m - 1)/2\bigr)$$
together with the central vertex $\bigl((m - 1)/2, (m - 1)/2\bigr)$ form a stress set of cardinality $4 \cdot \frac{m - 1}{2} + 1 = 2m - 1 < 2m = 2 \cdot \min\{m, m\}$. In the proof argument on `main.tex:459`, an uncovered interior vertex $(x_i, y_j)$ on the middle row and middle column of an odd square grid can be included directly in $S$ as a single vertex covering itself rather than requiring two vertices in its row or two in its column.

#### Lean counterexample and exact dichotomy

In `Papers/arxiv_2502_09153/CartesianProducts.lean`:

- `Papers.arxiv_2502_09153.stressNumber_pathGraph_boxProd_of_eq_of_odd` proves $sn(P_m \Box P_m) = 2m - 1$ for every odd $m \ge 3$ (in particular $sn(P_3 \Box P_3) = 5 < 6$ and $sn(P_5 \Box P_5) = 9 < 10$).
- `Papers.arxiv_2502_09153.stressNumber_pathGraph_boxProd_of_not_eq_odd` proves $sn(P_m \Box P_n) = 2 \cdot \min\{m, n\}$ whenever $m, n \ge 2$ and $\neg(m = n \wedge \mathrm{Odd}(m))$.
- `Papers.arxiv_2502_09153.stressNumber_pathGraph_boxProd` combines both regimes into the exact formula
  $$sn(P_m \Box P_n) = \begin{cases} 2 \cdot \min\{m, n\} - 1 & \text{if } m = n \text{ is odd}, \\ 2 \cdot \min\{m, n\} & \text{otherwise}, \end{cases}$$
  while `Papers.arxiv_2502_09153.stressHullNumber_pathGraph_boxProd` proves $sh(P_m \Box P_n) = 4$ for all $m, n \ge 2$.

---

### 3. Complexity-Model Notes (Corollary 28, Theorem 29, and Theorem 30)

The algorithmic and complexity results in Sections 3 and 4 are formalized in the multi-tape Turing machine (`TM2`) polynomial-time framework of `PaperLib` (`Computability.ComputableInPolyTime`) over the dense $n^2$-bit adjacency-matrix graph encoding `SimpleGraph.encodeFinGraph`:

- **Section 3, Corollary 28 (`main.tex:619`)**: The source paper states linear time $O(|V| + |E|)$ for computing $sh(G)$ and $sn(G)$ on block graphs (using an adjacency-list RAM model and linear-time cut-vertex detection). In `Papers/arxiv_2502_09153/SplitBlock.lean`, `blockStressNumberAlgo`, `blockStressNumberAlgo_eq_of_isBlockGraph`, and `computableInPolyTime_blockStressNumberAlgo` establish exact correctness and deterministic polynomial-time computability (`ComputableInPolyTime`) over `SimpleGraph.encodeFinGraph`.
- **Section 4, Theorem 29 (`\label{polynom}`, `main.tex:632`)**: The source paper states an explicit $O(n^3)$ word-RAM time bound for computing all stress intervals of an $n$-vertex graph via Brandes' modified BFS. In `Papers/arxiv_2502_09153/PolyIntervals.lean`, `mem_stressInterval_iff_dist_and_count` proves the exact shortest-path count characterization $i \in S(u, v) \iff d_{uv} = d_{ui} + d_{iv} \wedge \sigma_{uv} = \sigma_{ui} \cdot \sigma_{iv}$, and `stressIntervalDecider` / `computableInPolyTime_stressIntervalDecider` (together with `allStressIntervals` / `computableInPolyTime_allStressIntervals`) establish deterministic polynomial-time computability in the `TM2` model.
- **Section 4, Theorem 30 (`main.tex:665`)**: The gadget reduction in `Papers/arxiv_2502_09153/BipartiteStressGadget.lean` (`bipartiteDomToBipartiteStress`) uses the paper's exact graph gadget $G'$ whenever both bipartition classes have size at least $2$ (so that $c, d \in S[\{b_1, \dots, b_n\}]$), and handles the degenerate cases where a color class has size $< 2$ directly in polynomial time via `smallClassDomDecider`, yielding an unconditional polynomial-time many-one reduction for all finite bipartite graphs.

## Source & Attribution

- **Title**: *On the stress transit function*
- **Author(s)**: Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh
- **Copyright**: Copyright © 2025 Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09153 (`arXiv:2502.09153v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2502_09153` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms or conditional hypotheses:

- **Section 1 (Preliminaries)**: Transit function axioms `(t1)`–`(t3)`, geodesic intervals $I_G(u,v)$, stress intervals $S_G(u,v)$, stress convexity (`s`-convexity), stress closure $S_G[U]$, stress sets, stress convex hull $[U]$, stress hull sets, stress-extreme vertices, stress number $sn(G)$, and stress hull number $sh(G)$, together with the fundamental chain $\lvert \mathrm{Ext}_s(G) \rvert \le sh(G) \le sn(G)$ and $2 \le sh(G)$ on nontrivial finite graphs.
- **Section 2 (Basic Properties of Stress Intervals)**: Linear ordering of $S_G(u,v)$ along every geodesic (Remark 1), stress convexity of $S_G(u,v)$ (Proposition 2), vertex-form Menger theorem (Theorem 3), characterization of two-element stress intervals $S_G(u,v) = \{u,v\}$ (Theorem 4), cut-vertex characterization of interior stress vertices in $G[I_G(u,v)]$ (Lemma 5, Proposition 6, Corollary 7), characterization of `s`-trivial graphs and closure under graph join $G \vee H$ and lexicographic product $G \circ H$ (Proposition 8, Corollaries 9–10), neighbor-sandwich lemma (Lemma 11), characterization of `s`-extreme vertices together with a `5`-vertex counterexample for arbitrary `s`-convex subsets (Theorem 12; see `## Formalization Notes`), stress convexity of isometric subgraphs (Proposition 13), characterization of geodetic graphs via $S_G = I_G$ (Proposition 14), and isomorphism with the underlying graph $G_S$ (Proposition 15).
- **Section 3 (Stress Number and Stress Hull Number)**: Isomorphism invariance of `s`-triviality, $sn(G)$, and $sh(G)$; construction of the family $G_{n,k}$ (`n ≥ 2`, `k ≥ 3`, Figure 1) with $\lvert \mathrm{Ext}_s(G_{n,k}) \rvert = 0$, $sh(G_{n,k}) = kn$, and $sn(G_{n,k}) = kn + n$; characterization of graphs with $sn(G) = 2$ or $sh(G) = 2$ as nontrivial paths (Propositions 16–17); characterization of graphs with $sn(G) = \lvert V(G) \rvert$ as `s`-trivial graphs (Theorem 18, Corollary 19); Cartesian box product upper bound $sn(G \Box H) \le \min\{sn(G)\lvert V(H) \rvert, sn(H)\lvert V(G) \rvert\}$, non-aligned stress intervals, `s`-triviality of $G \Box H$, hypercubes $Q_n$, and grid graphs $P_m \Box P_n$ including the odd-square dichotomy $sn(P_m \Box P_m) = 2m - 1$ (Proposition 20, Lemma 21, Proposition 22, Corollaries 23–24; see `## Formalization Notes`); equality $\lvert \mathrm{Ext}_s(G) \rvert = sh(G) = sn(G)$ and polynomial-time computation on split graphs (Theorem 25, Corollary 26); and equality $\lvert \mathrm{Ext}_s(G) \rvert = sh(G) = sn(G) = n - k$ and polynomial-time computation on block graphs (Theorem 27, Corollary 28; see `## Formalization Notes`).
- **Section 4 (Complexity Results)**: Shortest-path count characterization $i \in S(u,v) \iff d_{uv} = d_{ui} + d_{iv} \wedge \sigma_{uv} = \sigma_{ui} \cdot \sigma_{iv}$, polynomial-time decider and all-pairs table computation for stress intervals, and $\mathrm{NP}$ membership of Stress Set (Theorem 29; see `## Formalization Notes`), Bertossi's polynomial-time reduction from Set Cover to Bipartite Dominating Set, and the graph-gadget polynomial-time reduction proving that Bipartite Stress Set is $\mathrm{NP}$-complete (Theorem 30, Figure 3; see `## Formalization Notes`).
- **Section 5 (Concluding Remarks)**: Consists solely of open research problems and questions (`Question 1`–`Question 3`, `Problem 1`–`Problem 3`), which are not claimed as proved theorems.

## Module Structure

- `Papers/arxiv_2502_09153/Basic.lean`: Transit axioms, geodesic and stress intervals, stress convexity, closure, hull, extreme vertices, $sn(G)$, $sh(G)$, and fundamental inequalities.
- `Papers/arxiv_2502_09153/Intervals.lean`: Geodesic distance ordering, stress convexity of intervals, Menger's theorem, two-element stress intervals, cut-vertex decomposition, and `s`-trivial graphs.
- `Papers/arxiv_2502_09153/ExtremeGeodetic.lean`: Neighbor sandwich, `s`-extreme vertex characterizations and `5`-vertex counterexample, isometric subgraphs, geodetic characterization, and underlying graph $G_S$.
- `Papers/arxiv_2502_09153/Invariants.lean`: Isomorphism invariance, extremal family $G_{n,k}$, path characterizations ($sn = 2$, $sh = 2$), and order-attaining graphs ($sn = n$).
- `Papers/arxiv_2502_09153/CartesianProducts.lean`: Cartesian box products $G \Box H$, hypercubes $Q_n$, and grid graphs $P_m \Box P_n$.
- `Papers/arxiv_2502_09153/SplitBlock.lean`: Split graphs, block graphs, and polynomial-time algorithms for $sn(G)$ and $sh(G)$ on both classes.
- `Papers/arxiv_2502_09153/PolyIntervals.lean`: Shortest-path count formula $\sigma_{uv} = \sigma_{ui}\sigma_{iv}$, polynomial-time stress-interval decider and all-pairs table computation, and $\mathrm{NP}$ membership.
- `Papers/arxiv_2502_09153/BipartiteDomination.lean`: Polynomial-time reduction from Set Cover to Bipartite Dominating Set.
- `Papers/arxiv_2502_09153/BipartiteStressGadget.lean`: Stress-set reduction gadget $G'$ from Bipartite Dominating Set and correctness equivalence.
- `Papers/arxiv_2502_09153/BipartiteStressNP.lean`: Polynomial-time computability of the stress-gadget reduction and $\mathrm{NP}$-completeness of Bipartite Stress Set.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`\label{inter}`), Definitions | `Basic.lean` | `IsTransitFunction`, `geodesicInterval`, `stressInterval`, `IsStressConvex`, `stressClosure`, `IsStressSet`, `stressHull`, `IsStressHullSet`, `IsStressExtremeIn`, `IsStressExtreme`, `stressExtremeSet`, `stressNumber`, `stressHullNumber` |
| Section 2, Remark 1 (`\label{st}`) | `Intervals.lean` | `dist_injOn_stressInterval`, `idxOf_support_eq_dist_of_isGeodesic`, `stressInterval_order_along_geodesic` |
| Section 2, Proposition 2 | `Intervals.lean` | `isStressConvex_stressInterval` |
| Section 2, Theorem 3 (`\label{thm:Menger}`) | `Intervals.lean` | `menger_internallyDisjoint_eq_minVertexCut` |
| Section 2, Theorem 4 (`\label{p:S eq u,v}`) | `Intervals.lean` | `stressInterval_eq_pair_iff_of_reachable`, `stressInterval_eq_pair_iff` |
| Section 2, Lemma 5 (`\label{l:cutVertices}`) | `Intervals.lean` | `isCutVertex_induce_geodesicInterval_of_mem_stressInterval` |
| Section 2, Proposition 6 (`\label{s-interval}`) | `Intervals.lean` | `stressInterval_eq_cutVertices_union_pair` |
| Section 2, Corollary 7 | `Intervals.lean` | `mem_stressInterval_iff_geodesicInterval_union` |
| Section 2, Proposition 8 (`\label{s-trivial}`) | `Intervals.lean` | `IsStressTrivial`, `isStressTrivial_tfae` |
| Section 2, Corollary 9 (`\label{join}`) | `Intervals.lean` | `isStressTrivial_join` |
| Section 2, Corollary 10 | `Intervals.lean` | `isStressTrivial_subst` |
| Section 2, Lemma 11 (`\label{l:neighbors}`) | `ExtremeGeodetic.lean` | `exists_adj_mem_stressInterval` |
| Section 2, Theorem 12 (`\label{thm: extreme}`) | `ExtremeGeodetic.lean` | `isStressExtremeIn_imp_edist_le_two`, `isStressExtreme_iff_edist_le_two`, `isStressExtremeIn_iff_edist_le_two_of_isGeodesicallyConvexSet`, `exists_isStressConvex_not_isStressExtremeIn_of_edist_le_two` |
| Section 2, Proposition 13 (`\label{l:isometricISconvex}`) | `ExtremeGeodetic.lean` | `Subgraph.IsIsometric.isStressConvex`, `IsIsometricSet.isStressConvex` |
| Section 2, Proposition 14 (`\label{p:S eq I}`) | `ExtremeGeodetic.lean` | `isGeodetic_iff_stressInterval_eq_geodesicInterval` |
| Section 2, Proposition 15 (`\label{p:underlyingIsomorphic}`) | `ExtremeGeodetic.lean` | `stressUnderlyingGraph`, `nonempty_iso_stressUnderlyingGraph_iff_isGeodetic` |
| Section 3, Opening Inequalities | `Basic.lean` | `card_stressExtremeSet_le_stressHullNumber`, `stressHullNumber_le_stressNumber`, `stressNumber_le_card`, `two_le_stressHullNumber` |
| Section 3, Family $G_{n,k}$ (Figure 1, `\label{e:tn3}`) | `Invariants.lean` | `graphGnk`, `ncard_stressExtremeSet_graphGnk`, `stressHullNumber_graphGnk`, `stressNumber_graphGnk` |
| Section 3, Proposition 16 (`\label{thm:st=2}`) | `Invariants.lean` | `stressNumber_pathGraph`, `stressNumber_eq_two_iff` |
| Section 3, Proposition 17 (`\label{sh=2}`) | `Invariants.lean` | `stressHullNumber_pathGraph`, `stressHullNumber_eq_two_iff` |
| Section 3, Theorem 18 (`\label{thm:st=n}`) & Corollary 19 (`\label{sn=n}`) | `Invariants.lean` | `stressNumber_eq_card_tfae`, `stressNumber_eq_card_iff`, `stressHullNumber_eq_card_of_isStressTrivial` |
| Section 3, Proposition 20 (`\label{cart}`) | `CartesianProducts.lean` | `stressNumber_boxProd_le` |
| Section 3, Lemma 21 (`\label{lemcart}`) | `CartesianProducts.lean` | `stressInterval_boxProd_subset_pair` |
| Section 3, Proposition 22 | `CartesianProducts.lean` | `isStressTrivial_boxProd_iff` |
| Section 3, Corollary 23 | `CartesianProducts.lean` | `isStressTrivial_hypercubeGraph`, `stressNumber_hypercubeGraph`, `stressHullNumber_hypercubeGraph` |
| Section 3, Corollary 24 | `CartesianProducts.lean` | `stressHullNumber_pathGraph_boxProd`, `stressNumber_pathGraph_boxProd_of_not_eq_odd`, `stressNumber_pathGraph_boxProd_of_eq_of_odd`, `stressNumber_pathGraph_boxProd` |
| Section 3, Theorem 25 (`\label{split}`) & Corollary 26 | `SplitBlock.lean` | `IsSplitGraph.isStressSet_stressExtremeSet`, `IsSplitGraph.stressHullNumber_eq_ncard_stressExtremeSet`, `IsSplitGraph.stressNumber_eq_ncard_stressExtremeSet`, `computableInPolyTime_splitStressNumberAlgo` |
| Section 3, Theorem 27 & Corollary 28 | `SplitBlock.lean` | `IsBlockGraph.stressExtremeSet_eq_compl_cutVertices`, `IsBlockGraph.stressNumber_eq_sub_cutVertices`, `IsBlockGraph.stressHullNumber_eq_sub_cutVertices`, `computableInPolyTime_blockStressNumberAlgo` |
| Section 4, Shortest-Path Count Formula & Theorem 29 (`\label{polynom}`) | `PolyIntervals.lean` | `mem_stressInterval_iff_dist_and_count`, `stressIntervalDecider_eq_true_iff`, `computableInPolyTime_stressIntervalDecider`, `allStressIntervals`, `allStressIntervals_getD_eq_true_iff`, `computableInPolyTime_allStressIntervals`, `stressSetLanguage_inNP`, `bipartiteStressSetLanguage_inNP` |
| Section 4, Theorem 30 (Figure 3, `\label{fig:bipartite}`) | `BipartiteDomination.lean`, `BipartiteStressGadget.lean`, `BipartiteStressNP.lean` | `bipartiteDominatingSetLanguage_isNPHard`, `bipartiteDomToBipartiteStress_mem_iff`, `computableInPolyTime_bipartiteDomToBipartiteStress`, `bipartiteStressSetLanguage_isNPComplete` |
