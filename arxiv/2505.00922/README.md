# Cluster Deletion and Clique Partitioning in Graphs with Bounded Clique Number

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2505.00922v2`:

> Nicola Galesi, Tony Huynh, Arnaud Patey, and Fariba Ranjbar,
> *"Cluster deletion in cographs, permutation graphs, and graphs with bounded clique number"*
> (*"Cluster deletion and clique partitioning in graphs with bounded clique number"*),
> `arXiv:2505.00922v2` (2025).

---

## Source & Attribution

* **Title**: *Cluster deletion in cographs, permutation graphs, and graphs with bounded clique
  number* (compiled TeX title: *Cluster deletion and clique partitioning in graphs with bounded
  clique number*)
* **Author(s)**: Nicola Galesi, Tony Huynh, Arnaud Patey, Fariba Ranjbar
* **Copyright**: Original paper copyright © 2025 the author(s) (Nicola Galesi, Tony Huynh, Arnaud
  Patey, Fariba Ranjbar; retained supplied notice `\Copyright{Unknown}` in `arXiv2.tex`), retained
  under the Creative Commons Attribution 4.0 International license.
* **Source**: https://arxiv.org/abs/2505.00922 (formalized version: `arXiv:2505.00922v2`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work and this adapted formalization are provided on an
  "as-is" and "as-available" basis, without warranties or conditions of any kind, either express or
  implied, in accordance with Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2505_00922/`,
  `Papers/arxiv_2505_00922.lean`, `Papers/arxiv_2505_00922/README.md`, and
  `Papers/arxiv_2505_00922/formalization.yaml` constitute an AI-generated formalization adapted
  from the source preprint `arXiv:2505.00922v2`. The mathematical definitions, algorithm
  specifications, counterexample constructions, and theorem proofs have been translated and
  verified in Lean 4 (including the Section 4 majorization clarifications documented under
  `## Formalization Notes` below). No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

---

## Mathematical Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2505_00922` and build
directly on canonical `Mathlib` and `PaperLib` carriers: `SimpleGraph.IsClusterGraph`
(`PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph`), `SimpleGraph.IsCograph` and
`SimpleGraph.IsCotree` (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`),
`SimpleGraph.IsGreedyCliquePartition` (`PaperLib.Combinatorics.CliqueCovering.GreedyPartition`),
`SimpleGraph.permutationGraph` and `SimpleGraph.IsPermutationGraph`
(`PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Permutation`), and
`SimpleGraph.IsMaximumClique`, `SimpleGraph.cliqueNum`, and `SimpleGraph.Subgraph.IsMatching`
(`Mathlib.Combinatorics.SimpleGraph.{Clique,Matching}`).

1. **Cluster Graphs, Clique Partitions, and Cluster Deletion Duality (Sections 1 & 2)**:
   `P_3`-free cluster graphs (`SimpleGraph.IsClusterGraph`), equivalence with connected components
   being cliques (`Papers.arxiv_2505_00922.isClusterGraph_iff_forall_connectedComponent_isClique`),
   finite clique partitions (`Papers.arxiv_2505_00922.CliquePartition`), internal edge sets
   $E(\mathcal{X})$ (`CliquePartition.internalEdges`, `CliquePartition.edgeCount`) and deleted edge
   sets $E(\overline{\mathcal{X}})$ (`CliquePartition.deletedEdges`,
   `CliquePartition.deletedEdgeCount`), exact correspondence between cluster-deletion edge sets and
   clique partitions (`CliquePartition.isClusterGraph_deleteEdges`,
   `exists_cliquePartition_of_isClusterGraph_deleteEdges`), and exact duality
   $$\mathsf{OPT}_{\mathrm{CP}}(G) + \mathsf{OPT}_{\mathrm{CD}}(G) = |E(G)|$$
   (`Papers.arxiv_2505_00922.optCliquePartitionEdges_add_optClusterDeletionEdges`).
2. **Algorithm 1 (`Greedy`) and 2-Approximation Guarantees (Section 3 & Appendix A)**:
   Inductive specification of `Greedy` (`Papers.arxiv_2505_00922.IsGreedyPartition`) and exact
   equivalence (`isGreedyPartition_iff_exists_isGreedyCliquePartition`) with `PaperLib`'s
   `SimpleGraph.IsGreedyCliquePartition`, together with complete proofs from Appendix A of
   Theorem 3.1 (`optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition`,
   `optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyCliquePartition`) and Theorem 3.2
   (`deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition`,
   `deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyCliquePartition`).
3. **Optimality of `Greedy` on Cographs (Section 1 Theorem 1.1 & Section 4)**:
   Lemma 4.1 (`exists_isDisjointUnionPartition_or_isJoinPartition`), Karamata majorization of
   clique partitions (`CliquePartition.topSizesSum`, `CliquePartition.Majorizes`,
   `CliquePartition.edgeCount_le_of_majorizes`, `CliquePartition.isOptimal_of_forall_majorizes`),
   Theorem 4.3 (`majorizes_of_isGreedyPartition`, `majorizes_of_isGreedyCliquePartition`), and
   Theorem 1.1 (`isOptimal_of_isGreedyPartition`, `isOptimal_of_isGreedyCliquePartition`). See
   `## Formalization Notes` below for the two verified counterexamples (`pawCograph` and
   `maximalNotOptimalGraph`) addressing the literal non-decreasing and maximal wording in
   Section 4.
4. **Permutation Graphs, Algorithm 2 (`Smart Greedy`), and Counterexample Families (Section 5)**:
   Canonical permutation graphs $G_\pi$ (`SimpleGraph.permutationGraph`,
   `SimpleGraph.IsPermutationGraph`), canonical graph isomorphism $i \mapsto \pi(i)$ between the
   position-indexed formula of `arXiv2.tex:285` and the value-indexed convention of
   `arXiv2.tex:287` and Section 5 (`permutationGraphIsoInv`), characterization of cliques in $G_\pi$
   as decreasing subsequences (`isClique_permutationGraph_iff`), containment of cographs in
   permutation graphs (`isPermutationGraph_of_isCograph`), the $4$-vertex path $[3, 1, 4, 2]$
   counterexample for `Greedy` (`permPathFourGraph`,
   `isGreedyPartition_permPathFourSuboptPartition`, `not_isOptimal_permPathFourSuboptPartition`),
   Algorithm 2 (`Smart Greedy`, `IsSmartGreedyPartition`) and its optimality on `permPathFourGraph`
   (`isOptimal_of_isSmartGreedyPartition_permPathFourGraph`), the $7$-vertex permutation graph
   $[2, 5, 4, 1, 7, 3, 6]$ counterexample for `Smart Greedy` (`permSevenGraph`,
   `isSmartGreedyPartition_permSevenSuboptPartition`, `not_isOptimal_permSevenSuboptPartition`,
   `isOptimal_of_isSmartGreedyPartition_permSevenGraph_iff`), and the sequential vertex-ordering
   algorithm (`IsOnlineOrderPartition`) with the two $2k$-vertex families in $S_{2k}$
   (`permOrderOne`, `permOrderTwo`, `isOnlineOrderPartition_permOrderOnePairsPartition`,
   `isOnlineOrderPartition_permOrderTwoPairsPartition`,
   `edgeCount_permOrderOnePairsPartition_lt_optCliquePartitionEdges`,
   `edgeCount_permOrderTwoPairsPartition_lt_optCliquePartitionEdges`) having $k < \binom{k+1}{2}$
   edges for all $k \ge 2$.
5. **Algorithm 3 (`Greedy Edmonds`) and $\frac{2\omega'(G)}{\omega'(G)+1}$-Approximation
   (Section 1 Theorem 1.2, Corollary 1.3 & Section 6)**:
   Inductive specification of `Greedy Edmonds` (`IsGreedyEdmondsPartition`) and isomorphism
   transport (`IsGreedyEdmondsPartition.mapIso`), explicit bijection between clique partitions and
   matchings `SimpleGraph.Subgraph.IsMatching` when $\omega(G) \le 2$
   (`CliquePartition.toMatching`, `cliquePartitionOfMatching`,
   `optCliquePartitionEdges_eq_maxMatching`,
   `isOptimal_iff_isMaximumMatching_of_cliqueNum_le_two`), Lemma 6.1
   (`CliquePartition.exists_ordering_of_restrictedEdgeCount_eq_min`), nonnegativity of
   $g(i, k, \ell)$ (`edmondsPolyG_nonneg`), Theorem 1.2 (restated as Theorem 6.2 in Section 6;
   `optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition`), Corollary 1.3
   (`optCliquePartitionEdges_le_edmonds_ratio_of_isPermutationGraph`, formalizing the mathematical
   approximation guarantee; the $O(n^2 \log n)$ RAM-model runtime remark in `arXiv2.tex:246–252` is
   a computational complexity observation outside the pure graph-theoretic model), and
   suboptimality of `Greedy Edmonds` on `permSevenGraph` (`arXiv2.tex:621`,
   `isGreedyEdmondsPartition_permSevenSuboptPartition`).
6. **Asymptotic Tightness Family $G_\ell$ (Section 1 Theorem 1.4 & Section 6 Theorem 6.3)**:
   The recurrence $k_1 = \ell$, $k_i = \lceil (\ell^2 - \sum_{j < i} k_j)/\ell \rceil$ for
   $k_i \ge 3$ (`tightnessK`, `tightnessSteps`, `tightnessCliqueSizes`), verification of Figure 1
   for $\ell = 6$ (`tightnessCliqueSizes_six`), construction of $G_\ell$ on
   $[\ell] \times [\ell]$ (`tightnessGraph`) with $\omega(G_\ell) = \ell$
   (`cliqueNum_tightnessGraph`) and $\mathsf{OPT}_\ell = \ell \binom{\ell}{2}$
   (`optCliquePartitionEdges_tightnessGraph`), the `Greedy Edmonds` clique partition
   $\mathcal{X}_\ell$ (`tightnessEdmondsPartition`,
   `isGreedyEdmondsPartition_tightnessEdmondsPartition`) with edge count
   $f(\ell) = \sum_{i=1}^t \binom{k_i}{2} + \ell(\ell - 1) - \sum_{i=1}^t k_i$
   (`edgeCount_tightnessEdmondsPartition`), and the asymptotic limit
   $$\lim_{\ell \to \infty} \frac{\binom{\ell}{2}+1}{2\binom{\ell}{2}}
     \frac{\mathsf{OPT}_\ell}{|E(\mathcal{X}_\ell)|} = 1$$
   (`tendsto_tightnessGraph_approx_ratio`, `exists_tightness_family`).

---

## Formalization Notes

1. **Non-increasing vs. non-decreasing part-size indexing in Section 4 (`arXiv2.tex:353–379`,
   `arXiv:2505.00922v2`)**:
   On `arXiv2.tex:353`, the majorization relation $\mathcal{X} \preceq \mathcal{Y}$ is written with
   parts indexed in non-decreasing order $|X_1| \le \dots \le |X_s|$ and $|Y_1| \le \dots \le
   |Y_t|$, requiring $\sum_{i=1}^j |X_i| \le \sum_{i=1}^j |Y_i|$ for all $1 \le j \le
   \max\{s, t\}$. Summing the $j$ smallest parts reverses majorization relative to the convex edge
   objective $\sum_i \binom{|X_i|}{2}$, so both literal Lemma 4.2 (`arXiv2.tex:355–357`) and
   literal Theorem 4.3 (`arXiv2.tex:361–379`) fail on the $4$-vertex paw cograph
   $G = (K_2 \sqcup K_1) \vee K_1$.
   In `Papers/arxiv_2505_00922/Majorization.lean` and `Papers/arxiv_2505_00922/Cographs.lean`, we
   prove under standard Lean axioms that on `Papers.arxiv_2505_00922.pawCograph`
   (`isCograph_pawCograph`), the suboptimal partition `pawCographTwoPairsPartition` (`[2, 2]`,
   $2$ edges, `not_isOptimal_pawCographTwoPairsPartition`) is maximal (and greatest) under the
   literal non-decreasing order `CliquePartition.NonDecreasingLe`
   (`isMaximal_nonDecreasingLe_pawCographTwoPairs`, `forall_nonDecreasingLe_pawCographTwoPairs`)
   and strictly dominates the greedy optimal partition `pawCographGreedyPartition` (`[1, 3]`,
   $3$ edges, `isGreedyPartition_pawCographGreedyPartition`,
   `nonDecreasingLe_pawCographGreedy_twoPairs`, `not_nonDecreasingLe_pawCographTwoPairs_greedy`).
   With the standard non-increasing indexing $|X_1| \ge \dots \ge |X_s|$
   (`CliquePartition.topSizesSum`, `CliquePartition.Majorizes`), as used implicitly in the proof on
   `arXiv2.tex:369–378` and in Gao–Hare–Nastos (2013), Lemma 4.2 (repaired below), Theorem 4.3
   (`majorizes_of_isGreedyPartition`), and Theorem 1.1 (`isOptimal_of_isGreedyPartition`) hold for
   all finite cographs.
2. **Maximal vs. maximum (greatest) element in Lemma 4.2 (`arXiv2.tex:355–357`,
   `arXiv:2505.00922v2`)**:
   Lemma 4.2 (`arXiv2.tex:355–357`) states that any clique partition $\mathcal{X}$ of a graph $G$
   that is *maximal* under $\preceq$ is optimal. Even under the repaired non-increasing
   majorization preorder `CliquePartition.Majorizes`, majorization is not a total preorder, so an
   undominated (maximal) partition need not be optimal. In
   `Papers/arxiv_2505_00922/Cographs.lean`, we prove under standard Lean axioms that on the
   $8$-vertex graph `Papers.arxiv_2505_00922.maximalNotOptimalGraph` (the union of cliques
   $\{0, 1, 2, 3, 4\}$, $\{0, 1, 5, 6\}$, and $\{2, 3, 4, 7\}$), the clique partition
   `maximalNotOptimalPartition` (`[5, 2, 1]`, $11$ edges) is maximal under
   `CliquePartition.Majorizes` (`isMaximal_majorizes_maximalNotOptimalPartition`) yet not optimal
   (`not_isOptimal_maximalNotOptimalPartition`), because `maximalNotOptimalBetterPartition`
   (`[4, 4]`) has $12$ edges. Strengthening "maximal" to "maximum" (greatest element:
   `∀ Q, P.Majorizes Q`) yields the repaired Lemma 4.2
   (`CliquePartition.isOptimal_of_forall_majorizes`), and Theorem 4.3
   (`majorizes_of_isGreedyPartition`) proves that `Greedy` produces a greatest element on every
   finite cograph, establishing Theorem 1.1 (`isOptimal_of_isGreedyPartition`) without loss.

---

## Module Mapping

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2505_00922/Defs.lean` | Sections 1, 2, 3, 5, 6, App. A | Cluster-graph characterization, `CliquePartition`, `edgeCount`, `internalEdges`, `deletedEdges`, `deletedEdgeCount`, cluster-deletion duality, `maxCliqueEdges`, `cutEdges`, `cutSize` |
| `Papers/arxiv_2505_00922/Restriction.lean` | Sections 3, 6, App. A | Restriction `restrictParts`, `restrictedEdgeCount`, `induceCompl`, `cons`, edge-counting decompositions, and `pathGraph 3` benchmarks |
| `Papers/arxiv_2505_00922/Greedy.lean` | Sections 3, 4 (Lem. 4.1), App. A | Algorithm 1 (`Greedy`), equivalence with `SimpleGraph.IsGreedyCliquePartition`, Theorems 3.1 and 3.2, and cograph disjoint-union / join decomposition Lemma 4.1 |
| `Papers/arxiv_2505_00922/Majorization.lean` | Section 4 (Lem. 4.2) | `finsetTopCardSum`, `topSizesSum`, `Majorizes`, Karamata inequality, and the `pawCograph` non-decreasing counterexample |
| `Papers/arxiv_2505_00922/Cographs.lean` | Section 1 (Thm. 1.1), Section 4 (Thm. 4.3) | Majorization optimality of `Greedy` on cographs, Theorem 1.1, `pawCograph` greedy witness, and the `8`-vertex `maximalNotOptimalGraph` counterexample |
| `Papers/arxiv_2505_00922/PermutationGraphs.lean` | Sections 2, 5 | `permutationGraphIsoInv`, decreasing-subsequence cliques, cographs as permutation graphs, `permPathFourGraph`, Algorithm 2 (`Smart Greedy`), and optimality on `permPathFourGraph` |
| `Papers/arxiv_2505_00922/PermutationCounterexamples.lean` | Section 5, Section 6 (line 621) | `permSevenGraph` counterexample for `Smart Greedy` and `Greedy Edmonds`, sequential online ordering algorithm `IsOnlineOrderPartition`, and the `S_{2k}` families `permOrderOne` / `permOrderTwo` |
| `Papers/arxiv_2505_00922/GreedyEdmonds.lean` | Section 6 (Alg. 3, Lem. 6.1) | Algorithm 3 (`Greedy Edmonds`), `mapIso`, explicit `SimpleGraph.Subgraph.IsMatching` bijection when $\omega(G) \le 2$, and Lemma 6.1 ordering |
| `Papers/arxiv_2505_00922/EdmondsApprox.lean` | Section 1 (Thm. 1.2, Cor. 1.3), Section 6 (Thm. 6.2) | Polynomial `edmondsPolyG` nonnegativity, Theorem 1.2 / 6.2 approximation ratio, and Corollary 1.3 on permutation graphs |
| `Papers/arxiv_2505_00922/TightnessGraph.lean` | Section 6 (Thm. 6.3, Fig. 1) | Recurrence `k_1, ..., k_t`, Figure 1 ($G_6$), grid graph `tightnessGraph`, clique number $\omega(G_\ell) = \ell$, and $\mathsf{OPT}_\ell = \ell \binom{\ell}{2}$ |
| `Papers/arxiv_2505_00922/Tightness.lean` | Section 1 (Thm. 1.4), Section 6 (Thm. 6.3) | `Greedy Edmonds` partition `tightnessEdmondsPartition`, edge count $f(\ell)$, asymptotic ratio limit $1$, and `exists_tightness_family` |
| `Papers/arxiv_2505_00922.lean` | All sections | Top-level paper umbrella re-exporting all 11 modules |
