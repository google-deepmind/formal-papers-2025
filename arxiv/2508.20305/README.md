# Directed and Undirected Vertex Connectivity Problems are Equivalent for Dense Graphs (`arXiv:2508.20305`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olivier Fischer, Yonggang Jiang, Sagnik Mukhopadhyay, and Sorrachai Yingchareonthawornchai, *Directed and Undirected Vertex Connectivity Problems are Equivalent for Dense Graphs* (`arXiv:2508.20305`).

## Source & Attribution

- **Title**: *Directed and Undirected Vertex Connectivity Problems are Equivalent for Dense Graphs*
- **Author(s)**: Olivier Fischer, Yonggang Jiang, Sagnik Mukhopadhyay, Sorrachai Yingchareonthawornchai
- **Copyright**: Copyright © 2025 Olivier Fischer, Yonggang Jiang, Sagnik Mukhopadhyay, Sorrachai Yingchareonthawornchai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20305 (`arXiv:2508.20305`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the dense directed-to-undirected vertex connectivity reduction of `arXiv:2508.20305` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Given a vertex-weighted directed graph $G = (V, E, w)$ on $n = |V|$ vertices, the reduction constructs an undirected simple graph $G' = (V_{\mathrm{out}} \cup V_{\mathrm{in}}, E', w')$ on $2n$ vertices consisting of cliques on $V_{\mathrm{out}}$ and $V_{\mathrm{in}}$, a perfect matching $\{v_{\mathrm{out}}, v_{\mathrm{in}}\}$ across copies, and edges $\{u_{\mathrm{out}}, v_{\mathrm{in}}\}$ for all $(u, v) \in E$, with weights $w'(v_{\mathrm{out}}) = w'(v_{\mathrm{in}}) = w(v)$.

- **Sections 2–3 (proved unconditionally under standard Lean axioms):** All structural propositions, neighborhood weight identities, cut-value equivalences (global, all-pairs, single-source/sink, and Steiner), vertex/edge/terminal size bounds, and explicit computable cut extraction (`extractDirectedCut` satisfying $w(S) = w'(S') - w(V)$) are formalized in full generality for all nonnegative integer weights $w : V \to \mathbb{N}$ (and specialized to positive weights and unit weights), using `ℕ∞` to handle pairs without separating cuts uniformly.
- **Upstream Library Bridges:** We prove exact equivalence between the unit-weighted undirected minimum vertex cut on non-complete graphs and `TauCeti`'s `SimpleGraph.vertexConnectivity` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`), and between the directed pairwise minimum vertex cut and the minimum weight of a `CslibFrontier` directed vertex cut `Digraph.IsVertexCut` (`CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`).
- **Section 1 Algorithmic Corollaries:** The three algorithmic corollaries in Section 1 (the $n^{2+o(1)}$-time unweighted corollary, the $n^{\omega+o(1)}$-work / $n^{o(1)}$-depth parallel corollary, and Corollary `cor:intro_dirVC` giving $n^{2.99+o(1)}$ weighted time) combine the reduction of Theorem 3.1 with external undirected algorithms from the literature (`[LNPSY25]`, `[BlikstadJMY25]`, `[ChuzhoyT25]`). Since those external algorithms are neither proved in `arXiv:2508.20305` nor formalized upstream, we formalize the exact black-box functional solver reduction (`solveDirectedGlobalOfUndirected` with non-vacuity witness `exists_exact_undirected_solver`) together with the exact asymptotic time, work, and parallel-depth transfer theorems (`asymptotic_near_quadratic_of_near_linear`, `asymptotic_parallel_work_depth_transfer`, `asymptotic_weighted_subcubic_transfer`).

## Modules

- [`Papers/arxiv_2508_20305.lean`](Papers/arxiv_2508_20305/): top-level package export.
- [`Papers/arxiv_2508_20305/Defs.lean`](Papers/arxiv_2508_20305/Defs.lean): weighted directed/undirected vertex cuts (`DirectedVertexCut`, `UndirectedVertexCut`), external neighborhoods, and `ℕ∞`-valued minimum vertex cut invariants.
- [`Papers/arxiv_2508_20305/Construction.lean`](Papers/arxiv_2508_20305/Construction.lean): the reduction graph `reductionGraph`, weight `reductionWeight`, Steiner terminals `reductionTerminals`, copy/projection maps, four-part edge decomposition `edgeSet_reductionGraph_eq_union`, and exact/quadratic vertex, edge, and terminal size bounds.
- [`Papers/arxiv_2508_20305/Reduction.lean`](Papers/arxiv_2508_20305/Reduction.lean): Propositions 3.2–3.3, Lemmas 3.4–3.6, Corollaries 3.7–3.8, computable cut extraction (`extractDirectedCut`) and lifting (`liftDirectedCut`), and Theorem 3.1 (`reduction_theorem`).
- [`Papers/arxiv_2508_20305/UpstreamBridges.lean`](Papers/arxiv_2508_20305/UpstreamBridges.lean): bridges to `TauCeti`'s `SimpleGraph.vertexConnectivity` and `CslibFrontier`'s `Digraph.IsVertexCut`, Section 1 reduction theorems and asymptotic complexity transfers, and the concrete non-degenerate 4-vertex witness (`witness_global_and_pair_cuts`).

## Statement Correspondence (`main.tex`, `arXiv:2508.20305`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2508_20305` |
| :--- | :--- |
| Section 3 construction (L364–375) | `reductionGraph`, `reductionWeight`, `edgeSet_reductionGraph_eq_union`, `card_reductionVertices`, `card_edgeFinset_reductionGraph_eq`, `card_edgeFinset_reductionGraph_le` |
| Proposition 3.2 (`prop:cuts-in-G'`, L390) | `reductionGraph_cut_side_cases` |
| Proposition 3.3 (`prop:cuts-wlog`, L397) | `reductionGraph_cut_orient`, `oriented_cut_projects` |
| Lemma 3.4 (`lemma:neighbors-G'-G`, L405) | `externalNeighborFinset_reductionGraph_eq_union`, `weight_externalNeighborFinset_reductionGraph` |
| Lemma 3.5 (`lemma:min-cut-G'-G`, L428) | `undirectedMinVertexCut_reductionGraph`, `directedMinVertexCut_eq_reductionGraph_sub`, `extractDirectedCut_isMin_global` |
| Lemma 3.6 (`lemma:pair-min-cut-G'-G`, L444) | `undirectedPairMinVertexCut_reductionGraph`, `directedPairMinVertexCut_eq_reductionGraph`, `extractDirectedCut_isMin_pair` |
| Corollary 3.7 (`corollary:single-source-min-cut-G'-G`, L458) | `directedSingleSourceMinVertexCut_eq_reductionGraph`, `directedSingleSinkMinVertexCut_eq_reductionGraph`, `undirectedSingleVertexMinVertexCut_reductionGraph_inl`, `undirectedSingleVertexMinVertexCut_reductionGraph_inr` |
| Corollary 3.8 (`corollary:steiner-min-cut-G'-G`, L470) | `directedSteinerMinVertexCut_eq_reductionGraph`, `iInf_pair_eq_reductionGraph_sub`, `extractDirectedCut_isMin_steiner` |
| Theorem 3.1 (`thm:reduction`, L360) | `reduction_theorem`, `extractDirectedCut`, `weight_extractDirectedCut_eq_sub` |
| Theorem 1.1 (`thm:intro_1`, L278) | `unweighted_global_reduction`, `vertexConnectivity_reductionGraph` |
| Corollary 1.2 (L287) | `asymptotic_near_quadratic_of_near_linear`, `solveDirectedGlobalOfUndirected_isMin` |
| Corollary 1.3 (L291) | `asymptotic_parallel_work_depth_transfer` |
| Theorem 1.4 (`thm:intro_3`, L299) | `allPairs_reduction`, `iInf_isVertexCut_eq_reductionGraph` |
| Theorem 1.5 (`thm:intro_2`, L311) | `weighted_global_reduction` |
| Corollary 1.6 (`cor:intro_dirVC`, L317) | `asymptotic_weighted_subcubic_transfer` |
| Concrete intended-domain witness | `witnessDigraph`, `witnessWeight`, `witness_global_and_pair_cuts` |
