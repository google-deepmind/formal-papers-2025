# Network connectivity analysis via shortest paths (`arXiv:2509.03230v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Network connectivity analysis via shortest paths*
- **Author(s)**: Silvia Noschese, Lothar Reichel
- **Copyright**: Copyright © 2025 Silvia Noschese, Lothar Reichel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03230 (`arXiv:2509.03230v2`); arXiv physics.soc-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

This formalization covers all definitions, propositions, algorithms, remarks, and the worked 5-node network examples in Sections 1–5 of `paperR5_after_galley_proof.tex` (`arXiv:2509.03230v2`) on finite directed graphs (`Digraph V`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 1, 2, and 3 (`PathMatrices.lean`)**: Adjacency-matrix walk counts $A^k$, out-/in-degree sums, equivalence between strong connectivity and irreducibility of $A$ (`isStronglyConnected_iff_isIrreducible_adjMatrix`, `isStronglyConnected_iff_exists_pow_adjMatrix_pos`), modified matrix exponential $\exp_0(A) = \exp(A) - I = \sum_{k=1}^{\infty} A^k / k!$ via `NormedSpace.expTail 1`, $K$-path length matrix $L^{(K)}$ and $K$-path counter matrix $C^{(K)}$, full matrices $L = L^{(n-1)}$ and $C = C^{(n-1)}$, diameter $d_{\mathcal{G}}$ (Equation (3)), Propositions 1–4, a counterexample showing that $L^{(K)}$ need not satisfy the triangle inequality for $1 \le K < n - 1$, and Remark 1 on weighted graphs (`walkWeight`, `kWeightedPathLength`, `weightedDigraph_shortPath_nonmono`).
- **Sections 2 and 4 (`Centrality.lean`)**: Global $K$-efficiency $e^{(K)}_{\mathcal{G}}$, global efficiency $e_{\mathcal{G}}$, global $K$-connectivity $c^{(K)}_{\mathcal{G}}$, global connectivity $c_{\mathcal{G}}$, harmonic centrality $h_i$ (`harmonicCentrality`), harmonic $K_{\rm out}$- / $K_{\rm in}$-centralities, connectivity $K_{\rm out}$- / $K_{\rm in}$-centralities (Definitions 1 and 2) and centers, edge $K$-connectivity centrality $\hat{h}_{i,j}^{(K)}$ (Definition 3), Propositions 5–9, and symmetry identities for undirected graphs (`D.IsSymmetric`).
- **Section 3 Algorithm & Section 4 Center Optimality (`Algorithm.lean`)**: The iterative matrix algorithm `ConnectivityMatrices` for computing $(C^{(K)}, L^{(K)})$ with early stopping (`connectivityMatrices_stabilize_of_forall_ne_zero`), zero-to-$\infty$ and diagonal post-processing (`connectivityMatrices_snd_eq_sub_one`), and full-horizon correctness (`connectivityMatrices_eq`, `connectivityMatrices_full_eq`), together with Remark 2 on edges between the $\hat{h}^{K_{\rm out}}$- and $\hat{h}^{K_{\rm in}}$-centers.
- **Sections 1 and 5 Betweenness (`Betweenness.lean`)**: Edge $K$-betweenness centrality $\hat{b}_{i,j}^{(K)}$ (Definition 4), Brandes-style shortest-path decomposition `kShortestPathsThroughArc_eq_mul`, Proposition 10, node $K$-betweenness centrality (`nodeKBetweennessCentrality`, `nodeBetweennessCentrality`) with vertex decomposition `kShortestPathsThroughNode_eq_mul`, and undirected edge-betweenness symmetry (Remark 5).
- **Section 5 Edge Removal, Algorithms, and Remarks (`EdgeRemoval.lean`)**: Single-arc deletion `D.deleteArc`, Remark 3, Braess-type direct/indirect connectivity increase inequalities and the concrete `Fin 7` witness `braess_scenario_witness` (Subsection 5.1), Proposition 11 (Equation (9)), Girvan–Newman-type edge-removal Algorithms 1 and 2 with termination proofs (Subsection 5.2), Remark 4 characterizing strong connectivity via $L, C$ and exactness at $d_{\mathcal{G}} \le K$, and Remark 5 on symmetric arc-pair deletion `deleteSymmetricArcPair`, undirected Algorithms 1 and 2, and strictly upper-triangular formulas for `D.IsSymmetric`.
- **Section 5 Worked Examples (`Examples.lean`)**: Exact verification of Example 1 (Figure 1, Table 1) and Example 2 on the 5-node, 12-edge directed graph `example1Digraph`, including edge betweenness and edge connectivity centralities across all 12 directed edges of Figure 1, diameter, global efficiency, and global connectivity across all 12 single-arc-deleted graphs `example1Digraph.deleteArc i j` of Table 1, disconnection when deleting $(4, 2)$ ($5 \to 3$), and the Braess-type global connectivity increase when deleting $(2, 1)$ ($3 \to 2$).

External empirical network datasets reported in Section 6 (*Autobahn*, *Air500*, and *Zachary Karate Club*, which are not bundled in the arXiv source archive) are outside the scope of the formalized theorems and small-network examples. Section 7 contains concluding prose remarks.

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_03230.lean` | Umbrella export | Imports all six formalization modules |
| `Papers/arxiv_2509_03230/PathMatrices.lean` | Sections 1, 2 (Equation (3)), and 3 (Propositions 1–4, Remark 1) | `walkCount`, `isStronglyConnected_iff_isIrreducible_adjMatrix`, `modifiedMatrixExp`, `kPathLength`, `kPathCounter`, `graphDiameter_eq_sup_pathLength`, `prop_fnnz_*`, `prop_fnnz2_*`, `prop_fnnz3_*`, `prop_fnnz5_triangle`, `weightedDigraph_shortPath_nonmono` |
| `Papers/arxiv_2509_03230/Centrality.lean` | Sections 2 and 4 (Definitions 1–3, Propositions 5–9) | `globalKEfficiency`, `globalKConnectivity`, `harmonicCentrality`, `connectivityKOutCentrality`, `connectivityKInCentrality`, `edgeKConnectivityCentrality`, `prop_ineq_e`, `prop_ineq_hi_*`, `prop_ineq_he`, `prop_eq_c`, `prop_ineq_c` |
| `Papers/arxiv_2509_03230/Algorithm.lean` | Section 3 (`ConnectivityMatrices`), Section 4 (Remark 2) | `connectivityMatrices`, `connectivityMatrices_eq`, `connectivityMatrices_snd_eq_sub_one`, `connectivityMatrices_full_eq`, `edgeKConnectivityCentrality_le_of_mem_center` |
| `Papers/arxiv_2509_03230/Betweenness.lean` | Sections 1 and 5 (Definition 4, Proposition 10, Remark 5) | `edgeKBetweennessCentrality`, `edgeBetweennessCentrality`, `kShortestPathsThroughArc_eq_mul`, `prop_ineq_he2`, `nodeKBetweennessCentrality`, `nodeBetweennessCentrality`, `kShortestPathsThroughNode_eq_mul`, `edgeKBetweennessCentrality_symm_of_isSymmetric` |
| `Papers/arxiv_2509_03230/EdgeRemoval.lean` | Section 5 (Subsections 5.1–5.2, Proposition 11 / Equation (9), Remarks 3–5) | `globalKEfficiency_deleteArc_le`, `globalEfficiency_deleteArc_le`, `prop_remij`, `braess_direct_connectivity_gt`, `braess_indirect_connectivity_gt`, `braess_scenario_witness`, `alg1Run_not_isStronglyConnected`, `alg2Run_not_isStronglyConnected`, `isStronglyConnected_iff_forall_pathLength_ne_top`, `deleteSymmetricArcPair`, `undirectedAlg1Run_not_isStronglyConnected`, `globalConnectivity_eq_upper_tri_of_isSymmetric` |
| `Papers/arxiv_2509_03230/Examples.lean` | Section 5 (Examples 1–2, Figure 1, Table 1) | `example1Digraph`, `example1Digraph_edist`, `example1Digraph_diam`, `example1Digraph_globalEfficiency`, `example1Digraph_globalConnectivity`, `example1Digraph_globalOneConnectivity`, Figure 1 / Table 1 / Example 2 verification with `D.deleteArc` |
