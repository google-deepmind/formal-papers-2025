# A Graph-Theoretic Proof of Cramer's Rule (`arXiv:2509.04789v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Sudip Bera, *"A graph-theoretic proof of Cramer's rule"* (`arXiv:2509.04789v1`, DOI `10.22049/cco.2025.30706.2586`, *Communications in Combinatorics and Optimization*, 2025; indexed on arXiv as *"A graph theoretic proof of Cramer's rule"*).

All definitions, lemmas, and theorems in `Papers.arxiv_2509_04789` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conjectures.

## Source & Attribution

- **Title**: *A graph theoretic proof of Cramer's rule* (TeX title: *A graph-theoretic proof of Cramer's rule*)
- **Author(s)**: Sudip Bera
- **Copyright**: Copyright © 2025 Sudip Bera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04789 (`arXiv:2509.04789v1`); DOI: https://doi.org/10.22049/cco.2025.30706.2586; Communications in Combinatorics and Optimization, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2509_04789.lean`: Root export module importing all paper submodules.
- `Papers/arxiv_2509_04789/PathSystems.lean`: Bundled signed path systems (`allPathSystemFinset`, `vdPathSystemFinset`), digraph path matrices (`digraphPathMatrix`), full determinant expansions, the Lindström–Gessel–Viennot path-matrix identity (`det_digraphPathMatrix_eq_sum_vdPathSystemFinset`), and empty-path-system vanishing.
- `Papers/arxiv_2509_04789/CramerDigraph.lean`: The three-layered weighted acyclic digraph $\Gamma$ (`CramerVertex`, `cramerDigraph`), edge-weight assignment `cramerEdgeWeight A x`, boundary tuples `cramerInitial` and `cramerTerminal`, exhaustive walk classification (`cramerSourceSinkEquiv`), the path-matrix identity $M_{AB} = A_i$ (`cramerPathMatrix_eq_updateCol`), and the induced subdigraph $\Gamma \setminus \{X\}$ (`cramerInducedDigraph`) with path matrix $A$ (`cramerInducedPathMatrix_eq`).
- `Papers/arxiv_2509_04789/CramerRule.lean`: The explicit bijection `vdCramerEquiv` between vertex-disjoint path systems in $\Gamma \setminus \{X\}$ and $\Gamma$, sign preservation and weight scaling by $x_i$, sum factorization (`sum_vdPathSystem_cramerDigraph_eq_mul`), Cramer's rule over commutative rings (`det_updateCol_eq_mul_det`) and fields (`cramers_rule`), the `n = 3`, `i = 1` demonstration (`example_dim3_sum_vdPathSystem`, `example_dim3_det_updateCol_eq_mul_det`), and the concrete non-diagonal invertible `3 × 3` witness `exists_nondegenerate_cramers_rule_dim3`.
- `## Formalization Notes`: Formalization notes (`None.`).

## Correspondence with Source (`Cramers-1.tex`)

| Paper item (`Cramers-1.tex`) | Lean declaration(s) in `Papers.arxiv_2509_04789` |
|:--- |:--- |
| Path matrix $M_{AB}$, path systems, $\det(M_{AB}) = \sum_{\mathcal{P}} \mathrm{sgn}(\mathcal{P}) w(\mathcal{P})$ (line 57) | `allPathSystemFinset`, `vdPathSystemFinset`, `digraphPathMatrix`, `det_digraphPathMatrix_eq_sum_allPathSystemFinset` |
| Lemma 1.1 (`\label{Lemma:LGV-lemma}`, lines 59–61) | `det_pathWeightMatrix_eq_sum_vdPathSystemFinset`, `det_digraphPathMatrix_eq_sum_nonIntersecting`, `det_digraphPathMatrix_eq_sum_vdPathSystemFinset` |
| Vanishing when no path system exists (line 62) | `det_pathWeightMatrix_eq_zero_of_isEmpty_pathTuple`, `det_digraphPathMatrix_eq_zero_of_isEmpty_pathTuple` |
| Weighted digraph $\Gamma$, boundary sets $A, B$, Figure 1 (`\label{fig:cramer-general}`, lines 93–200) | `CramerVertex`, `cramerDigraph`, `isAcyclic_cramerDigraph`, `cramerEdgeWeight`, `cramerInitial`, `cramerTerminal` |
| Path-weight sum to $X$ and matrix identity $M_{AB} = A_i$ (lines 201–240) | `cramerSourceSinkEquiv`, `totalPathWeight_cramerDigraph_source_sink`, `totalPathWeight_cramerDigraph_source_mid`, `cramerPathMatrix_eq_updateCol` |
| Induced subdigraph $\Gamma \setminus \{X\}$, bijection $VD(\Gamma \setminus \{X\}) \simeq VD(\Gamma)$, $\mathrm{sgn}$ and $w$ laws (lines 241–245) | `cramerInducedDigraph`, `cramerInducedPathMatrix_eq`, `extendPathTuple`, `vdCramerEquiv`, `sign_vdCramerEquiv`, `pathTupleWeight_vdCramerEquiv`, `sum_vdPathSystem_cramerDigraph_eq_mul` |
| Theorem (Cramer's rule, lines 86–91, 200, 244–245) | `det_updateCol_eq_mul_det`, `cramers_rule` |
| Example ($n = 3$, $i = 1$) & Figure 2 (`\label{fig:cramer}`, lines 249–339) | `example_dim3_sum_vdPathSystem`, `example_dim3_det_updateCol_eq_mul_det`, `exists_nondegenerate_cramers_rule_dim3` |
