# Tree Inference with Varifold Distances (`arXiv:2507.11313v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

- **Authors**: Elodie Maignant, Tim Conrad, and Christoph von Tycowicz
- **Title**: *Tree inference with varifold distances*
- **arXiv**: `arXiv:2507.11313v1` (2025)

## Source & Attribution

- **Title**: *Tree inference with varifold distances*
- **Author(s)**: Elodie Maignant, Tim Conrad, Christoph von Tycowicz
- **Copyright**: Copyright © 2025 Elodie Maignant, Tim Conrad, Christoph von Tycowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11313 (`arXiv:2507.11313v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

All mathematical definitions, properties, lemmas, propositions, and asymptotic inequalities of Sections 2–4 of `arXiv:2507.11313v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2507_11313` (Sections 1 and 5 are prose introduction and conclusion sections containing no formal mathematical statements):

1. **Section 2 — Embedded Rooted Trees and Geometric Assumptions (`RootedTreeMetric.lean`, `TreeEmbedding.lean`)**:
   - Rooted trees `T : SimpleGraph V` (`hT : T.IsTree`) with root `r : V` built on the canonical `PaperLib.Combinatorics.SimpleGraph.RootedTree`, `PaperLib.Combinatorics.WeightedGraph.Metric`, and `PaperLib.Geometry.Metric.TreeMetric.Basic` carriers: parent-child relation `IsParent` ($i < j$, alias for `SimpleGraph.IsTree.IsChild`), sequential triples `IsSequentialTriple` ($i < j < k$), branching triples `IsBranchingTriple` ($i < j$, $i < k$, $j \neq k$), distinct-edge classification (`isChild_pair_classification`), and lowest common ancestor path decompositions (`exists_common_ancestor_uniquePath`).
   - Topological and $C^1$-compatible smooth embeddings `EmbeddedRootedTree V n` of rooted trees into $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), root-to-node curves `rootCurve` ($[x_r, x_i]$, Equation 2), edge curves `edgeCurve` ($[x_i, x_j]$, Equation 1), and two-edge sequential curves `twoEdgeCurve` ($[x_i, x_k]$).
   - **Assumption 1** (`EmbeddedRootedTree.SatisfiesAssumption1`): monotonicity of Euclidean distance $\|x - y\|$ with respect to sub-arc length $\ell([x, y])$ between adjacent sequential edges $[x_i, x_j]$ and $[x_j, x_k]$ ($i < j < k$).
   - **Assumption 2** (`EmbeddedRootedTree.SatisfiesAssumption2`): monotonicity of unit tangent difference $\|\vec{t}(x) - \vec{t}(y)\|$ with respect to $\ell([x_i, x]) + \ell([x_i, y])$ between branching edges $[x_i, x_j]$ and $[x_i, x_k]$ ($i < j$, $i < k$, $j \neq k$).
   - **Assumption 3** (`EmbeddedRootedTree.SatisfiesAssumption3`): local Hölder lower bound $\|\vec{t}(x) - \vec{t}(x_i)\| \ge \ell([x_i, x])^a$ with exponent $0 < a < 2$ near any branching node $x_i$.

2. **Section 3 — Distances Between Curves as Oriented Varifolds (`SmoothCurve.lean`, `OrientedVarifold.lean`, `VarifoldInjectivity.lean`, `VarifoldDeformation.lean`)**:
   - Smooth ($C^\infty$) regular injective oriented curves `SmoothRegularCurve n` in $\mathbb{R}^n$, arc length `arcLength` and `subArcLength`, unit oriented tangent vectors `unitTangentAtParam` and `unitTangent`, and the oriented varifold functional `orientedVarifold` (Equation 3), together with domain additivity (`orientedVarifold_split`) and reparameterization invariance (`orientedVarifold_reparam`).
   - Separable Gaussian product varifold kernel `varifoldKernel` built on `PaperLib.Analysis.ReproducingKernel.ProductKernel` (`RKHS.gaussianKernel`, `RKHS.prodKernel`), the canonical RKHS `VarifoldRKHS` (`RKHS.OfKernel (varifoldOpKernel n σx σt)`), Hilbert-space varifold element `varifoldElem` and Riesz dual element `varifoldDualElem`, inner product `varifoldInner` (Equations 4–5), squared norm `varifoldNormSq`, squared distance `varifoldDistSq`, and varifold distance `varifoldDist` (Equation 6) with triangle inequality (`varifoldDist_triangle`) and reparameterization invariance (`varifoldDist_reparam`).
   - Injectivity of the oriented varifold representation (`orientedVarifold_eq_of_varifoldElem_eq`, `imageSet_and_unitTangent_eq_of_varifoldDist_eq_zero`): for $\sigma_x, \sigma_t > 0$, $d_{W^\ast}(\gamma_1, \gamma_2) = 0$ implies identical geometric trace and oriented unit tangent field.
   - Continuity and robustness under $C^1$-uniform ambient deformations and diffeomorphisms (`jacobianMatrix`, `tendsto_varifoldDistSq_of_tendstoUniformlyOn`, `tendsto_varifoldDistSq_compMap`, `tendsto_varifoldDistSq_compDiffeo`, `tendsto_varifoldDist_compDiffeo`, Equation 7 using `Matrix.Norms.Frobenius`).
   - Shared-prefix cancellation (`varifoldDistSq_cancel_shared_prefix`), strict positivity (`varifoldNormSq_pos`), and linear $\sigma_x$ diagonal norm lower bound (`exists_const_mul_le_varifoldNormSq`).

3. **Section 4 — Construction of a Shortest-Path Distance (`TreeEmbedding.lean`, `EdgeOrthogonality.lean`, `ShortestPathDistance.lean`, `ExampleCurves.lean`, `ConcreteExample.lean`)**:
   - Joint small-scale filter `varifoldScaleFilter k₁ k₂` modeling $\sigma_x, \sigma_t \to 0^+$ with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$ (`varifoldScaleFilter_neBot`).
   - **Lemma 1** (`EmbeddedRootedTree.varifoldInner_adjacent_path_isLittleO`, Equation 10): for $i < j < k$ under Assumption 1, $\langle \mu_{[x_i, x_j]}, \mu_{[x_j, x_k]} \rangle_{W^\ast} = o\left(\|\mu_{[x_i, x_j]}\|_{W^\ast}^2 + \|\mu_{[x_j, x_k]}\|_{W^\ast}^2\right)$.
   - **Lemma 2** (`EmbeddedRootedTree.varifoldInner_branching_edges_isLittleO`, Equation 11): for $i < j$, $i < k$ ($j \neq k$) under Assumptions 2 and 3, $\langle \mu_{[x_i, x_j]}, \mu_{[x_i, x_k]} \rangle_{W^\ast} = o\left(\|\mu_{[x_i, x_j]}\|_{W^\ast}^2 + \|\mu_{[x_i, x_k]}\|_{W^\ast}^2\right)$.
   - Node similarity measure `EmbeddedRootedTree.nodeSimilarity` ($\Delta(i, j) = d_{W^\ast}([x_r, x_i], [x_r, x_j])^2$, Equation 8), strict edge-weight positivity `isPosEdgeWeight_nodeSimilarity`, and canonical weighted tree distance `EmbeddedRootedTree.shortestPathDeltaSum` (`E.T.weightedDist (E.nodeSimilarity σx σt)`).
   - **Proposition 1** (`EmbeddedRootedTree.nodeSimilarity_isEquivalent_shortestPathDeltaSum`, `EmbeddedRootedTree.nodeSimilarity_isEquivalent_sum_shortestPath`, `EmbeddedRootedTree.tendsto_nodeSimilarity_div_shortestPathDeltaSum`, Equation 9): under Assumptions 1–3, $\Delta(i, j) \sim \sum_{k=1}^{N-1} \Delta(i_k, i_{k+1})$ along the unique tree path $i = i_1, \dots, i_N = j$ in $T$.
   - **Asymptotic Triangle Inequality** (`EmbeddedRootedTree.nodeSimilarity_triangle_violation_isLittleO`, `EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_triangle`, Equation 12) and **Asymptotic Four-Point Condition** (`EmbeddedRootedTree.nodeSimilarity_four_point_violation_isLittleO`, `EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_four_point`, Equation 13), derived from the exact weighted tree triangle inequality and four-point condition (`shortestPathDeltaSum_triangle`, `shortestPathDeltaSum_four_point`).
   - Concrete non-linear circular-arc embedding `exampleEmbeddedTree : EmbeddedRootedTree (Fin 4) 2` in $\mathbb{R}^2$ jointly satisfying Assumptions 1, 2, and 3, together with concrete instantiations of varifold injectivity, Equation (7), Lemmas 1–2, Proposition 1, and Equations (12)–(13) (`ExampleCurves.lean`, `ConcreteExample.lean`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Primary Declarations |
| :--- | :--- | :--- |
| Section 2: Rooted trees, parent relation $i < j$, tree paths | `Papers/arxiv_2507_11313/RootedTreeMetric.lean` | `IsParent`, `IsSequentialTriple`, `IsBranchingTriple`, `isChild_pair_classification`, `exists_common_ancestor_uniquePath`, `exampleTree` |
| Section 2: Embedded rooted trees (Eqs. 1–2) & Assumptions 1–3 | `Papers/arxiv_2507_11313/TreeEmbedding.lean` | `EmbeddedRootedTree`, `EmbeddedRootedTree.edgeCurve`, `EmbeddedRootedTree.SatisfiesAssumption1`, `EmbeddedRootedTree.SatisfiesAssumption2`, `EmbeddedRootedTree.SatisfiesAssumption3`, `varifoldScaleFilter` |
| Section 3: Smooth curves and oriented varifold functional (Eq. 3) | `Papers/arxiv_2507_11313/SmoothCurve.lean` | `SmoothRegularCurve`, `SmoothRegularCurve.orientedVarifold`, `SmoothRegularCurve.orientedVarifold_split`, `SmoothRegularCurve.orientedVarifold_reparam`, `SmoothRegularCurve.compDiffeo` |
| Section 3: Gaussian product RKHS & varifold distance (Eqs. 4–6) | `Papers/arxiv_2507_11313/OrientedVarifold.lean` | `gaussianKernel`, `varifoldKernel`, `VarifoldRKHS`, `varifoldElem`, `varifoldDualElem`, `varifoldInner`, `varifoldNormSq`, `varifoldDistSq`, `varifoldDist`, `varifoldDist_triangle`, `varifoldDistSq_cancel_shared_prefix`, `exists_const_mul_le_varifoldNormSq` |
| Section 3: Injectivity of oriented varifold representation | `Papers/arxiv_2507_11313/VarifoldInjectivity.lean` | `orientedVarifold_eq_of_varifoldElem_eq`, `imageSet_and_unitTangent_eq_of_varifoldDist_eq_zero` |
| Section 3: Continuity under $C^1$-uniform ambient deformations (Eq. 7) | `Papers/arxiv_2507_11313/VarifoldDeformation.lean` | `jacobianMatrix`, `tendsto_varifoldDistSq_of_tendstoUniformlyOn`, `tendsto_varifoldDistSq_compMap`, `tendsto_varifoldDistSq_compDiffeo`, `tendsto_varifoldDist_compDiffeo` |
| Section 4: Lemmas 1 and 2 (Eqs. 10–11) | `Papers/arxiv_2507_11313/EdgeOrthogonality.lean` | `EmbeddedRootedTree.varifoldInner_adjacent_path_isLittleO`, `EmbeddedRootedTree.varifoldInner_branching_edges_isLittleO`, `EmbeddedRootedTree.varifoldInner_disjoint_edges_isLittleO`, `EmbeddedRootedTree.varifoldInner_distinct_edges_isLittleO` |
| Section 4: Node similarity (Eq. 8), Proposition 1 (Eq. 9), Eqs. 12–13 | `Papers/arxiv_2507_11313/ShortestPathDistance.lean` | `EmbeddedRootedTree.nodeSimilarity`, `EmbeddedRootedTree.isPosEdgeWeight_nodeSimilarity`, `EmbeddedRootedTree.shortestPathDeltaSum`, `EmbeddedRootedTree.nodeSimilarity_isEquivalent_shortestPathDeltaSum`, `EmbeddedRootedTree.nodeSimilarity_isEquivalent_sum_shortestPath`, `EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_triangle`, `EmbeddedRootedTree.exists_isLittleO_nodeSimilarity_four_point` |
| Concrete 2D curved branching tree instantiating Sections 2–4 | `Papers/arxiv_2507_11313/ExampleCurves.lean`, `Papers/arxiv_2507_11313/ConcreteExample.lean` | `exampleEmbeddedTree`, `exampleEmbeddedTree_satisfiesAssumption1`, `exampleEmbeddedTree_satisfiesAssumption2`, `exampleEmbeddedTree_satisfiesAssumption3`, `varifoldDist_upperArc_lowerArc_pos`, `tendsto_varifoldDist_upperArc_scaling`, `exampleEmbeddedTree_proposition1` |
