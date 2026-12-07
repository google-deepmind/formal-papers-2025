# Fast and Accurate Reconstruction of Voronoi Generators in Large Tessellations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the deterministic mathematical theory in Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators in Large Tessellations* (`arXiv:2506.19076v1`, `VoronoiFast.tex`).

## Formalization Notes

The following notes document three statement discrepancies observed in the compiled source `VoronoiFast.tex` (`arXiv:2506.19076v1`), together with compiling Lean counterexamples on genuine planar Voronoi tessellations and the sharp statements proved in the formalization.

1. **Section 2.1.1 (`VoronoiFast.tex`, line 283) — Ridge-vertex versus generator-variable notation in $\mathbf{u}_{ij}$ and $\mathbf{c}_{ij}$**:
   - **Source statement**: After introducing the two endpoints $\mathbf{p}_i, \mathbf{p}_j \in \mathbb{R}^2$ of a finite Voronoi ridge $T_{ij}$, Section 2.1.1 writes
     $$\mathbf{u}_{ij} = \frac{\mathbf{g}_j - \mathbf{g}_i}{\lVert \mathbf{g}_j - \mathbf{g}_i \rVert}, \qquad \mathbf{c}_{ij} = \frac{\mathbf{g}_i + \mathbf{g}_j}{2}, \qquad \mathbf{R}_{ij} = 2\mathbf{u}_{ij}\mathbf{u}_{ij}^\top - \mathbf{I},$$
     and immediately states the linear mirror equalities $\mathbf{g}_j - \mathbf{R}_{0j}\mathbf{g}_0 = (\mathbf{I} - \mathbf{R}_{0j})\mathbf{c}_{0j}$ and $\mathbf{g}_x - \mathbf{R}_{xy}\mathbf{g}_y = (\mathbf{I} - \mathbf{R}_{xy})\mathbf{c}_{xy}$.
   - **Note**: Substituting the unknown site vectors $\mathbf{g}_i, \mathbf{g}_j$ instead of the ridge vertices $\mathbf{p}_i, \mathbf{p}_j$ places $\mathbf{g}_2 - \mathbf{g}_1$ in the $+1$-eigenspace of $\mathbf{R}_{12}$, leaving the nonzero residual $(\mathbf{g}_2 - \mathbf{R}_{12}\mathbf{g}_1) - (\mathbf{I} - \mathbf{R}_{12})\mathbf{c}_{12} = \mathbf{g}_2 - \mathbf{g}_1 \ne \mathbf{0}$.
   - **Counterexample and resolution**: `literal_site_reflector_residual_eq_sub` and `literal_site_reflector_mirror_ne` (`RidgeReflector.lean`) prove that the mirror equality fails for every pair of distinct planar sites $\mathbf{g}_1 \ne \mathbf{g}_2$ under literal site substitution, and `planar_two_site_voronoi_ridge_witness` exhibits this on $S = \{(-1, 0), (1, 0)\}$ with ridge endpoints $(0, -1)$ and $(0, 1)$. Using the distinct ridge vertices $\mathbf{p}, \mathbf{q} \in \mathrm{voronoiCell}(S, \mathbf{g}_1) \cap \mathrm{voronoiCell}(S, \mathbf{g}_2)$ gives the exact mirror equality `mirror_eq_of_voronoi_ridge`.

2. **Appendix A (`\label{A1}`, Step 3, lines 562–565) — Single-pair $1$-dimensional radial kernel versus multi-vertex uniqueness**:
   - **Source statement**: In Appendix A, Steps 1–2 eliminate the neighbor perturbations $\Delta\mathbf{g}_j = \mathbf{R}_{0j}\Delta\mathbf{g}_0$ from a single cyclic neighbor equation to obtain $(\mathbf{R}_{0x} - \mathbf{R}_{xy}\mathbf{R}_{0y})\,\Delta\mathbf{g}_0 = \mathbf{0}$, and Step 3 asserts that because the reflection axes of $\mathbf{R}_{0x}$ and $\mathbf{R}_{0y}$ are not parallel, the only solution is $\Delta\mathbf{g}_0 = \mathbf{0}$.
   - **Note**: Because every planar line reflection has determinant $-1$, the orthogonal product $\mathbf{R}_{0x}^{-1}\mathbf{R}_{xy}\mathbf{R}_{0y}$ also has determinant $-1$ and therefore always has $+1$ as an eigenvalue. Thus a single cyclic triple $(0, x, y)$ always has a $1$-dimensional nullspace, corresponding geometrically to radial homothety $\Delta\mathbf{g}_0 \in \mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v})$ centered at the single Voronoi vertex $\mathbf{v}$ shared by cells $0, x, y$.
   - **Counterexample and resolution**: `det_inv_mul_three_ridgeReflectors`, `exists_ne_zero_ker_three_ridgeReflectors`, and `ker_single_cyclic_pair_iff_mem_span` (`AnchorKernel.lean`) establish the exact $1$-dimensional radial kernel for any single cyclic triple, and `radialTriangleSet` (`RadialScaling.lean`) exhibits an explicit $1$-parameter family of distinct three-site planar Voronoi diagrams sharing the exact same non-parallel Voronoi ridges meeting at $(1, 1)$. Uniqueness of the full system holds as stated in Section 2.1.3 and Appendix A because any finite ridge of the anchor cell has two distinct vertices $\mathbf{v}_1 \ne \mathbf{v}_2$, whose radial lines $\mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v}_1)$ and $\mathbb{R} \cdot (\mathbf{g}_0 - \mathbf{v}_2)$ intersect trivially (`linearIndependent_sub_of_distinct_perpBisector_points`, `anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices`, `existsUnique_anchorPatch_solution` in `AnchorUniqueness.lean`).

3. **Section 4 (`VoronoiFast.tex`, line 355) — Deterministic $\mathcal{O}(n^{1/2})$ diameter bound for arbitrary planar graphs**:
   - **Source statement**: Section 4 states that for an arbitrary planar graph on $n$ vertices the diameter is bounded by $\mathcal{O}(n^{1/2})$, before discussing the high-probability $\mathcal{O}(n^{1/2})$ behavior for $n$ uniform random sites in $[0, \sqrt{n}]^2$.
   - **Note**: An arbitrary connected planar graph on $n$ vertices can have diameter $\Theta(n)$ rather than $\mathcal{O}(n^{1/2})$, and this worst-case linear diameter occurs even for planar Voronoi ridge-adjacency graphs.
   - **Counterexample and resolution**: `collinearSites n` (`BreadthFirstDepth.lean`) places $n$ sites $(j, 0)$ ($0 \le j < n$) along the horizontal axis; its planar Voronoi ridge-adjacency graph `voronoiRidgeGraph (collinearSites n)` is the path graph $P_n$ with exact graph distance and anchor breadth-first depth $n - 1$ (`dist_voronoiRidgeGraph_collinearSites`, `bfsLayerDepth_voronoiRidgeGraph_collinearSites`), giving a counterexample to any $C\sqrt{n}$ upper bound (`exists_voronoiRidgeGraph_linear_bfsLayerDepth`). The $\mathcal{O}(n^{1/2})$ scaling applies to the high-probability random geometric graph regime cited via Penrose rather than to arbitrary planar graphs.

## Source & Attribution

- **Title**: *Fast and Accurate Reconstruction of Voronoi Generators in Large Tessellations*
- **Author(s)**: Carlos M Hernandez-Suarez
- **Copyright**: Copyright © 2025 Carlos M Hernandez-Suarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19076 (`arXiv:2506.19076v1`, version `v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and concrete planar Voronoi benchmarks are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, external axioms, or conditional hypotheses.

- **Formalized deterministic mathematical results**:
  - Perpendicular-bisector characterization of shared closed Voronoi cell boundaries and planar ridge lines (Section 1, Lemma 2.1; Section 2).
  - Algebra and spectral geometry of $2 \times 2$ Householder-type ridge reflector matrices $\mathbf{R} = 2\mathbf{u}\mathbf{u}^\top - \mathbf{I}$, mirror reflection equations across finite Voronoi ridges, closed-form ridge-endpoint reflection, and isometric error non-amplification (Sections 2.1–2.2).
  - The $4k \times 2(k + 1)$ overdetermined anchor-patch linear system $\mathbf{M}\mathbf{z} = \mathbf{b}$ (`Eq. (1)`), Voronoi consistency, nullspace elimination, radial linear independence across distinct ridge endpoints, full column rank, unique solvability, invertibility of $\mathbf{M}^\top \mathbf{M}$, normal-equations generator recovery, and the $1$-dimensional translation nullspace in the degenerate parallel-ridge case (Section 2.1, Section 2.2(b)–(c), Appendix A).
  - Planar Voronoi ridge-adjacency graphs, finiteness of multi-junctions, universal connectedness of the ridge graph for every nonempty finite planar site set, breadth-first reflection layer depth $\mathcal{D}(n)$, multi-anchor depth monotonicity, ridge-length-weighted candidate averaging, single-visit $\mathcal{O}(n)$ reflection step counts, and end-to-end two-stage normal-equations and walk-reflection reconstruction on a concrete 13-site planar Voronoi tessellation (Sections 2.2 and 4, Table 2).
  - Formal analyses, counterexamples on genuine planar Voronoi tessellations, and amended statements for three statement discrepancies in `arXiv:2506.19076v1` (see `## Formalization Notes`).
- **Out of deterministic formalization scope**:
  - Empirical Monte Carlo numerical experiments and double-precision timing/RMSE tables (Section 3, `Table 1`).
  - Probabilistic high-probability bounds for homogeneous Poisson point processes via Penrose's random geometric graph asymptotics and PRAM parallel complexity estimates (Section 4).
  - Python script listings and runtime environment descriptions (Appendix B).

## Module Map

| Module | Source correspondence (`VoronoiFast.tex`, `arXiv:2506.19076v1`) | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2506_19076.lean`](Papers/arxiv_2506_19076/) | Umbrella export for all modules | Re-exports all 10 formalization modules |
| [`BisectorGeometry.lean`](Papers/arxiv_2506_19076/BisectorGeometry.lean) | Sec. 1, Lemma 2.1 (line 72); Sec. 2 (line 277) | `voronoiCell_inter_subset_perpBisector`, `disjoint_openVoronoiCell_perpBisector`, `affineSpan_pair_eq_perpBisector_of_mem_voronoiCell`, `reflection_ridgeLine_eq_right` |
| [`RidgeReflector.lean`](Papers/arxiv_2506_19076/RidgeReflector.lean) | Sec. 2.1.1–2.1.2 (lines 283–285); Sec. 2.2 (lines 296–298) | `ridgeUnitDir`, `ridgeMidpoint`, `ridgeReflector`, `ridgeReflector_mul_self`, `det_ridgeReflector`, `mirror_eq_of_voronoi_ridge`, `literal_site_reflector_mirror_ne`, `endpointReflect`, `dist_endpointReflect_eq`, `endpointReflect_eq_neighbor_of_voronoi_ridge`, `planar_two_site_voronoi_ridge_witness` |
| [`RidgeGraph.lean`](Papers/arxiv_2506_19076/RidgeGraph.lean) | Sec. 2 (lines 277, 296) | `IsVoronoiRidgeAdj`, `voronoiRidgeGraph`, `subsingleton_equidistant_triple`, `voronoiMultiJunctions`, `finite_voronoiMultiJunctions`, `connected_voronoiRidgeGraph` |
| [`BreadthFirstDepth.lean`](Papers/arxiv_2506_19076/BreadthFirstDepth.lean) | Sec. 4 (lines 351–355) | `bfsVisited`, `mem_bfsVisited_iff_dist_le`, `bfsLayerDepth`, `bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist`, `collinearSites`, `bfsLayerDepth_voronoiRidgeGraph_collinearSites`, `exists_voronoiRidgeGraph_linear_bfsLayerDepth` |
| [`AnchorMatrix.lean`](Papers/arxiv_2506_19076/AnchorMatrix.lean) | Sec. 2.1, Eq. `(1)` (lines 281–294) | `cyclicSucc`, `stackGenerators`, `unstackAnchor`, `unstackNeighbors`, `anchorPatchMatrix`, `anchorPatchRhs`, `anchorPatch_tall_of_three_le`, `anchorPatchMatrix_mulVec_stackGenerators` |
| [`AnchorKernel.lean`](Papers/arxiv_2506_19076/AnchorKernel.lean) | Appendix A (lines 510–566, Steps 1–3) | `ker_anchor_neighbor_eq`, `ker_cyclic_substituted_eq`, `det_inv_mul_three_ridgeReflectors`, `exists_ne_zero_ker_three_ridgeReflectors`, `ker_single_cyclic_pair_iff_mem_span` |
| [`AnchorUniqueness.lean`](Papers/arxiv_2506_19076/AnchorUniqueness.lean) | Sec. 2.2(b)–(c) (line 298); Appendix A (lines 562–578) | `linearIndependent_sub_of_distinct_perpBisector_points`, `anchorPatchMatrix_mulVec_injective_of_distinct_ridge_vertices`, `existsUnique_anchorPatch_solution`, `isUnit_transpose_mul_anchorPatchMatrix`, `normalEquations_recover_stackGenerators`, `finrank_ker_anchorPatchMatrix_parallel`, `planar_five_site_anchorPatch_witness` |
| [`CanonicalPatch.lean`](Papers/arxiv_2506_19076/CanonicalPatch.lean) | Sec. 2.1 (lines 281–295); Sec. 4, Table 2 (lines 359, 428–452) | `planarPt`, `canonical13Sites`, `card_canonical13Sites`, `voronoiCell_canonicalAnchor_eq_square`, `voronoiCell_canonicalAnchor_subset_interior_convexHull`, `isVoronoiRidgeAdj_canonicalAnchor_neighbor`, `isVoronoiRidgeAdj_canonicalNeighbor_cyclic` |
| [`RadialScaling.lean`](Papers/arxiv_2506_19076/RadialScaling.lean) | Sec. 4, Table 2 (lines 436–440); Appendix A (lines 510–578) | `radialSite0`, `radialSite1`, `radialSite2`, `radialTriangleSet`, `voronoiCell_radialSite0`, `voronoiCell_radialSite1`, `voronoiCell_radialSite2` |
| [`GlobalReconstruction.lean`](Papers/arxiv_2506_19076/GlobalReconstruction.lean) | Sec. 2.2 (lines 296–298); Sec. 4 (lines 349–357, 423) | `walkReflect`, `walkReflect_eq_target`, `walkReflect_path_independent`, `dist_walkReflect_eq`, `perturbedWalkReflect`, `dist_perturbedWalkReflect_le`, `twoStageReconstruction_exact`, `globalReconstruction_unique`, `bfs_parent_reflection_count_le`, `multiBfsLayerDepth`, `weightedMean_eq_of_forall_eq`, `canonical13Sites_end_to_end_reconstruction` |
