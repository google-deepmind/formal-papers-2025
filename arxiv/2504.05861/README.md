# Sparse Bounded Hop-Spanners for Geometric Intersection Graphs (`arXiv:2504.05861v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Sujoy Bhore, Timothy M. Chan, Zhengcheng Huang, Shakhar
Smorodinsky, and Csaba D. Tóth, *"Sparse Bounded Hop-Spanners for Geometric Intersection Graphs"*
(`arXiv:2504.05861v1`). Every compiled theorem, lemma, corollary, and observation in `main.tex`
(all 26 core items) is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_05861`, exported via
`Papers.arxiv_2504_05861.Umbrella` (`Papers/arxiv_2504_05861/Umbrella.lean`).

## Source & Attribution

- **Title**: *Sparse Bounded Hop-Spanners for Geometric Intersection Graphs*
- **Author(s)**: Sujoy Bhore, Timothy M. Chan, Zhengcheng Huang, Shakhar Smorodinsky, Csaba D. Tóth
- **Copyright**: Copyright © 2025 Sujoy Bhore, Timothy M. Chan, Zhengcheng Huang, Shakhar Smorodinsky, Csaba D. Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05861v1 (`arXiv:2504.05861v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited background results used by the paper are established unconditionally on `Mathlib`,
`TauCeti`, `Cslib`, `CslibFrontier`, and `PaperLib`:

- Althöfer's spanner theorem builds directly on `PaperLib.Combinatorics.SimpleGraph.Spanner.{Basic,Multiplicative}`.
- Halfspace VC-dimension and $\varepsilon$-net bounds build on `Cslib.MachineLearning.PACLearning.VCDimension` and `CslibFrontier.MachineLearning.PACLearning.{DoubleSample,EpsilonNet,GrowthFunction}`.
- Semi-algebraic quantifier elimination, cylindrical algebraic decomposition, and Milnor–Thom smooth-stratum machinery build on `TauCeti.Geometry.RealAlgebraic.{Semialgebraic,CAD,Stack}`, `TauCeti.Analysis.Calculus.Sard.OutermostStratum`, and `TauCeti.RingTheory.KrullDimension.FiniteType`.
- Ky Fan's lemma, Borsuk–Ulam, polynomial ham-sandwich, Guth–Katz, Fox–Pach–Sheffer–Suk–Zahl, Solymosi–Tao, Matoušek's shallow-cutting lemma, Chan's shifted-quadtree reduction, and the Elekes / Faure $K_{2,2}$-free lower-bound constructions are proved directly inside this package.

## Claim-by-Claim Coverage (`main.tex`, `arXiv:2504.05861v1`)

All 26 compiled theorems, lemmas, corollaries, and observations in `main.tex` (using the compiled
section-numbered `[theorem]` counter):

| Source item (`main.tex` lines) | Label | Lean declaration(s) (`Papers.arxiv_2504_05861.*`) | Module |
| :--- | :--- | :--- | :--- |
| Theorem 1.1 (`L168–170`) | `thm:althofer` | `thm_althofer` | `Elementary` |
| Lemma 2.1 (`L348–357`) | `lem:easy:3hop` | `lem_easy_3hop` | `Elementary` |
| Corollary 2.2 (`L361–366`) | `cor:easy:3hop` | `cor_easy_3hop` | `Elementary` |
| Theorem 2.3 (`L376–381`) | `thm:GK15` | `thm_GK15` | `BorsukUlam` |
| Theorem 2.4 (`L383–387`) | `thm:Fox17` | `thm_Fox17` | `BorsukUlam` |
| Corollary 2.5 (`L388–395`) | `cor:polypartition` | `cor_polypartition`, `cor_polypartition_open_cap` | `PolyPartitionConnected` |
| Theorem 2.7 (`L401–456`) | `thm:3hop` | `thm_3hop`, `exists_threeHopSpanner_semialg_asym` | `SemiAlgebraic3Hop` |
| Corollary 2.8 (`L460–479`) | `cor:3hop:simplices` | `cor_3hop_polyhedra_sharp`, `cor_3hop_polyhedra`, `cor_3hop_simplices`, `cor_3hop_polyhedra_d3`, `cor_3hop_simplices_d3` | `SimplexEncoding`, `SimplexEncoding3D` |
| Theorem 2.11 (`L508–559`) | `thm:3hop:halfspace` | `thm_3hop_halfspace` | `HalfspaceSpanners` |
| Corollary 2.12 (`L564–576`) | `cor:3hop:ball` | `cor_3hop_ball`, `cor_3hop_ball_d3`, `cor_3hop_ball_d45` | `HalfspaceSpanners2Hop` |
| Lemma 3.1 (`L591–600`) | `lem:easy:2hop` | `lem_easy_2hop` | `Elementary` |
| Corollary 3.2 (`L606–608`) | `cor:easy:2hop` | `cor_easy_2hop` | `Elementary` |
| Theorem 3.3 (`L616–629`) | `thm:2hop` | `thm_2hop`, `exists_twoHopSpanner_semialg_asym` | `SemiAlgebraic2Hop` |
| Theorem 3.4 (`L632–639`) | `thm:2hop:halfspace` | `thm_2hop_halfspace` | `HalfspaceSpanners2Hop` |
| Theorem 3.5 (`L659–695`) | `thm:2hop:fat:general` | `thm_2hop_fat_general`, `fat_objects_twoHopSpanner_of_superlinear`, `fat_objects_twoHopSpanner_of_polylog` | `FatObjects` |
| Theorem 3.6 (`L702–712`) | `thm:2hop:fat` | `thm_2hop_fat` | `SemiAlgebraic2Hop` |
| Corollary 3.7 (`L715–722`) | *(unlabeled)* | `cor_2hop_fat_polyhedra_sharp`, `cor_2hop_fat_polyhedra`, `cor_2hop_fat_simplices`, `cor_2hop_fat_polyhedra_d3`, `cor_2hop_fat_simplices_d3` | `SemiAlgebraic2Hop` |
| Theorem 3.8 (`L725–733`) | `thm:2hop:fat:halfspace` | `thm_2hop_fat_halfspace` | `HalfspaceSpanners2Hop` |
| Corollary 3.9 (`L736–743`) | `cor:2hop:ball` | `cor_2hop_ball`, `cor_2hop_ball_d3`, `cor_2hop_ball_d45` | `HalfspaceSpanners2Hop` |
| Theorem 3.10 (`L748–764`) | `thm:2hop:fatbox` | `thm_2hop_fatbox` | `FatObjects` |
| Theorem 4.1 (`L773–807`) | *(unlabeled)* | `thm_3hop_boxes` | `AxisAlignedBoxes` |
| Observation 5.1 (`L817–823`) | `obs:lb:3hop` | `obs_lb_3hop` | `Elementary` |
| Lemma 5.2 (`L832–842`) | `lem:lb:2hop` | `lem_lb_2hop` | `Elementary` |
| Lemma 5.3 (`L846–913`) | `lem:K22` | `lem_K22_a`, `lem_K22_b`, `lem_K22_c_tetrahedra`, `lem_K22_c_cubes`, `lem_K22_d`, `lem_K22_e`, `lem_K22_f`, `lem_K22_g`, `lem_K22_h` | `LowerBoundsLines`, `LowerBoundsCongruent`, `LowerBoundsHalfspaces`, `LowerBoundsFaure`, `LowerBoundsBoxes` |
| Theorem 5.4 (`L917–938`) | `thm:lb` | `thm_lb_i`, `thm_lb_ii_tetrahedra`, `thm_lb_ii_cubes`, `thm_lb_iii`, `thm_lb_iv`, `thm_lb_v` | `LowerBoundsBoxes` |
| Theorem 5.6 (`L948–954`) | `thm:bipartite-boundedVC-LB` | `thm_bipartite_boundedVC_LB` | `LowerBoundsLines` |

*(The remaining 5 numbered environments in `main.tex` are narrative remarks: Remarks 2.6, 2.9,
2.10, 5.5, and 5.7 at lines 396, 481, 495, 941, and 956.)*

## Module Guide

- **`Papers/arxiv_2504_05861/Umbrella.lean`** (`Papers.arxiv_2504_05861.Umbrella`): Public re-export umbrella plus unconditional non-degenerate
  witnesses for all custom geometric carriers and graph predicates.
- **`Defs.lean`**: Core definitions (`IsHopSpanner`, `intersectionGraph`, `bipartiteGraph`,
  `bipartiteWithClique`, `HasBoundedDescriptionComplexity`, `Halfspace`, `AxisAlignedBox`,
  `IsAxisAlignedHypercube`, `EuclideanBall`, `geomSimplex`, `IsFatFamily`, `graphVCDim`).
- **`Elementary.lean`**: Althöfer's greedy girth spanner (`thm_althofer`), basic 2-hop and 3-hop
  spanners (`lem_easy_3hop`, `cor_easy_3hop`, `lem_easy_2hop`, `cor_easy_2hop`), and $K_{2,2}$-free
  lower-bound reductions (`obs_lb_3hop`, `lem_lb_2hop`).
- **`KyFanAlternating.lean`**, **`KyFanTriangulation.lean`**, **`BorsukUlam.lean`**: Tucker–Ky Fan
  combinatorial lemma on the octahedral grid, Borsuk–Ulam theorem on $S^n$, polynomial ham-sandwich
  bisection, Guth–Katz (`thm_GK15`), and Fox et al. (`thm_Fox17`).
- **`MilnorThom.lean`**, **`SolymosiTao.lean`**, **`PolyPartitionCells.lean`**: Milnor–Thom bound
  on connected components of $\mathbb{R}^D \setminus Z(f)$, Solymosi–Tao polynomial and
  semi-algebraic crossing bounds, and Schwartz–Zippel + Hall discrete semi-algebraic partitioning.
- **`CADFiberPartition.lean`**, **`OpenBallPartition.lean`**, **`PolyPartitionCaseI.lean`**,
  **`PolyPartitionCaseII.lean`**, **`PolyPartitionConnected.lean`**: Parameterized cylindrical
  algebraic decomposition fibers (`TauCeti.IsCAD`), compactness/Lipschitz sphere lemma, open-ball
  perturbed polynomial partitioning, and the inductive proof of **Corollary 2.5**
  (`cor_polypartition`) on connected cells.
- **`SemiAlgebraic3Hop.lean`**, **`SimplexEncoding.lean`**, **`Simplex3DGeom.lean`**,
  **`SimplexEncoding3D.lean`**: Divide-and-conquer 3-hop spanners for semi-algebraic bipartite
  graphs (`thm_3hop`), Tarski–Seidenberg quantifier-elimination simplex/polyhedron encodings in
  general dimension $d$ (`cor_3hop_simplices`), and the sharp 4D Plücker-line-pair encoding in
  $\mathbb{R}^3$ (`cor_3hop_simplices_d3`, achieving $O^*(n^{10/7})$).
- **`HalfspaceVC.lean`**, **`ShallowVertices.lean`**, **`HalfspacePerturb.lean`**,
  **`ShallowCutting.lean`**, **`HalfspaceSpanners.lean`**, **`HalfspaceSpanners2Hop.lean`**:
  Halfspace $\varepsilon$-nets, Clarkson–Shor shallow vertices, symbolic general-position
  perturbation, Matoušek's shallow-cutting lemma, 3-hop and 2-hop halfspace spanners
  (`thm_3hop_halfspace`, `thm_2hop_halfspace`, `thm_2hop_fat_halfspace`), and ball lifting
  corollaries (`cor_3hop_ball`, `cor_2hop_ball`, including $d = 3$ and $d \in \{4, 5\}$).
- **`FatObjectsQuadtree.lean`**, **`FatObjects.lean`**, **`SemiAlgebraic2Hop.lean`**: Chan's
  shifted-quadtree reduction for $c$-fat families (`thm_2hop_fat_general`), 2-hop spanners for
  fat axis-aligned boxes (`thm_2hop_fatbox`), semi-algebraic 2-hop spanners (`thm_2hop`), fat
  semi-algebraic intersection graphs (`thm_2hop_fat`), and fat simplex/polyhedron corollaries
  (including $O^*(n^{10/7})$ in $\mathbb{R}^3$).
- **`AxisAlignedBoxes1D.lean`**, **`AxisAlignedBoxes.lean`**: Linear-size 1D interval 3-hop
  spanners and the $d$-dimensional slab recursion for axis-aligned boxes (`thm_3hop_boxes`).
- **`LowerBoundsLines.lean`**, **`LowerBoundsHalfspaces.lean`**, **`LowerBoundsCongruent.lean`**,
  **`LowerBoundsFaure.lean`**, **`LowerBoundsBoxes.lean`**: Elekes point-line grids, point-slab
  and halfspace lifting, congruent regular tetrahedra and rotated cubes in $\mathbb{R}^3$,
  $d$-dimensional Faure low-discrepancy box grids, and all lower bounds in Lemma 5.3, Theorem 5.4,
  and Theorem 5.6 (`thm_bipartite_boundedVC_LB`).
