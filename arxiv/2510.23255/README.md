# On the Topology of the Limit Sets of Non-Autonomous Iterated Function Systems (`arXiv:2510.23255v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yuto Nakajima and Takayuki Watanabe, *On the topology of the limit
sets of non-autonomous iterated function systems* (`arXiv:2510.23255v2`).

## Source & Attribution

- **Title**: *On the topology of the limit sets of non-autonomous iterated function systems*
- **Author(s)**: Yuto Nakajima, Takayuki Watanabe
- **Copyright**: Copyright © 2026 Yuto Nakajima, Takayuki Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23255 (`arXiv:2510.23255v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture Overview

### Reusable `PaperLib` Foundations (5 modules)

- `PaperLib/Topology/Connected/HahnMazurkiewicz.lean`: Hahn–Mazurkiewicz theorem proving that
  every nonempty connected locally connected compact metric space is a continuous image of `[0, 1]`
  and hence path-connected and locally path-connected.
- `PaperLib/AlgebraicTopology/SimplicialComplex/OrientedHomology.lean`: oriented simplicial
  chains $C_q(\mathcal{K}; G)$, homology $H_q(\mathcal{K}; G)$, functoriality, and contiguous
  simplicial homotopy invariance.
- `PaperLib/AlgebraicTopology/SimplicialComplex/OrientedCohomology.lean`: oriented simplicial
  cochains $C^q(\mathcal{K}; G)$, cohomology $H^q(\mathcal{K}; G)$, contravariant functoriality,
  edge-path components $\mathrm{Con}(\mathcal{K})$, $H_0(\mathcal{K}; G) \cong
  \bigoplus_{\mathrm{Con}(\mathcal{K})} G$, and the Universal Coefficient Theorem isomorphism
  $H_q(\mathcal{K}; \mathbb{Z}) \simeq_{\mathbb{Z}} H^q(\mathcal{K}; \mathbb{Z})$ when
  $H_{q-1}(\mathcal{K}; \mathbb{Z})$ and $H_q(\mathcal{K}; \mathbb{Z})$ are free over
  $\mathbb{Z}$.
- `PaperLib/AlgebraicTopology/SimplicialComplex/OrientedCechHomology.lean`: open-cover nerves,
  refinement maps up to contiguous simplicial homotopy, directed colimit Čech cohomology
  $\check{H}^q(X; G)$, and cofiltered inverse-limit Čech homology $\check{H}_q(X; G)$.
- `PaperLib/AlgebraicTopology/SimplicialComplex/OrientedRelativeHomology.lean`: disjoint
  direct-sum additivity $H_q(\bigsqcup_u \mathcal{L}_u; G) \cong \bigoplus_u
  H_q(\mathcal{L}_u; G)$, relative oriented chains $C_q(\mathcal{K}, \mathcal{L}; G)$, relative
  homology $H_q(\mathcal{K}, \mathcal{L}; G)$, connecting homomorphism $\partial$, and exactness
  of the homology sequence of a simplicial pair $(\mathcal{K}, \mathcal{L})$ at all three
  positions.

### Paper Modules under `Papers.arxiv_2510_23255` (17 modules)

- `Papers/arxiv_2510_23255.lean`: root umbrella importing all 16 submodules.
- `Papers/arxiv_2510_23255/Basic.lean`: stage words, non-autonomous IFSs (`NonautonomousIFS`),
  coding maps, limit sets $J$ and shifted limit sets $J_j$, Hutchinson decomposition, stage nerves
  $\mathcal{N}_{j,k}$, projections $\phi$, concatenation maps $\xi_u$, subcomplexes
  $\mathcal{M}_{j,k,\ell}$, and the two-generator unit-interval NIFS (`ex:twoGenerator`).
- `Papers/arxiv_2510_23255/PostCriticallyCountable.lean`: post-critically finite, post-critically
  countable, and postunbranched autonomous IFSs, and almost-sure total disconnectedness of random
  sub-IFSs (`th:A`, `res:prelim`).
- `Papers/arxiv_2510_23255/SierpinskiGasket.lean` &
  `Papers/arxiv_2510_23255/SierpinskiDimension.lean`: iterated Sierpiński gasket contractions,
  post-critical finiteness, open set condition, and almost-sure total disconnectedness with
  Hausdorff dimension $\log(3^n - 1) / (n \log 2) \to \log 3 / \log 2$.
- `Papers/arxiv_2510_23255/CechSumi.lean`: Čech–Sumi homology and cohomology groups and canonical
  isomorphisms with Čech homology and cohomology of the limit set (`th:cechsumi`, `rem:CohomCoeff`,
  `res:CechSumi`).
- `Papers/arxiv_2510_23255/Connectedness.lean`: bijection $\mathrm{Con}(J) \simeq \varprojlim_k
  \mathrm{Con}(\mathcal{N}_{0,k})$ (`th:ConToInverselimit`), component diameter bound and total
  disconnectedness (`th:D`, `cor:totDisc`, `res:totDisc`), non-autonomous Hata criterion
  (`cor:Hata`, `res:Hata`), autonomous Hahn–Mazurkiewicz remark (`rem:ConnectedButNotPathConnected`),
  and local connectedness criterion (`loccon1`, `prop:localConn`).
- `Papers/arxiv_2510_23255/TopologistSineCurve.lean` &
  `Papers/arxiv_2510_23255/TopologistSineCurveHomeo.lean`: explicit NIFS whose limit set is
  homeomorphic to the closed topologist's sine curve (`prop:TopSineCurve`), witnessing connectedness
  without path-connectedness or local connectedness.
- `Papers/arxiv_2510_23255/SubcomplexExact.lean`: inductive nerve-component bijection
  (`lem:induction`) and its counterexample, sufficient criteria for connectedness and
  path-connectedness (`cor:SuffConn`, `cor:CompIsPathCon`, `res:PathConn`), $H_1$ surjectivity
  (`lem:H1surj`), direct-sum decomposition of $H_q(\mathcal{M}_{j,k,\ell})$ (`lem:homologyOfMjkl`),
  and long exact sequence of $(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$ (`th:exact`,
  `res:exact`).
- `Papers/arxiv_2510_23255/FractalCubes.lean`: non-autonomous fractal $d$-cubes (`ex:fracSq`,
  `ex:fracSqSimple`, `ex:percolation`), core hyperplanes and core lines (`lem:corePlane`,
  `lem:coreLine`), cube adjacency and connectedness (`def:adjascent`, `th:connectedSq`), and axis
  cuts (`def:cut`, `lem:cut`, `cor:totDiscSq`).
- `Papers/arxiv_2510_23255/PlanarNerveStructure.lean`: planar grid coordinates, no-corner condition
  (`def:corner`), nerve dimension bound and higher-homology vanishing (`lem:H2vanish`), planar UCT
  freeness (`rem:tosionFree`), isolating-pair $H_0$ rank bound, and planar $H_1$ surjectivity
  (`lem:H1surjSquare`).
- `Papers/arxiv_2510_23255/PlanarRankCounting.lean`: cross-stage 1-simplices (`lem:relativeC1`,
  `lem:adjacent`), cross-edge basis of $H_1(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$
  (`lemma:relrativeH1`), rank recurrences (`th:countingRanks`), and exact $2 \times 2$ cross-edge
  count (`lem:2by2Mjkl`).
- `Papers/arxiv_2510_23255/RandomFractalCubes.lean`: uniform codimension-$r$ subset space
  $\mathcal{P}_r(I)$ and infinite product measure (`def:randomSq`), block-renewal Borel–Cantelli
  asymptotics, random fractal $d$-cube phase transition (`th:randomSq`), almost-sure no-corner
  lemma (`lem:nocorner`), and almost-sure $H_0$ rank growth (`th:H0Growth`).
- `Papers/arxiv_2510_23255/PlanarHomologyGrowth.lean`: almost-sure $H_1$ exponential rank lower
  bound (`th:H1growthInf`), $\check{H}_q(J) = 0$ for $q \ge 2$, $\check{H}_0(J) \cong \mathbb{Z}$
  for $r = 1$, $\check{H}_1(J) = 0$ for $n_1 = n_2 = 2, r = 1$, and exact exponential growth rate
  $\log(n_1 n_2 - r)$ for $H_0$ and $H_1$ (`th:randomSqDim2` items 1–2).
- `Papers/arxiv_2510_23255/PlanarPhaseDiagram.lean`: horizontal/vertical line-segment components
  (`th:randomSqDim2` item 3), planar total disconnectedness (`th:randomSqDim2` item 4), Main Result
  G synthesis (`res:ex`), and the zero-vs-infinite dichotomy for
  $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J; \mathbb{Z})$ (Remark `L389–397`).
- `Papers/arxiv_2510_23255/PlanarComplementDuality.lean`: planar complement $\mathbb{R}^2 \setminus
  J$, bounded complement connected components, and almost-sure zero-vs-infinite dichotomy matching
  $\mathrm{rank}_{\mathbb{Z}}\,\check{H}_1(J; \mathbb{Z})$ across all planar parameter regimes
  (Remark `L389–397`).

## Paper-to-Lean Bijection Table

| Paper Item (`arXivVer2.tex`) | Label & Lines | Module | Lean Declaration(s) |
| --- | --- | --- | --- |
| Definition 1.1 (NIFS, coding map, limit set) | `def:NIFS` (`L158–172`) | `Basic.lean` | `NonautonomousIFS`, `NonautonomousIFS.stageMap`, `NonautonomousIFS.codingMap`, `NonautonomousIFS.limitSet` |
| Example 1.2 ($3 \times 3$ unit-square maps) | `ex:fracSqSimple` (`L207–215`) | `FractalCubes.lean` | `fractalSquareSimpleNIFS`, `fractalCubeMap` |
| Main Theorem A | `res:prelim` (`L254–260`) | `PostCriticallyCountable.lean` | `ae_isTotallyDisconnected_limitSet_subIFS`, `ae_isTotallyDisconnected_limitSet_of_iIndepFun` |
| Main Theorem B (Čech–Sumi (co)homology) | `res:CechSumi` (`L280–286`) | `CechSumi.lean` | `NonautonomousIFS.cechSumiHomologyEquivCechHomology`, `NonautonomousIFS.cechSumiCohomologyEquivCechCohomology` |
| Main Theorem C (Total disconnectedness) | `res:totDisc` (`L296–304`) | `Connectedness.lean` | `NonautonomousIFS.isTotallyDisconnected_limitSet_of_tendsto` |
| Main Theorem D (Non-autonomous Hata) | `res:Hata` (`L306–313`) | `Connectedness.lean` | `NonautonomousIFS.isConnected_limitSet_iff_nerveComplex`, `NonautonomousIFS.isConnected_limitSet_iff_overlapChain` |
| Remark 1.3 (Autonomous vs. non-autonomous) | `rem:ConnectedButNotPathConnected` (`L315–317`) | `Connectedness.lean`, `TopologistSineCurveHomeo.lean` | `autonomous_attractor_locallyConnected_and_pathConnected_of_isConnected`, `not_pathConnectedSpace_limitSet_topSineNIFS`, `not_locallyConnectedSpace_limitSet_topSineNIFS` |
| Main Theorem E (Local & path-connectedness) | `res:PathConn` (`L321–326`) | `SubcomplexExact.lean` | `NonautonomousIFS.locallyConnected_and_components_pathConnected`, `NonautonomousIFS.isConnected_limitSet_of_forall_nerve_succ`, `NonautonomousIFS.pathConnected_of_step_overlapChains` |
| Main Theorem F (Subcomplex long exact seq.) | `res:exact` (`L332–341`) | `SubcomplexExact.lean` | `NonautonomousIFS.subcomplexPair_exact_inclusion_quotient`, `NonautonomousIFS.subcomplexPair_exact_quotient_connecting`, `NonautonomousIFS.subcomplexPair_exact_connecting_inclusion` |
| Main Theorem G (Random fractal $d$-cubes & $d=2$) | `res:ex` (`L350–387`) | `RandomFractalCubes.lean`, `PlanarHomologyGrowth.lean`, `PlanarPhaseDiagram.lean` | `randomFractalCube_phase_transition`, `mainResultG_planar_summary`, `ae_subsingleton_cechHomology_one_two_by_two`, `ae_tendsto_log_finrank_orientedHomology_one_div_codimOne`, `ae_components_horizontal_line_segments`, `ae_components_vertical_line_segments` |
| Remark 1.4 (Bounded components of $\mathbb{R}^2 \setminus J$) | unlabelled (`L389–397`) | `PlanarPhaseDiagram.lean`, `PlanarComplementDuality.lean` | `ae_aleph0_le_rank_cechHomology_one`, `ae_subsingleton_cechHomology_one_of_min_le`, `ae_planarComplement_boundedComponents_dichotomy`, `ae_planarComplement_boundedComponents_iff_rank` |
| Example 1.5 (Mandelbrot fractal percolation) | `ex:percolation` (`L442–449`) | `FractalCubes.lean` | `MandelbrotPercolationConfig`, `mandelbrotPercolationSet`, `exists_inhomogeneous_mandelbrotPercolationConfig` |
| Definition 2.1 (Post-critically countable IFS) | `def:pcf` (`L524–532`) | `Basic.lean`, `PostCriticallyCountable.lean` | `NonautonomousIFS.ofAutonomous`, `autonomousPostCriticalSet`, `IsPostCriticallyFinite`, `IsPostCriticallyCountable`, `IsPostCriticallyFinite.isPostCriticallyCountable` |
| Definition 2.2 (Postunbranched IFS) | `def:pub` (`L541–547`) | `PostCriticallyCountable.lean` | `pairwiseCriticalOverlap`, `IsPostunbranched` |
| Lemma 2.3 (Postunbranched $\Rightarrow$ PCC) | `lem:pub` (`L553–556`) | `PostCriticallyCountable.lean` | `IsPostunbranched.isPostCriticallyCountable` |
| Theorem 2.4 (Random PCC sub-IFS total disc.) | `th:A` (`L568–576`) | `PostCriticallyCountable.lean` | `ae_isTotallyDisconnected_limitSet_subIFS`, `ae_totallyDisconnectedSpace_limitSet_subIFS`, `ae_isTotallyDisconnected_limitSet_of_iIndepFun` |
| Example 2.5 (Iterated Sierpiński gasket & $\dim_H$) | unlabelled (`L603–615`) | `SierpinskiGasket.lean`, `SierpinskiDimension.lean` | `sierpinskiGasket`, `isPostCriticallyFinite_gasketTriangleIterMap`, `ae_isTotallyDisconnected_sierpinskiSubLimitSet`, `dimH_sierpinskiGasket`, `ae_isTotallyDisconnected_and_dimH_sierpinskiSubLimitSet`, `tendsto_sierpinskiCodimOneDim_atTop`, `exists_totallyDisconnected_sierpinskiSubLimitSet_dimH_close` |
| Definition 3.1 (Nerve of collection & Čech (co)hom.) | unlabelled (`L631–636`) | `OrientedCechHomology.lean` | `PreAbstractSimplicialComplex.coverNerve`, `CechHomology`, `CechCohomology` |
| Definition 3.2 (Shifted NIFS & shifted limit set $J_j$) | unlabelled (`L649–651`) | `Basic.lean` | `NonautonomousIFS.shift`, `NonautonomousIFS.shiftedLimitSet` |
| Lemma 3.3 (Hutchinson union formula for $J_j$) | `lem:Huchinson` (`L653–657`) | `Basic.lean` | `NonautonomousIFS.shiftedLimitSet_zero`, `NonautonomousIFS.shiftedLimitSet_eq_iUnion`, `NonautonomousIFS.shiftedLimitSet_eq_iUnion_of_lt` |
| Definition 3.4 (Stage nerves $\mathcal{N}_{j,k}$ & $\phi$) | `def:CechSumi` (`L677–696`) | `Basic.lean`, `CechSumi.lean` | `StageWord`, `phiVertex`, `NonautonomousIFS.stagePiece`, `NonautonomousIFS.nerveComplex`, `NonautonomousIFS.nerveProj`, `NonautonomousIFS.CechSumiHomology`, `NonautonomousIFS.CechSumiCohomology` |
| Example 3.5 (Two-generator interval NIFS) | `ex:twoGenerator` (`L698–770`) | `Basic.lean` | `twoGeneratorIFS`, `twoGeneratorIFS_limitSet_eq_univ`, `twoGeneratorIFS_shiftedLimitSet_of_even`, `twoGeneratorIFS_shiftedLimitSet_of_odd`, `faces_twoGeneratorIFS_nerveComplex_zero_one`, `faces_twoGeneratorIFS_nerveComplex_one_two`, `faces_twoGeneratorIFS_nerveComplex_zero_two`, `faces_twoGeneratorIFS_nerveComplex_one_three` |
| Theorem 3.6 (Čech–Sumi homology isomorphism) | `th:cechsumi` (`L776–781`) | `CechSumi.lean` | `NonautonomousIFS.cechSumiHomologyEquivCechHomology`, `NonautonomousIFS.cechSumiHomologyIntEquivCechHomology` |
| Remark 3.7 (Čech–Sumi cohomology & coefficients) | `rem:CohomCoeff` (`L814–821`) | `CechSumi.lean` | `NonautonomousIFS.cechSumiCohomologyEquivCechCohomology` |
| Definition 4.1 (Simplicial connected components) | `def:component` (`L829–838`) | `OrientedCohomology.lean`, `Connectedness.lean` | `PreAbstractSimplicialComplex.EdgePathRel`, `PreAbstractSimplicialComplex.SimplicialComponents`, `PreAbstractSimplicialComplex.IsConnectedComplex`, `NonautonomousIFS.NerveComponents` |
| Lemma 4.2 (Simplicial maps preserve components) | `lem:compIsMapedToComp` (`L850–854`) | `OrientedCohomology.lean` | `SimplicialMap.map_edgePathRel`, `SimplicialMap.componentsMap` |
| Lemma 4.3 (Surjectivity of $\phi$ on simplices) | `lem:simplicialSurjective` (`L863–867`) | `Connectedness.lean` | `NonautonomousIFS.nerveProj_surjective_simplices`, `NonautonomousIFS.nerveProj_surjective` |
| Lemma 4.4 (Surjectivity of $\phi_*$ on components) | `lem:ComponentsSurjective` (`L881–884`) | `Connectedness.lean` | `NonautonomousIFS.nerveComponentsProj`, `NonautonomousIFS.nerveComponentsProj_surjective` |
| Definition 4.5 ($\mathrm{Con}(Y)$ and $\mathrm{pCon}(Y)$) | `def:componentTop` (`L894–897`) | `Connectedness.lean` | `TopologicalComponents`, `PathConnectedComponents` |
| Theorem 4.6 ($\mathrm{Con}(J) \simeq \varprojlim_k \mathrm{Con}(\mathcal{N}_{0,k})$) | `th:ConToInverselimit` (`L903–908`) | `Connectedness.lean` | `NonautonomousIFS.connectedComponentsEquivNerveInverseLimit`, `NonautonomousIFS.component_subset_nerveComponentPiece`, `NonautonomousIFS.componentCarrier_eq_iInter_nerveComponentPiece` |
| Theorem 4.7 (Component diameter bound) | `th:D` (`L964–968`) | `Connectedness.lean` | `NonautonomousIFS.diam_componentCarrier_le`, `NonautonomousIFS.diam_component_eq_zero_of_tendsto` |
| Corollary 4.8 (Total disconnectedness criterion) | `cor:totDisc` (`L981–983`) | `Connectedness.lean` | `NonautonomousIFS.isTotallyDisconnected_limitSet_of_tendsto` |
| Corollary 4.9 (Hata-type connectedness iff) | `cor:Hata` (`L987–995`) | `Connectedness.lean` | `NonautonomousIFS.isConnected_limitSet_iff_nerveComplex`, `NonautonomousIFS.isConnected_limitSet_iff_overlapChain` |
| Proposition 4.10 (Topologist's sine curve NIFS) | `prop:TopSineCurve` (`L1000–1002`) | `TopologistSineCurve.lean`, `TopologistSineCurveHomeo.lean` | `topSineNIFS`, `limitSet_topSineNIFS_eq`, `limitSet_topSineNIFS_homeomorph_warsawClosedPart`, `exists_nonautonomousIFS_limitSet_homeomorph_warsawClosedPart`, `not_isConnectedComplex_nerveComplex_topSineNIFS`, `not_injective_topSineStageZeroMap` |
| Lemma 4.11 (Neighborhood basis $\{J_{k,x}\}_{k>0}$) | `loccon1` (`L1266–1269`) | `Connectedness.lean` | `NonautonomousIFS.starPiece`, `NonautonomousIFS.relStarPiece`, `NonautonomousIFS.hasBasis_nhds_relStarPiece` |
| Proposition 4.12 (Infinitely many $J_k$ conn. $\Rightarrow$ loc. conn.) | `prop:localConn` (`L1278–1282`) | `Connectedness.lean` | `NonautonomousIFS.locallyConnectedSpace_limitSet_of_frequently_connected`, `NonautonomousIFS.locallyConnectedSpace_limitSet_of_infinite_connected` |
| Definition 5.1 (Concatenation map $\xi_u$) | `def:xi` (`L1306–1311`) | `Basic.lean` | `xiVertex` |
| Lemma 5.2 ($\xi_u$ injective & simplicial) | `lem:xiSimplicial` (`L1313–1318`) | `Basic.lean` | `xiVertex_injective`, `NonautonomousIFS.xiSimplicialMap`, `NonautonomousIFS.xiImageSubcomplex_le`, `NonautonomousIFS.xiVertex_injective_and_map_le_of_lt` |
| Lemma 5.3 ($\mathcal{N}_{k,k+1}$ conn. $\Rightarrow$ $\phi_*$ bij. & counterex.) | `lem:induction` (`L1324–1352`) | `SubcomplexExact.lean` | `NonautonomousIFS.nerveComponentsProj_bijective_of_isConnectedComplex`, `twoGeneratorIFS_converse_counterexample_lemma_induction` |
| Corollary 5.4 ($\forall k \ge 0,\ \mathcal{N}_{k,k+1}$ conn. $\Rightarrow$ $J$ conn.) | `cor:SuffConn` (`L1354–1357`) | `SubcomplexExact.lean` | `NonautonomousIFS.isConnected_limitSet_of_forall_nerve_succ`, `NonautonomousIFS.connectedComponentsEquivFirstNerve` |
| Corollary 5.5 ($\forall k > 0,\ \mathcal{N}_{k,k+1}$ conn. $\Rightarrow$ components path-conn.) | `cor:CompIsPathCon` (`L1367–1370`) | `SubcomplexExact.lean` | `NonautonomousIFS.locallyConnected_and_components_pathConnected`, `NonautonomousIFS.pathConnectedComponentsEquivConnectedComponents` |
| Lemma 5.6 ($\mathcal{N}_{k,k+1}$ conn. $\Rightarrow$ $\phi_*$ surj. on $H_1$) | `lem:H1surj` (`L1382–1385`) | `SubcomplexExact.lean` | `NonautonomousIFS.nerveProj_orientedHomology_one_surjective`, `NonautonomousIFS.nerveProj_orientedHomology_one_int_surjective` |
| Definition 5.7 ($(j, k, \ell)$-subcomplex $\mathcal{M}_{j,k,\ell}$) | `def:subcomplex` (`L1417–1420`) | `Basic.lean` | `NonautonomousIFS.subcomplexMjkl` |
| Lemma 5.8 ($H_q(\mathcal{M}_{j,k,\ell}) \cong \bigoplus_u H_q(\mathcal{N}_{k,\ell})$) | `lem:homologyOfMjkl` (`L1422–1427`) | `SubcomplexExact.lean` | `NonautonomousIFS.subcomplexMjklHomologyEquiv`, `NonautonomousIFS.finrank_subcomplexMjkl_orientedHomology` |
| Theorem 5.9 (Long exact sequence of $(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$) | `th:exact` (`L1437–1451`) | `SubcomplexExact.lean` | `NonautonomousIFS.SubcomplexRelHomology`, `NonautonomousIFS.subcomplexInclusionHomologyMap`, `NonautonomousIFS.subcomplexQuotientHomologyMap`, `NonautonomousIFS.subcomplexConnectingHomologyMap`, `NonautonomousIFS.subcomplexPair_exact_inclusion_quotient`, `NonautonomousIFS.subcomplexPair_exact_quotient_connecting`, `NonautonomousIFS.subcomplexPair_exact_connecting_inclusion` |
| Definition 6.1 (Non-autonomous fractal $d$-cubes) | `ex:fracSq` (`L1464–1474`) | `FractalCubes.lean` | `UnitCube`, `CubeIndex`, `fractalCubeMap`, `fractalCubeNIFS`, `fractalCubeLimitSet` |
| Lemma 6.2 (Core $(d-1)$-hyperplane in $J$) | `lem:corePlane` (`L1487–1495`) | `FractalCubes.lean` | `exists_coreHyperplane_subset_fractalCubeLimitSet` |
| Lemma 6.3 (Core spanning line segment in $J$) | `lem:coreLine` (`L1522–1529`) | `FractalCubes.lean` | `exists_coreLine_subset_fractalCubeLimitSet` |
| Definition 6.4 (Adjacency of cube words) | `def:adjascent` (`L1550–1553`) | `FractalCubes.lean` | `CubeAdjacent`, `StageWordCubeAdjacent`, `stageWordCubeAdjacent_iff_wordCoordIndex` |
| Theorem 6.5 ($\#(I \setminus I^{(j)}) < d \Rightarrow J$ conn. & loc. conn.) | `th:connectedSq` (`L1567–1570`) | `FractalCubes.lean` | `cubeAdjacent_connected_of_compl_ncard_lt`, `isConnectedComplex_nerveComplex_succ_fractalCubeNIFS`, `isConnected_locallyConnected_isPathConnected_fractalCubeLimitSet` |
| Definition 6.6 (Cut normal to $x_k$-axis) | `def:cut` (`L1611–1616`) | `FractalCubes.lean` | `HasAxisCut` |
| Lemma 6.7 (Axis cut contracts $\mathrm{diam}\,\pi_k(C)$) | `lem:cut` (`L1618–1622`) | `FractalCubes.lean` | `diam_coordProj_le_of_hasAxisCut`, `diam_coordProj_componentCarrier_le_of_hasAxisCut` |
| Corollary 6.8 (Infinitely many cuts $\Rightarrow$ $J$ totally disc.) | `cor:totDiscSq` (`L1641–1644`) | `FractalCubes.lean` | `diam_coordProj_componentCarrier_eq_zero_of_infinite_axisCut`, `isTotallyDisconnected_fractalCubeLimitSet_of_infinite_axisCut` |
| Definition 6.9 ($\mathcal{P}_r(I)$ & uniform distribution) | `def:randomSq` (`L1654–1657`) | `RandomFractalCubes.lean` | `CodimRSubsets`, `codimRUniformMeasure`, `codimRProductMeasure`, `randomFractalCubeNIFS`, `randomFractalCubeLimitSet` |
| Theorem 6.10 (Random fractal $d$-cube phase theorem) | `th:randomSq` (`L1661–1672`) | `RandomFractalCubes.lean` | `randomFractalCube_isConnected_locallyConnected_of_lt`, `randomFractalCube_exists_coreLine_of_lt_prod`, `ae_diam_coordProj_eq_zero_of_ge_prod`, `ae_isTotallyDisconnected_randomFractalCubeLimitSet`, `randomFractalCube_phase_transition` |
| Definition 6.11 (Planar no-corner condition) | `def:corner` (`L1772–1776`) | `PlanarNerveStructure.lean` | `isCornerUnitSquare`, `unitSquareCorners`, `SatisfiesNoCorner` |
| Lemma 6.12 (Almost-sure no-corner condition) | `lem:nocorner` (`L1778–1782`) | `RandomFractalCubes.lean` | `ae_satisfiesNoCorner` |
| Theorem 6.13 (Planar $H_0$ exponential rank growth) | `th:H0Growth` (`L1795–1807`) | `PlanarNerveStructure.lean`, `RandomFractalCubes.lean` | `finrank_orientedHomology_zero_ge_of_isolatingPair`, `ae_tendsto_log_finrank_orientedHomology_zero_div` |
| Lemma 6.14 (No $q$-simplices in $\mathcal{N}_{j,k}$ for $q \ge 2$) | `lem:H2vanish` (`L1949–1952`) | `PlanarNerveStructure.lean` | `card_le_two_of_mem_nerveComplex_of_noCorner`, `not_mem_nerveComplex_of_two_le_of_noCorner`, `subsingleton_orientedHomology_nerveComplex_of_noCorner` |
| Lemma 6.15 (Planar $H_1$ surjectivity for $r < \min(n_1,n_2)$) | `lem:H1surjSquare` (`L1966–1970`) | `PlanarNerveStructure.lean` | `nerveProj_orientedHomology_one_surjective_of_noCorner` |
| Theorem 6.16 ($\liminf \frac{1}{k}\log\mathrm{rank}\,H_1 \ge \log(n_1n_2-r)$) | `th:H1growthInf` (`L2011–2017`) | `PlanarHomologyGrowth.lean` | `one_le_finrank_nerveComplex_one_of_twoByTwoBlock`, `ae_exists_tau_le_finrank_orientedHomology_one`, `ae_liminf_log_finrank_orientedHomology_one_div_ge` |
| Lemma 6.17 (Adjacent prefix pair in $\mathcal{N}_{j,k}$) | `lem:relativeC1` (`L2113–2119`) | `PlanarRankCounting.lean` | `pair_mem_nerveComplex_of_xiVertex_mem` |
| Lemma 6.18 (Unique cross-stage 1-simplex suffix) | `lem:adjacent` (`L2132–2139`) | `PlanarRankCounting.lean` | `cubeAdjacent_and_unique_suffix_of_nerveComplex_of_noCorner` |
| Lemma 6.19 (Free basis of $H_1(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$) | `lemma:relrativeH1` (`L2159–2166`) | `PlanarRankCounting.lean` | `RelativeCrossEdgeSet`, `relHomologyOneEquivCrossEdges_of_noCorner`, `finrank_subcomplexRelHomology_one_of_noCorner` |
| Theorem 6.20 (Counting ranks of $H_0$ and $H_1$) | `th:countingRanks` (`L2200–2223`) | `PlanarRankCounting.lean` | `finrank_nerveComplex_one_sub_zero_recurrence`, `finrank_nerveComplex_zero_ell_diff_ge`, `natCard_relativeCrossEdgeSet_le` |
| Lemma 6.21 ($2 \times 2$, $r = 1$ cross-edge count $= 2$) | `lem:2by2Mjkl` (`L2269–2276`) | `PlanarRankCounting.lean` | `natCard_relativeCrossEdgeSet_two_by_two_codimOne` |
| Theorem 6.22 (Planar homology & component phase diagram) | `th:randomSqDim2` (`L2316–2336`) | `PlanarHomologyGrowth.lean`, `PlanarPhaseDiagram.lean` | `ae_subsingleton_cechHomology_ge_two`, `randomFractalCubeCechHomologyZeroEquivInt`, `ae_subsingleton_cechHomology_one_two_by_two`, `ae_tendsto_log_finrank_orientedHomology_one_div`, `ae_tendsto_log_finrank_orientedHomology_one_div_codimOne`, `ae_tendsto_log_finrank_orientedHomology_zero_and_one_div`, `ae_components_horizontal_line_segments`, `ae_components_vertical_line_segments`, `ae_isTotallyDisconnected_planar_of_ge_max` |
| Remark 6.23 (Torsion-freeness & UCT $H_q \cong H^q$) | `rem:tosionFree` (`L2449–2455`) | `PlanarNerveStructure.lean`, `PlanarPhaseDiagram.lean` | `moduleFree_nerveComplex_orientedHomology_of_noCorner`, `nerveComplex_orientedHomologyEquivCohomology_of_noCorner`, `ae_planar_nerveComplex_free_and_equiv_cohomology` |

## Formalization Notes

All main theorems, propositions, lemmas, corollaries, remarks, and examples of Yuto Nakajima and
Takayuki Watanabe, *On the topology of the limit sets of non-autonomous iterated function systems*
(`arXiv:2510.23255v2`), hold mathematically and are formalized in `Papers.arxiv_2510_23255` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

During formalization, we noted one minor proof-step clarification in `arXivVer2.tex`:

1. **Surjectivity step in the proof of Theorem 4.6 (`\label{th:ConToInverselimit}`, `L948–958`)**:
   Given an inverse-system thread $(\mathcal{K}_k)_{k > 0} \in \varprojlim_k \mathrm{Con}(\mathcal{N}_{0,k})$
   satisfying $\phi_*(\mathcal{K}_{k+1}) = \mathcal{K}_k$, lines `L949–950` state: *"Take
   $v_1 \in V(\mathcal{K}_1)$. Then, by Lemma 4.3 (`\ref{lem:simplicialSurjective}`), there exists
   $v_{k+1} \in V(\mathcal{K}_{k+1})$ such that $\phi(v_{k+1}) = v_k$ for every $k > 0$."*
   Because $\phi_*(\mathcal{K}_{k+1}) = \mathcal{K}_k$ is an equality of connected components rather
   than surjectivity of the vertex restriction $V(\mathcal{K}_{k+1}) \to V(\mathcal{K}_k)$, an
   arbitrary vertex $v_k \in V(\mathcal{K}_k)$ need not lift to a vertex inside the chosen component
   $V(\mathcal{K}_{k+1})$ (Lemma 4.3 only provides a preimage in $V(\mathcal{N}_{0,k+1})$). Instead,
   the closed nonempty stage unions $F_k := \bigcup_{v \in V(\mathcal{K}_k)} f_v(J_k)$ satisfy
   $F_{k+1} \subseteq F_k$ because $\phi(V(\mathcal{K}_{k+1})) \subseteq V(\mathcal{K}_k)$ and
   $f_{\tilde{v}}(J_{k+1}) \subseteq f_{\phi(\tilde{v})}(J_k)$, so Cantor's intersection theorem on
   the compact metric space $X$ yields a point $x \in \bigcap_{k > 0} F_k \subseteq J$ whose
   connected component $C \in \mathrm{Con}(J)$ maps to $(\mathcal{K}_k)_{k > 0}$ (using the metric
   separation of distinct pieces from lines `L935–945`). Theorem 4.6 itself holds verbatim and is
   proved via this compact-intersection argument in
   `NonautonomousIFS.connectedComponentsEquivNerveInverseLimit` (`Connectedness.lean`).
