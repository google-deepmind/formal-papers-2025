# Topological Persistence of Configuration Spaces and Independence Complexes for Digraphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shiquan Ren, *Topological persistence of configuration spaces and
independence complexes for digraphs* (`arXiv:2504.15126`, staged revision `2025-09-05`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra axioms or megatheorems.

## Source & Attribution

- **Title**: *Topological persistence of configuration spaces and independence complexes for digraphs*
- **Author(s)**: Shiquan Ren
- **Copyright**: Copyright © 2025 Shiquan Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15126 (`arXiv:2504.15126v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Fidelity

Every compiled definition, lemma, proposition, theorem, corollary, and concrete example of Sections
1–5 of `independence_complex_for_digraphs_2025may.tex` (lines
1–3732) is formalized on canonical shared carriers (`Digraph`, `SimpleGraph`,
`AbstractSimplicialComplex`, `Geometry.SimplicialComplex`, `ChainComplex (ModuleCat R) ℤ`,
`SimpleGraph.strongProd`, `SimpleGraph.strongPow`, `SimpleGraph.shannonCapacity`, and GLMY path
homology / embedded homology) inside `namespace Papers.arxiv_2504_15126`, exported via
`Papers/arxiv-2504.15126.lean`, under standard Lean axioms.

During formalization, seven mathematically substantive discrepancies were identified in the
compiled preprint (affecting the triangle inequality for $d_{\vec G}$, metric isometry of
underlying-graph configuration inclusions, global injectivity/monomorphicity for non-injective
strong totally geodesic immersions, the converse direction of Proposition 3.23 and contravariance
in Corollary 3.24, the sign of path reversal and ambient complex $\mathcal{R}_*(V)$ vs.
$\mathcal{A}_*(\vec G)$ in Section 4.3 plus Examples 3.9(2) and 4.4–4.6, the strong-product
symmetric distance formula on asymmetric digraphs in Section 5.1, and the upper-constrained
Shannon capacity inequalities / digraph monotonicity in Propositions 5.8(2), 5.9(2), and 5.10(1)).
Each discrepancy is proved via explicit compiling counterexamples under standard Lean axioms and
paired with its sharp corrected theorem; all details, exact source line citations, counterexample
declarations, and repairs are documented in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv-2504.15126/`)

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2504.15126.lean` | Umbrella export | Re-exports all 10 submodules below |
| `DigraphDistance.lean` | Section 2 (Defs 1–6; Lemmas 2.1, 2.3–2.4; Ex 2.2; Props 2.5–2.7) | `symmEdist`, `DigraphMorphism`, `GraphMorphism`, `DigraphAut`, `IsStrongTotallyGeodesicImmersion`, `IsStrongTotallyGeodesicEmbedding`, `IsDirectedGeodesicImmersion`, `digraphHalfDiam`, `IsDigraphPathConnected`, `digraphTupleEdist`, `graphTupleEdist` |
| `DigraphExamples.lean` | Section 2 (Exs 2.8–2.9) & Section 3.1 semimetric counterexamples | `lineDigraph`, `cyclicDigraph`, `zigzagDigraph`, `segmentDigraph`, `lineToCyclicMorphism`, `zigzagToSegmentMorphism`, `symmEdist_zigzagDigraph_not_triangle`, `symmEdist_diamondCycleFinFour_not_triangle` |
| `ConfigurationSpaces.lean` | Section 3.1 (Lemmas 3.1, 3.5; Cors 3.2–3.3, 3.6) | `digraphConfSpace`, `graphConfSpace`, `digraphUnorderedConfSpace`, `graphUnorderedConfSpace`, free isometric `Σ_k`-actions, double-filtrations, quotient coverings |
| `ConfigurationIndep.lean` | Section 3.1 (Defs 7–8; Cors 3.4, 3.7–3.8; Exs 3.9–3.10) | `digraphConstraintIndepComplex`, `graphConstraintIndepComplex`, automorphism actions, line/zigzag/cyclic computations |
| `ConfigurationPersistence.lean` | Sections 3.2–3.3 (Props 3.11, 3.13, 3.15, 3.19; Cors 3.12, 3.14, 3.16–3.18, 3.20–3.22) & Thms 1.1–1.2, Rem 1.3 | `mainIntro1`, `underlyingGraphIndepHomology_persistence_spec`, `mainIntro2`, `mainIntro2_graph`, `zigzagDigraph_confIncl_not_isometry`, `lineToCyclicMorphism_six_confMapImmersion_counterexamples` |
| `GeodesicRegular.lean` | Section 3.4 (Prop 3.23; Cors 3.24–3.26) | `IsConstraintAffinelyKRegular`, `IsGeometricRealization`, `forall_isConstraintAffinelyKRegular_digraph_iff`, `exists_isGeometricRealization_of_union_affineIndependent`, `directedThreeStarFinFour_underlyingGraph_counterexamples` |
| `PathConfiguration.lean` | Section 4.1 (Defs 9–11; Lemma 4.1; Cors 4.2–4.3, 4.8, 4.10; Exs 4.4–4.6; Props 4.7, 4.9) | `IsIndepElemPath`, `digraphPathConfSpace`, `digraphPathIndepSet`, `digraphPathIndepAut`, `latticeDigraph`, `underlyingGraphPathConf_persistence_spec`, `pathConfMapImmersion_spec`, `pathConfMapEmbedding_spec` |
| `PathPersistence.lean` | Sections 4.2–4.3 (Lemmas 4.11, 4.13–4.14; Props 4.15, 4.18; Cors 4.12, 4.16–4.17, 4.19) & Thms 1.4–1.5, Rem 1.6 | `embeddedHomology_ambient_independence_spec`, `embeddedHomology_equivariance_spec`, `digraphPathSubmodule`, `mainIntro3`, `pathHomology_automorphism_actions_spec`, `mainIntro4`, `mainIntro4_graph`, `lineToCyclicMorphism_six_pathChainMap_not_mono` |
| `StrongProducts.lean` | Section 5.1 (Lemmas 5.1, 5.3, 5.6; Cors 5.2, 5.4–5.5, 5.7) | `toSimpleGraphInclusive_strongProd_le`, `edist_digraphStrongProd`, `symmEdist_strongProd`, `mem_digraphConstraintIndepComplex_strongPow_iff`, `DigraphMorphism.strongProd`, `DigraphMorphism.strongPow`, `cyclicDigraphThreeToTop_strongPow_not_immersion` |
| `ShannonCapacity.lean` | Section 5.2 (Props 5.8–5.10) | `digraphConstraintIndepNum`, `graphConstraintIndepNum`, `digraphPersistentShannonCapacity`, `graphPersistentShannonCapacity`, `tendsto_digraphConstraintIndepNum_strongPow_rpow`, `strongPow_underlying_indep_persistence_top`, `persistentShannonCapacity_top_bounds`, `persistentShannonCapacity_eq_of_isSymmetric`, `digraphPersistentShannonCapacity_le_of_directedImmersion`, `cyclicDigraph_three_shannonCapacity_counterexample` |

### Shared Reusable Library Modules (`PaperLib/`)

Three paper-independent library modules were added to `PaperLib/` in support of this formalization:

- `PaperLib/Combinatorics/Digraph/StrongProduct.lean`: binary strong products `Digraph.strongProd`, `p`-fold strong powers `Digraph.strongPow`, inclusive underlying-graph comparison with `SimpleGraph.strongProd`/`strongPow`, and exact $\ell_\infty$ directed extended distance formulas.
- `PaperLib/Algebra/Homology/EmbeddedHomology.lean`: infimum and supremum chain complexes (`ChainComplex.infComplex`, `ChainComplex.supComplex`), embedded homology (`ChainComplex.embeddedHomology`), the canonical quasi-isomorphism `infToSup`, functoriality, ambient independence, and monoid-equivariant homology actions.
- `PaperLib/Combinatorics/Digraph/PathHomologyExt.lean`: GLMY elementary and regular path chain complexes (`Digraph.elemPathChainComplex`, `Digraph.regularPathChainComplex`), orientation-signed $\mathbb{Z}_2$-reversal chain involutions (`Digraph.regularPathRevAction`), allowed path submodules, $\Omega_*(\vec G)$, and GLMY path homology (`Digraph.PathHomology`).

## Verification

All modules build cleanly with zero errors, zero warnings, and zero `sorry`s under standard Lean
axioms via:

```bash
lake build \
  PaperLib.Combinatorics.Digraph.StrongProduct \
  PaperLib.Algebra.Homology.EmbeddedHomology \
  PaperLib.Combinatorics.Digraph.PathHomologyExt
```

## Formalization Notes

All items below refer to the compiled LaTeX source
`independence_complex_for_digraphs_2025may.tex`
(Shiquan Ren, *Topological persistence of configuration spaces and independence complexes for
digraphs*, `arXiv:2504.15126`, staged revision `2025-09-05`, compiled lines 1–3732). Every
counterexample and sharp repair below is formalized and proved under standard Lean axioms in
`Papers.arxiv_2504_15126` (and supporting `PaperLib` modules).

---

### 1. Semimetric vs. metric for the symmetric digraph distance $d_{\vec G}$

- **Location**: Section 3.1 (`independence_complex_for_digraphs_2025may.tex:977`).
- **Source statement**: For a digraph $\vec G$, $(V_{\vec G}, d_{\vec G})$ is stated to be a metric
  space, where $d_{\vec G}(u, v) = \min(d_{\mathrm{dir}}(u, v), d_{\mathrm{dir}}(v, u))$.
- **Discrepancy**: The function $d_{\vec G}$ is reflexive, symmetric, and separating
  ($d_{\vec G}(u, v) = 0 \iff u = v$), but need not satisfy the triangle inequality, even on
  finite strongly connected loopless digraphs.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_15126.symmEdist_zigzagDigraph_not_triangle` (`DigraphExamples.lean`):
    on the zigzag digraph $\vec Z$, $d_{\vec Z}(0, 2) = \infty > 2 = d_{\vec Z}(0, 1) + d_{\vec Z}(1, 2)$.
  - `Papers.arxiv_2504_15126.symmEdist_diamondCycleFinFour_not_triangle` (`DigraphExamples.lean`):
    on the finite strongly connected loopless $4$-vertex digraph `diamondCycleFinFour`,
    $d(0, 2) = 3 > 2 = d(0, 1) + d(1, 2)$.
- **Formalized statement**: All constructions and results depending on $d_{\vec G}$ and its
  $k$-fold $\ell_\infty$-extension `digraphTupleEdist` are formalized directly on the genuine
  extended semimetric $(V_{\vec G}, d_{\vec G})$ without assuming the triangle inequality. In
  particular, in Corollary 3.3 (`digraphConfQuotProj_spec`), `digraphConfQuotProj` is always
  $1$-Lipschitz and is locally isometric whenever `symmEdist D` satisfies the triangle inequality on
  the neighborhood.

---

### 2. Distance comparison vs. metric isometry between $\vec G$ and its underlying graph $G$

- **Location**: Theorem 1.1 (L349–380), Proposition 3.11 (L1374–1441), Corollary 3.12 (L1443–1485),
  Theorem 1.4 (L449–468), and Proposition 4.7 (L2315–2351).
- **Source statement**: The canonical persistent inclusions
  $i_{\vec G, k}(n/2, \infty) : \mathrm{Conf}_k(G, n/2, \infty) \hookrightarrow \mathrm{Conf}_k(\vec G, n/2, \infty)$
  and
  $j_{\vec G, k}(1/2, m/2) : \mathrm{Conf}_k(\vec G, 1/2, m/2) \hookrightarrow \mathrm{Conf}_k(G, 1/2, m/2)$
  (and their path counterparts $I_{\vec G, k}, J_{\vec G, k}$) are stated to be isometric
  embeddings of metric spaces.
- **Discrepancy**: Because $d_G(u, v) \le d_{\vec G}(u, v)$ can be strict, these inclusions are
  $\Sigma_k$-equivariant (resp. $\mathbb{Z}_2$-equivariant) persistent injections satisfying
  $(d_G)^k \le (d_{\vec G})^k$, with equality when $d_{\vec G} = d_G$, and they induce genuine
  persistent simplicial embeddings on constraint independence complexes (Proposition 3.13 holds
  verbatim). However, they fail to be distance-preserving isometries whenever $d_G < d_{\vec G}$,
  even at $(1/2, \infty)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_15126.zigzagDigraph_confIncl_not_isometry`
    (`ConfigurationPersistence.lean`): on `zigzagDigraph` at $(1/2, \infty)$ for $k = 1, 2$,
    $(d_G)^k = 2 \neq \infty = (d_{\vec G})^k$.
  - `Papers.arxiv_2504_15126.outForkFinThree_pathConfIncl_not_isometry`
    (`PathConfiguration.lean`): on the finite loopless $3$-vertex digraph `outForkFinThree`
    ($0 \leftarrow 1 \to 2$), the path inclusions fail to preserve tuple distance.
- **Sharp repair**: Formalized in `ConfigurationPersistence.lean` (`mainIntro1`,
  `underlyingGraphIndepHomology_persistence_spec`), `PathConfiguration.lean`
  (`underlyingGraphPathConf_persistence_spec`, `underlyingGraphPathIndep_persistence_spec`), and
  `PathPersistence.lean` (`mainIntro3`): persistent equivariant embeddings with the sharp distance
  comparison $(d_G)^k \le (d_{\vec G})^k$ (and isometry whenever $d_{\vec G} = d_G$), plus the
  exact simplicial/chain/homology persistence statements.

---

### 3. Non-injective strong totally geodesic immersions vs. global embeddings

- **Location**: Theorem 1.2 (L395–407), Propositions 3.15 and 3.19 (L1556–1645, L1784–1801),
  Corollaries 3.16–3.18 and 3.20–3.22 (L1647–1861), Theorem 1.5 (L473–488), Propositions 4.9 and
  4.18 (L2375–2409, L2829–2887), Lemma 4.14 (L2672–2706), and Corollaries 4.10 and 4.19
  (L2412–2444, L2890–2922).
- **Source statement**: Part (1) of these results states that a strong totally geodesic *immersion*
  $\varphi$ of radius $m_0/2$ induces isometric embeddings on ordered/unordered configuration
  spaces, simplicial embeddings on constraint independence complexes, and monomorphic chain maps
  on $\mathrm{Inf}$ / $\mathrm{Sup}$ for $1 \le n < m \le m_0$.
- **Discrepancy**: Part (2) (for strong totally geodesic *embeddings*) holds verbatim with global
  injectivity, global isometry, simplicial embeddings, and monomorphic chain maps. For a
  non-injective strong totally geodesic immersion of radius $m_0/2$, distant configurations can
  collide under $\varphi$, so the induced maps are neither globally injective nor globally
  isometric, and the induced chain maps on $\mathrm{Inf}$ / $\mathrm{Sup}$ need not be
  monomorphisms.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_15126.lineToCyclicMorphism_six_confMapImmersion_counterexamples`
    (`ConfigurationPersistence.lean`): for the covering immersion $\varphi : \vec L \to \vec C_6$
    (`lineToCyclicMorphism 6`) with $m_0 = 3, k = 2, n = 1, m = 2$, the induced maps on ordered
    and unordered configuration spaces and on `Ind` fail global injectivity and global isometry.
  - `Papers.arxiv_2504_15126.lineToCyclicMorphism_six_pathConfMapImmersion_not_injective`
    (`PathConfiguration.lean`) and
    `Papers.arxiv_2504_15126.lineToCyclicMorphism_six_pathChainMap_not_mono`
    (`PathPersistence.lean`): the same immersion fails global injectivity on path configurations
    and fails monomorphicity on both $\mathrm{Inf}$ and $\mathrm{Sup}$ chain complexes.
- **Sharp repair**: Formalized in `ConfigurationPersistence.lean` (`mainIntro2`,
  `mainIntro2_graph`), `PathConfiguration.lean` (`pathConfMapImmersion_spec`,
  `pathConfMapEmbedding_spec`), and `PathPersistence.lean` (`pathChainImmersion_spec`,
  `pathChainEmbedding_spec`, `mainIntro4`, `mainIntro4_graph`): part (1) yields well-defined
  double-persistent equivariant maps that are local isometries on pairs at tuple distance
  $\le m_0$, simplexwise-injective (dimension-preserving) simplicial maps, and persistent
  $\mathbb{Z}_2$-equivariant chain/homology morphisms (becoming monomorphisms when injective on
  the domain path set); part (2) yields full global isometric embeddings, simplicial embeddings,
  and chain monomorphisms.

---

### 4. Geometric realization vs. simplexwise affine independence in Section 3.4

- **Location**: Proposition 3.23 (L1885–1935) and Corollaries 3.24–3.26 (L1937–1996).
- **Source statement**: Proposition 3.23 claims that an affinely $k$-regular embedding of
  $(V_{\vec G}, d_{\vec G})$ (resp. $(V_G, d_G)$) with constraint $(n/2, m/2]$ into $\mathbb{R}^N$
  exists if and only if $\mathrm{sk}^{k-1}\mathrm{Ind}(\vec G, n/2, m/2)$ has a geometric
  realization in $\mathbb{R}^N$. Corollary 3.24 asserts covariant/unrestricted transfer of affinely
  $k$-regular embeddings between $\vec G$ and $G$, and Corollaries 3.25–3.26 state pullback along
  non-injective immersions.
- **Discrepancy**:
  1. Every geometric realization (`Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))`) of
     $\mathrm{sk}^{k-1}\mathrm{Ind}$ yields an affinely $\ell$-regular map for every
     $1 \le \ell \le k$. Conversely, affinely $k$-regularity alone neither enforces affine
     independence on smaller simplices (it can hold vacuously when no $(k-1)$-simplex exists) nor
     prevents distinct simplices from intersecting improperly in $\mathbb{R}^N$.
  2. Affinely $k$-regular embeddings pull back *contravariantly* along configuration inclusions:
     from $\vec G$ to $G$ when $m = \infty$, and from $G$ to $\vec G$ when $n = 1$; the reversed
     directions fail in general.
  3. Precomposing with a non-injective strong totally geodesic immersion can fail to be globally
     injective, hence fails global affinely $k$-regularity (though simplexwise affine independence
     on each individual face still pulls back).
- **Formal counterexamples** (`GeodesicRegular.lean`):
  - `Papers.arxiv_2504_15126.not_hasGeometricRealization_skeleton_bot_finThree_graph` and
    `not_hasGeometricRealization_skeleton_bot_finThree_digraph`: on the edgeless $3$-vertex graph
    $\overline{K_3}$ at $k = 2, N = 1$, $i \mapsto i$ is affinely $2$-regular yet the $1$-skeleton
    $K_3$ admits no geometric realization in $\mathbb{R}^1$.
  - `Papers.arxiv_2504_15126.vacuous_constraintRegular_not_simplexwise_finThree_graph` and
    `vacuous_constraintRegular_not_simplexwise_finThree_digraph`: at $k = 4, N = 2$, collinear
    points $(0,0),(1,0),(2,0)$ on $\overline{K_3}$ are vacuously affinely $4$-regular yet fail
    affine independence on the $2$-simplex.
  - `Papers.arxiv_2504_15126.directedThreeStarFinFour_underlyingGraph_counterexamples`: on the
    directed $3$-star `directedThreeStarFinFour` into $\mathbb{R}^1$ ($k = 3$), both reversed
    directions of Corollary 3.24 fail at $(n, m) = (2, \infty)$ and $(n, m) = (1, 2)$.
  - `Papers.arxiv_2504_15126.lineToCyclicMorphism_six_immersion_regular_counterexample`: for
    `lineToCyclicMorphism 6`, pulling back an embedding of $\vec C_6$ fails global injectivity.
- **Sharp repair** (`GeodesicRegular.lean`):
  - `exists_forall_constraintRegular_of_hasGeometricRealization_digraph` and `_graph` prove the
    unconditional `⇐` direction.
  - `forall_isConstraintAffinelyKRegular_digraph_iff` and `_graph_iff` characterize simplexwise
    affine independence of $\mathrm{sk}^{k-1}\mathrm{Ind}$ as affinely $\ell$-regularity for all
    $1 \le \ell \le k$.
  - `exists_isGeometricRealization_of_union_affineIndependent` and
    `hasGeometricRealization_digraphIndep_skeleton_of_isAffinelyKRegular` / `_graphIndep_` give
    genuine `Geometry.SimplicialComplex` realizations whenever $f(\sigma \cup \tau)$ is affinely
    independent for all simplices $\sigma, \tau$ (in particular under affinely $2k$-regularity).
  - `isConstraintAffinelyKRegular_symmEdist_of_underlying`,
    `isConstraintAffinelyKRegular_underlying_of_symmEdist_top`,
    `DigraphMorphism.isConstraintAffinelyKRegular_comp_of_embedding`, and
    `DigraphMorphism.simplexwise_affineIndependent_comp_of_immersion` (plus graph counterparts)
    provide the exact contravariant and geodesic pullback theorems.

---

### 5. Signed path reversal, ambient regular path complex, and Section 3.1 / 4.1 examples

- **Location**: Example 3.9(2) (L1290–1332), Examples 4.4–4.6 (L2210–2313), and Section 4.3
  (`independence_complex_for_digraphs_2025may.tex:2625–2652`).
- **Discrepancies**:
  1. **Signed path reversal (L2625–2634)**: Over any ring $R$ with $2 \neq 0$ (e.g. $R = \mathbb{Z}$),
     unsigned reversal $v_0 \dots v_q \mapsto v_q \dots v_0$ anticommutes with $\partial_1$ rather
     than commuting with $\partial_*$. The orientation-signed involution
     $\tau_q(v_0 \dots v_q) = (-1)^{q(q+1)/2} (v_q \dots v_0)$ is a chain involution on both
     $(\Lambda_*(V; R), \partial_*)$ and $(\mathcal{R}_*(V; R), \tilde\partial_*)$ over every ring
     $R$.
  2. **Ambient complex of $\mathcal{D}_*$ (L2635–2652)**: The allowed-path module
     $\mathcal{A}_*(\vec G)$ is not reversal-invariant on asymmetric digraphs (e.g. $\vec I_2$),
     and $\mathcal{D}_*(\vec G, n/2, m/2)$ is not a submodule of $\mathcal{A}_*(\vec G)$ because
     independent $1$-paths satisfy $d_{\vec G} > n \ge 1$ and therefore cannot be arcs of $\vec G$.
     Instead, $\mathcal{D}_*(\vec G, n/2, m/2)$ (indexed by path length $q = k - 1 \ge 0$) is a
     $\mathbb{Z}_2$-invariant graded free $R$-submodule of the regular path complex
     $\mathcal{R}_*(V; R)$.
  3. **Concrete examples**:
     - Example 3.9(2): for finite $m$ on $\vec Z$, singletons ($k = 1$) still
       belong to $\mathrm{Ind}(\vec Z, n/2, m/2)$, giving the $0$-dimensional discrete complex
       $\bot$ rather than the empty complex.
     - Example 4.4: on $\vec L$, step differences satisfy
       $n < |i_j - i_{j-1}| \le m$ (not strictly monotone $i_{j-1} < i_j$); on $\vec Z$ for finite
       $m$, positive-length path spaces ($k \ge 2$) are empty while $k = 1$ single-vertex paths
       remain present (`digraphPathConfSpace_zigzagDigraph_succ_succ_eq_empty`).
     - Example 4.5: on the undirected lattice $L^l$,
       $d_{L^l}(z, z') = \sum_i |z_i - z'_i|$ unconditionally, and coordinate-insertion maps
       $\varphi^t : \vec L^l \to \vec L^{l+1}, L^l \to L^{l+1}$ are strong totally geodesic
       embeddings for all $l, t$; however, for $l \ge 2$ on the directed lattice $\vec L^l$,
       $d_{\vec L^l}(z, z') = \sum_i |z_i - z'_i|$ only when $z \le z'$ or $z' \le z$
       ($d_{\vec L^2}((0, 1), (1, 0)) = \infty \neq 2$).
     - Example 4.6: $\overrightarrow{\mathrm{Ind}}(\vec C_4, 1/2, 1)$
       contains backtracking paths $(0, 2, 0, \dots)$ of every length $q \ge 0$ (and is not
       face-closed as an abstract simplicial complex).
- **Formal witnesses & repairs**:
  - `Digraph.unsignedRegularPathRev_anticommutes_and_ne` and
    `Digraph.not_reversal_invariant_allowedRegularPathSubmodule_fin_two`
    (`PaperLib/Combinatorics/Digraph/PathHomology.lean`).
  - `Papers.arxiv_2504_15126.digraphPathSubmodule_lineDigraph_not_le_allowedRegularPathSubmodule`
    (`PathPersistence.lean`).
  - `Papers.arxiv_2504_15126.digraphConstraintIndepComplex_zigzagDigraph_of_ne_top`
    (`ConfigurationIndep.lean`).
  - `Papers.arxiv_2504_15126.digraphPathIndepSet_not_face_closed`,
    `lineDigraph_rev_step_mem_digraphPathIndepSet`,
    `latticeDigraph_dim_one_eq_and_dim_two_ne`, `symmEdist_latticeDigraph`,
    `isTotallyGeodesicEmbedding_latticeInsertMorphism`, and `cyclicFourAlternatingPath_mem`
    (`PathConfiguration.lean`).

---

### 6. Strong-product symmetric distance and asymmetric digraphs in Section 5.1

- **Location**: Lemma 5.3(1) (L3044–3107), Corollary 5.4(1) (L3110–3130), Corollary 5.5(1)
  (L3133–3169), Lemma 5.6(1) (L3172–3206), and Corollary 5.7(1) (L3210–3243).
- **Source statement**: Lemma 5.3(1) and Corollary 5.4(1) assert
  $d_{\vec G_1 \boxtimes \vec G_2}((u, v), (u', v')) = \max(d_{\vec G_1}(u, u'), d_{\vec G_2}(v, v'))$
  for arbitrary digraphs, and Corollary 5.5(1), Lemma 5.6(1), and Corollary 5.7(1) deduce the
  corresponding face characterization and product closure of strong totally geodesic digraph
  immersions/embeddings with respect to $d_{\vec G}$.
- **Discrepancy**: The $\max$ formula holds unconditionally for the *directed* distance
  $\mathrm{edist}_{\vec G_1 \boxtimes \vec G_2}$, which implies
  $$d_{\vec G_1 \boxtimes \vec G_2}((u, v), (u', v')) = \min\!\big(\max(\mathrm{edist}_1(u, u'), \mathrm{edist}_2(v, v')),\, \max(\mathrm{edist}_1(u', u), \mathrm{edist}_2(v', v))\big) \ge \max(d_{\vec G_1}(u, u'), d_{\vec G_2}(v, v')).$$
  Equality fails for asymmetric digraphs when the two coordinates are reachable only in opposite
  directions. Consequently, Corollary 5.5(1), Lemma 5.6(1), and Corollary 5.7(1) fail on
  asymmetric digraphs (while part (2) for undirected graphs holds unconditionally; note also that
  Corollary 5.5(1)–(2) at L3147 and L3161 contain a typographical factor-of-2 slip writing
  $n/2 < \max d \le m/2$ instead of $n < \max d \le m$ as in Definitions 7–8, and
  `StrongProducts.lean` formalizes the intended $(n, m]$ bounds).
- **Formal counterexamples** (`StrongProducts.lean`):
  - `Papers.arxiv_2504_15126.symmEdist_strongProd_segmentDigraph_counterexample` and
    `symmEdist_strongPow_two_segmentDigraph_counterexample`: on $\vec I_2 \boxtimes \vec I_2$,
    $d_{\vec I_2 \boxtimes \vec I_2}((0, 1), (1, 0)) = \infty \neq 1 = \max(d_{\vec I_2}(0, 1), d_{\vec I_2}(1, 0))$.
  - `Papers.arxiv_2504_15126.cyclicDigraph_three_strongPow_two_indep_counterexample` and
    `segmentDigraph_strongPow_two_indep_counterexample`: refuting the naive $\max$-criterion in
    Corollary 5.5(1) on $\vec C_3^{\boxtimes 2}$ and $\vec I_2^{\boxtimes 2}$.
  - `Papers.arxiv_2504_15126.cyclicDigraphThreeToTop_strongPow_not_immersion`: the identity
    morphism $\vec C_3 \to \overleftrightarrow{K_3}$ is a strong totally geodesic embedding with
    respect to $d_{\vec G}$, yet its strong square fails to be even a radius-$1$ strong totally
    geodesic immersion.
- **Sharp repair** (`StrongProducts.lean` and `PaperLib/Combinatorics/Digraph/StrongProduct.lean`):
  - `edist_digraphStrongProd`, `edist_digraphStrongPow`, `symmEdist_strongProd`,
    `symmEdist_strongPow`, and `symmEdist_strongProd_of_isSymmetric` /
    `symmEdist_strongPow_of_isSymmetric`.
  - Exact face characterization `mem_digraphConstraintIndepComplex_strongPow_iff` (and the
    symmetric special case `mem_digraphConstraintIndepComplex_strongPow_of_isSymmetric`).
  - Product/power closure for *directed* geodesic immersions/embeddings
    (`IsDirectedGeodesicImmersion.strongProd`, `.strongPow`,
    `IsDirectedTotallyGeodesicEmbedding.strongProd`, `.strongPow`) and for symmetric domain
    digraphs, plus all unconditional undirected graph statements (`GraphMorphism.*`).

---

### 7. Upper-constrained Shannon capacities and digraph monotonicity in Section 5.2

- **Location**: Proposition 5.8(2) (eq. 5.16, L3294–3346), Proposition 5.9(2) (eq. 5.18,
  L3348–3393), and Proposition 5.10(1) (L3396–3470). Note also that in the proof of Proposition
  5.9(1), the two middle complexes of the four-term chain appear in the order
  $\mathrm{Ind}(G^{\boxtimes(pq)}, n/2, \infty) \to \mathrm{Ind}(\pi(\vec G^{\boxtimes q})^{\boxtimes p}, n/2, \infty) \to \mathrm{Ind}(\pi(\vec G^{\boxtimes(pq)}), n/2, \infty) \to \mathrm{Ind}(\vec G^{\boxtimes(pq)}, n/2, \infty)$.
- **Source statement**: Proposition 5.8(2) claims persistent simplicial embeddings
  $\mathrm{Ind}(\vec G^{\boxtimes p}, 1/2, m/2) \hookrightarrow \mathrm{Ind}(\pi(\vec G^{\boxtimes p}), 1/2, m/2) \hookrightarrow \mathrm{Ind}(G^{\boxtimes p}, 1/2, m/2)$,
  Proposition 5.9(2) deduces $c(\vec G, 1/2, m/2) \le c(\pi(\vec G^{\boxtimes q}), 1/2, m/2)^{1/q} \le c(G, 1/2, m/2)$,
  and Proposition 5.10(1) asserts $c(\vec G, n/2, m/2) \le c(\vec G', n/2, m/2)$ for any strong
  totally geodesic digraph immersion/embedding $\varphi : \vec G \to \vec G'$ with respect to
  $d_{\vec G}$.
- **Discrepancy**:
  1. Proposition 5.8(1) (eq. 5.15), Proposition 5.9(1) (eq. 5.17:
     $c(G, n/2, \infty) \le c(\pi(\vec G^{\boxtimes q}), n/2, \infty)^{1/q} \le c(\vec G, n/2, \infty)$),
     and Proposition 5.10(2) (for undirected graphs) all hold unconditionally.
  2. In Proposition 5.8(2), the first embedding
     $\mathrm{Ind}(\vec G^{\boxtimes p}, 1/2, m/2) \hookrightarrow \mathrm{Ind}(\pi(\vec G^{\boxtimes p}), 1/2, m/2)$
     holds unconditionally, whereas the second embedding
     $\mathrm{Ind}(\pi(\vec G^{\boxtimes p}), 1/2, m/2) \hookrightarrow \mathrm{Ind}(G^{\boxtimes p}, 1/2, m/2)$
     (and the composite from $\vec G^{\boxtimes p}$ to $G^{\boxtimes p}$) fails for asymmetric
     digraphs whenever $\pi(\vec G^{\boxtimes p}) \subsetneq G^{\boxtimes p}$.
  3. Consequently, Proposition 5.9(2) fails on asymmetric digraphs such as $\vec C_3$, where
     $c(\vec C_3, 1/2, m/2) \ge \sqrt{3} > 1 = c(C_3, 1/2, m/2)$ for every $2 \le m \le \infty$.
  4. In Proposition 5.10(1), the same morphism $\mathrm{id} : \vec C_3 \to \overleftrightarrow{K_3}$
     is a strong totally geodesic embedding wrt $d_{\vec G}$ yet
     $c(\vec C_3, 1/2, m/2) \ge \sqrt{3} > 1 = c(\overleftrightarrow{K_3}, 1/2, m/2)$ for every
     $2 \le m \le \infty$.
- **Formal counterexamples** (`ShannonCapacity.lean`):
  - `Papers.arxiv_2504_15126.strongPow_underlying_indep_one_counterexamples` (on
    `segmentDigraph` and `cyclicDigraph 3`).
  - `Papers.arxiv_2504_15126.cyclicDigraph_three_shannonCapacity_counterexample`.
  - `Papers.arxiv_2504_15126.cyclicDigraphThreeToTop_shannonCapacity_counterexample`.
- **Sharp repairs** (`ShannonCapacity.lean`):
  - `strongPow_underlying_indep_persistence_top` (Proposition 5.8(1), unconditional),
    `strongPow_underlying_indep_one_positive` (Proposition 5.8(2) first embedding + symmetric /
    $p = 1$ cases).
  - `persistentShannonCapacity_top_bounds` (Proposition 5.9(1), unconditional) and
    `persistentShannonCapacity_eq_of_isSymmetric` (Proposition 5.9(2) for symmetric digraphs).
  - `digraphPersistentShannonCapacity_le_of_directedImmersion`,
    `digraphPersistentShannonCapacity_le_of_directedEmbedding`,
    `digraphPersistentShannonCapacity_le_of_immersion_of_isSymmetric`, and
    `digraphPersistentShannonCapacity_le_of_embedding_of_isSymmetric` (Proposition 5.10(1) under
    directed geodesic morphisms or symmetric domains), alongside the unconditional graph bounds
    `graphPersistentShannonCapacity_le_of_immersion` and `_of_embedding` (Proposition 5.10(2)).
