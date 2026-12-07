# Foundations of Simplicial Complexes: From Geometric Independence to Realizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Foundations of Simplicial Complexes:From Geometric Independence to Realizations*
- **Author(s)**: Sanjay Mishra
- **Copyright**: Copyright © 2025 Sanjay Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01323 (`arXiv:2512.01323v1`); arXiv math.AT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all mathematical sections (Sections 2–4) of `arXiv:2512.01323v1`
(`SimpliciesAndSimplicialComplex.tex`) inside `namespace Papers.arxiv_2512_01323`, exported via
`Papers/arxiv_2512_01323.lean`, on canonical `Mathlib` and `TauCeti` carriers
(`EuclideanSpace ℝ (Fin m)`, `ℕ → ℝ`, `lp (fun _ : J ↦ ℝ) ∞`, `NormedSpace ℝ E`,
`AffineIndependent ℝ`, `LinearIndependent ℝ`, `affineSpan ℝ`, `AffineMap` (`→ᵃ[ℝ]`),
`AffineEquiv` (`≃ᵃ[ℝ]`), `Matrix`, `Affine.Simplex ℝ E n`, `convexHull ℝ`,
`intrinsicInterior ℝ`, `intrinsicFrontier ℝ`, `Metric.closedBall`, `Metric.sphere`,
`Geometry.SimplicialComplex ℝ E`, and `Topology.IsCoherentWith`). Four statement discrepancies in
`arXiv:2512.01323v1` are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples on
Euclidean carriers alongside the corresponding repaired theorems.

## Section-to-Module Mapping

| Source section (`SimpliciesAndSimplicialComplex.tex`, `arXiv:2512.01323v1`) | Module | Summary of formalized content |
| :--- | :--- | :--- |
| Section 2 (`\label{s:Euclidean Space}`, lines 166–1301) | `Papers/arxiv_2512_01323/EuclideanSpace.lean` | Finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin m)`, infinite sequence space `ℕ → ℝ`, generalized Euclidean space `GeneralizedEuclideanSpace J` inside $\ell^\infty(J, \mathbb{R})$ with supremum metric, vector/norm/metric/topological structures, geometric vs. linear independence (`affineIndependent_iff_linearIndependent_relative`), matrix-rank criteria (`relativeMatrix`, `affineIndependent_iff_relativeMatrix_rank_eq`), $n$-planes (`affineSpan ℝ`), extending geometrically independent sets, affine transformations (`matrixAffineMap`), singular counterexample (`not_forall_matrixAffineMap_affineIndependent`), and preservation of planes and geometric independence under invertible affine maps. |
| Section 3, Part 1 (`\label{s:Simplices}`, lines 1321–2246) | `Papers/arxiv_2512_01323/Simplex.lean` | Geometric $n$-simplices (`Affine.Simplex ℝ E n`), vertex cardinality and dimension, unique barycentric coordinates (`simplexBarycentricCoord`) and their continuity (`continuous_simplexBarycentricCoord`), subspace topology, faces, boundaries (`intrinsicFrontier`), open simplices (`intrinsicInterior`), closures, unique open-face carrier partition (`existsUnique_face_mem_intrinsicInterior`), conical construction from an opposite $(n - 1)$-face (`convexHull_eq_biUnion_segment_faceOpposite`), convexity, compactness, intersection of containing convex sets, uniqueness of the spanning affinely independent vertex set (`eq_of_affineIndependent_convexHull_eq`), and topological/convex properties of simplex interiors. |
| Section 3, Part 2 (`\label{s:Simplices}`, lines 2248–2352) | `Papers/arxiv_2512_01323/ConvexBall.lean` | Homeomorphism of an $n$-simplex with the closed Euclidean unit ball mapping boundary to unit sphere and interior to open unit ball (`simplexHomeomorphClosedBall`), rays from a point (`rayFrom`), ray-frontier characterization of bounded open convex sets (`convex_iff_forall_mem_rayFrom_inter_frontier_unique`), single-basepoint star-domain counterexample (`counterexample_single_basepoint_rayFrom_not_convex`), and homeomorphism between the closure of a nonempty bounded open convex set and the closed unit ball (`exists_homeomorph_closure_closedBall`). |
| Section 4, Parts 1–2 (`\label{s:Simplicial Complex in RN}`, lines 2353–2942) | `Papers/arxiv_2512_01323/SimplicialComplex.lean` | Geometric simplicial complexes (`Geometry.SimplicialComplex ℝ E`), face and complex dimensions (`faceDim`, `complexDim`), disjoint-intrinsic-interiors criterion (`isGeometricSimplicialCollection_iff_disjoint_intrinsicInterior`, `mkOfDisjointInteriors`), face complex of a simplex (`simplexFaceComplex`), subcomplexes, $p$-skeletons (`skeleton`), vertices, coherent realization topology (`coherentTopology`, `Realization`), universal finest-topology property (`coherentTopology_le_of_continuous_inclusion`, `not_coarsest_coherentTopology_unitInterval`), comparison with the Euclidean subspace topology (`coherentTopology_le_subspace`, `coherentTopology_eq_subspace_of_locallyFinite`, `coherentTopology_eq_subspace_of_finite`), locally finite infinite line complex (`natLineComplex`), and non-locally-finite planar fan complex (`fanComplex`). |
| Section 4, Part 3 (`\label{ss:Topological Properties of Geometric Realization of Simplicial Complex}`, lines 2944–3347) | `Papers/arxiv_2512_01323/RealizationTopology.lean` | Closedness and closed embeddings of subcomplexes and closed simplices (`isClosed_subcomplexSet`, `isClosedEmbedding_subcomplexInclusion`), piecewise continuity on `Realization K` (`continuous_realization_iff`), coherence (`isCoherentWith_realization`), continuous global barycentric coordinates (`barycentricCoordComplex`, `continuous_barycentricCoordComplex`), Hausdorffness (`instT2SpaceRealization`), open stars (`openStarRealization`), closed stars (`closedStarSubcomplex`, `closedStarRealization`, `closedStarRealization_eq_closure_openStar`), links (`linkSubcomplex`, `linkRealization`, `exists_not_isPathConnected_linkRealization`), compactness and finite subcomplexes covering compact sets (`compactSpace_realization_iff_finite`, `exists_finite_subcomplex_of_isCompact`), and local finiteness vs. finite closed stars and local compactness (`isLocallyFiniteComplex_iff_closedStar_finite_subcomplex`, `isLocallyFiniteComplex_iff_locallyCompactSpace`). |
| Root export | `Papers/arxiv_2512_01323.lean` | Re-exports all five section modules. |

## Formalization Notes

This document records four statement discrepancies observed while formalizing the compiled source
`SimpliciesAndSimplicialComplex.tex` of Sanjay Mishra, *"Foundations of Simplicial Complexes:From
Geometric Independence to Realizations"* (`arXiv:2512.01323v1`). Each item cites the compiled TeX
location, explains the discrepancy under the paper's standing definitions, identifies a compiling
Lean 4 counterexample on canonical Euclidean carriers in `namespace Papers.arxiv_2512_01323`, and
cites the corresponding repaired statement proved under standard Lean axioms.

---

### 1. Preservation of Geometric Independence Under Affine Transformations

- **Source location**: `SimpliciesAndSimplicialComplex.tex`, lines 1174–1176 and lines 1232–1275,
  `arXiv:2512.01323v1`.
- **Discrepancy**: Definition `\label{d:Affine Transformation on RN}` defines an affine
  transformation $T \colon \mathbb{R}^N \to \mathbb{R}^N$ by $T(\mathbf{a}) = A\mathbf{a} +
  \mathbf{b}$ for an arbitrary real $N \times N$ matrix $A$ and translation vector $\mathbf{b}$.
  Theorem `\label{t:Preservation of Geometrically Independency during Affine Transformation}` then
  states without any invertibility hypothesis on $A$ that every affine transformation preserves
  geometric independence of $A_0 = \{\mathbf{a}_0, \ldots, \mathbf{a}_n\}$, whereas the proof
  (lines 1250 and 1268) explicitly invokes invertibility of the matrix $A'$. Singular matrices can
  map a geometrically independent set onto a set of the same cardinality that is affinely dependent.
- **Lean counterexample**: `Papers.arxiv_2512_01323.not_forall_matrixAffineMap_affineIndependent`
  in `Papers/arxiv_2512_01323/EuclideanSpace.lean` shows that on `EuclideanSpace ℝ (Fin 2)` the
  affine transformation `matrixAffineMap A 0` with $A = \begin{bmatrix} 1 & 2 \\ 0 & 0 \end{bmatrix}$
  maps the geometrically independent basis triangle `exampleBasisTriangle`
  $\{(0, 0), (1, 0), (0, 1)\}$ injectively onto the three distinct collinear points
  $\{(0, 0), (1, 0), (2, 0)\}$, which are neither indexed-family nor setwise affinely independent.
- **Repaired statements**:
  `Papers.arxiv_2512_01323.affineIndependent_comp_affineEquiv` and
  `Papers.arxiv_2512_01323.affineIndependent_image_affineEquiv` establish preservation and
  reflection of geometric independence under invertible affine transformations (`E ≃ᵃ[ℝ] F`), and
  `Papers.arxiv_2512_01323.affineIndependent_matrixAffineMap_iff_of_isUnit_det` /
  `Papers.arxiv_2512_01323.affineIndependent_matrixAffineMap_of_isUnit_det` establish the matrix
  formulation whenever `IsUnit A.det`.

---

### 2. Single-Basepoint vs. All-Basepoint Ray Criterion for Convexity

- **Source location**: `SimpliciesAndSimplicialComplex.tex`, lines 2311–2342, `arXiv:2512.01323v1`.
- **Discrepancy**: The statement fixes a point $\mathbf{w}$ in a bounded open subset
  $U \subseteq \mathbb{R}^n$, states that if $U$ is convex then every ray emanating from
  $\mathbf{w}$ meets $\mathrm{Bd}(U)$ in a single point, and adds "Converse is also true." Beside
  the standard convention that a ray $\mathfrak{R}_{\mathbf{w} \to \mathbf{p}} =
  \{\mathbf{w} + t\mathbf{p} : t \ge 0\}$ requires a nonzero direction $\mathbf{p} \neq \mathbf{0}$
  (made explicit via `p ≠ 0`), fixing a single basepoint $\mathbf{w} \in U$ makes the converse
  insufficient: a strictly star-shaped non-convex open bounded set around $\mathbf{w}$ can meet
  every nonzero ray from $\mathbf{w}$ in a unique boundary point. Indeed, the paper's converse proof
  (line 2341) invokes uniqueness of boundary intersections for rays emanating from *any* point
  $\mathbf{a} \in U$.
- **Lean counterexample**:
  `Papers.arxiv_2512_01323.counterexample_single_basepoint_rayFrom_not_convex` in
  `Papers/arxiv_2512_01323/ConvexBall.lean` proves that the bounded open domain
  `nonConvexStarDomain` $= \{(x_0, x_1) \in \mathbb{R}^2 : \sqrt{|x_0|} + \sqrt{|x_1|} < 1\}$
  contains $0$, meets `rayFrom 0 p` in a unique point of `frontier nonConvexStarDomain` for every
  `p ≠ 0`, and fails `Convex ℝ nonConvexStarDomain`.
- **Repaired statements**:
  `Papers.arxiv_2512_01323.rayFrom_inter_frontier_unique_of_convex` proves the forward direction
  for any individual basepoint `w ∈ U`, and
  `Papers.arxiv_2512_01323.convex_iff_forall_mem_rayFrom_inter_frontier_unique` (specialized to
  `EuclideanSpace ℝ (Fin n)` in
  `convex_iff_forall_mem_rayFrom_inter_frontier_unique_euclidean`) proves that a bounded open set
  $U$ is convex if and only if for *every* $w \in U$ and every $p \neq 0$, `rayFrom w p` intersects
  `frontier U` in a unique point.

---

### 3. Coarsest vs. Finest Characterization of the Coherent Realization Topology

- **Source location**: `SimpliciesAndSimplicialComplex.tex`, lines 2839–2874, `arXiv:2512.01323v1`.
- **Discrepancy**: Theorem `\label{d:Underlying space as Topological Space}` defines
  $\mathcal{T} = \{U \subseteq |\mathcal{K}| : U \cap \sigma \text{ is open in } \sigma \text{ for
  all } \sigma \in \mathcal{K}\}$ and describes $\mathcal{T}$ as the "weakest (coarse) topology"
  ensuring continuity of all simplex inclusions $\iota_\sigma \colon \sigma \to |\mathcal{K}|$. In
  open-set inclusion order (which the proof itself uses in item 3 on lines 2872–2873, where it
   actually shows $\mathcal{T}' \subseteq \mathcal{T}$ for any topology $\mathcal{T}'$ making every
  $\iota_\sigma$ continuous, although written with reversed inclusion symbol), $\mathcal{T}$ has the
  *most* open sets—i.e., it is the **finest** topology making all simplex inclusions continuous
  (agreeing with Remark lines 3020–3022). By contrast, the indiscrete topology $\{\emptyset,
  |\mathcal{K}|\}$ makes every map into $|\mathcal{K}|$ continuous and has strictly fewer open sets
  whenever $|\mathcal{K}|$ has at least two points.
- **Lean counterexample**:
  `Papers.arxiv_2512_01323.not_coarsest_coherentTopology_unitInterval` in
  `Papers/arxiv_2512_01323/SimplicialComplex.lean` exhibits the 1-dimensional complex
  `unitIntervalComplex` on `[0, 1] ⊆ ℝ` for which the indiscrete topology (`⊤` in Mathlib's lattice
  order on `TopologicalSpace`, where `t₁ ≤ t₂` means `t₁` is finer than `t₂`) makes every simplex
  inclusion continuous while omitting open sets of `coherentTopology unitIntervalComplex`.
- **Repaired statement**:
  `Papers.arxiv_2512_01323.coherentTopology_le_of_continuous_inclusion` proves that for any
  topology `t` on `↥K.space` under which all simplex inclusions are continuous,
  `coherentTopology K ≤ t` (every `t`-open set is open in `coherentTopology K`, so
  `coherentTopology K` is the finest such topology).

---

### 4. Coherent Topology vs. Ambient Subspace Topology on Infinite Simplicial Complexes

- **Source location**: `SimpliciesAndSimplicialComplex.tex`, lines 2908–2942, `arXiv:2512.01323v1`.
- **Discrepancy**: Theorem `\label{t:Two topologies on underlying space}` and Case 1 of its proof
  (lines 2915–2931) assert that whenever a simplicial complex $\mathcal{K}$ in $\mathbb{R}^N$ is
  infinite, the coherent topology $\mathcal{T}$ on $|\mathcal{K}|$ is strictly finer than the
  subspace topology inherited from $\mathbb{R}^N$, attempting to witness this on an infinite chain
  $\mathcal{K} = \{\{a_n\} : n \in \mathbb{N}\} \cup \{\{a_n, a_{n+1}\} : n \in \mathbb{N}\}$ via
  $U = |\mathcal{K}| \setminus \{a_0\} = \bigcup_{n \ge 1} [a_n, a_{n+1}]$. First, on that chain the
  point $a_1$ has intersection $U \cap [a_0, a_1] = (a_0, a_1]$ while $a_0$ is not a limit point of
  $\bigcup_{n \ge 1} [a_n, a_{n+1}]$ when $a_n = n \in \mathbb{R}$; more fundamentally, whenever the
  family of closed simplices of $\mathcal{K}$ is locally finite in the ambient space (for instance,
  $a_n = n \in \mathbb{R}$), the coherent topology and the Euclidean subspace topology coincide
  even though $\mathcal{K}$ has infinitely many simplices. Strict refinement occurs on infinite
  complexes that fail local finiteness, such as an infinite planar fan accumulating at a vertex.
- **Lean counterexample**:
  `Papers.arxiv_2512_01323.not_forall_infinite_coherentTopology_lt_subspace`,
  `Papers.arxiv_2512_01323.natLineComplex_faces_infinite`, and
  `Papers.arxiv_2512_01323.coherentTopology_natLineComplex_eq_subspace` in
  `Papers/arxiv_2512_01323/SimplicialComplex.lean` construct the infinite 1-dimensional chain
  `natLineComplex` on `[0, ∞) ⊆ ℝ` (`EuclideanSpace ℝ (Fin 1)`) with vertices $\{n\}$ and edges
  $\{n, n + 1\}$ for all $n \in \mathbb{N}$, prove `natLineComplex.faces.Infinite`, prove that
  `coherentTopology natLineComplex` equals the Euclidean subspace topology, and refute the
  universal strict-refinement claim.
- **Repaired statements**:
  `Papers.arxiv_2512_01323.coherentTopology_eq_subspace_of_locallyFinite` and
  `Papers.arxiv_2512_01323.coherentTopology_eq_subspace_of_finite` prove that the coherent and
  subspace topologies coincide whenever the closed-simplex family is locally finite in the ambient
  space (in particular, for every finite complex), while
  `Papers.arxiv_2512_01323.coherentTopology_fanComplex_lt_subspace` proves strict refinement
  (`coherentTopology fanComplex < inferInstance`) on the infinite planar fan `fanComplex` in
  `EuclideanSpace ℝ (Fin 2)`.
