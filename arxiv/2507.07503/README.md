# Cocompact unfolding trees (`arXiv:2507.07503v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roman Gorazd's *Cocompact unfolding trees*, situated strictly inside `namespace Papers.arxiv_2507_07503`.

## Source & Attribution

- **Title**: *Cocompact unfolding trees*
- **Author(s)**: Roman Gorazd
- **Copyright**: Copyright © 2025 Roman Gorazd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07503v2 (`arXiv:2507.07503v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from `arXiv:2507.07503v2` (updated `2025-09-30`, compiled `main.tex` lines 1–1456 ending at `\end{document}`; uncompiled trailing material and `%`-commented draft passages are excluded). Every theorem in this formalization compiles with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Unconditional Sections 1–3 & Main Theorem**: All results in Sections 1–3 (`main.tex` lines 135–1395) — including Section 1 Lemmas 2 and 3 (`Quiver.unfolding_iso_iff_exists_necQuotient_iso`, `Quiver.necQuotientEquivOfSurjectiveStarBij`), the strongly connected theorem (`hasActualLabelling_of_stronglyConnected_complRoot`), the focal cycle reductions (`hasActualLabelling_of_unfolding_equiv_focalCycle`), re-rooting invariance (`hasActualLabelling_iff_graphRerootReachable`), root incoming-emptiness (`isEmpty_hom_root_of_isCocompact`), and the main characterization (`isCocompactRootedTree_unfolding_iff_hasActualLabelling`, `isCocompact_unfoldingUnderlyingGraph_iff_hasActualLabelling`) — are proved unconditionally under standard Lean axioms.
- **Unconditional Section 4 Classification**: All Section 4 results (`main.tex` lines 1396–1450) are proved unconditionally under standard Lean axioms on top of the general spider-classification results (`Quiver.exists_multiSpider_almostIsomorphic_of_hasNoSinks`, `Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff`, `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff`), including the `n = 1` multi-spider reduction (`exists_multiSpider_one_of_almostIsomorphic_cocompact`), the repaired Section 4 spider criterion (`spiderGraph_almostIsomorphic_cocompact_iff` and `spiderGraph_almostIsomorphic_cocompact_iff_of_isStronglyConnected`), Algorithm 1 (`preActualIter`), decidability (`decidableHasPreActualLabelling`), the `Quiver.GraphMonoid` attachment criterion (`sum_graphMonoid_eq_cocompactSpiderAttachment_iff`), the root-extension converse (`actualLabelling_of_preActualLabelling_of_subset_targets`), and the Section 4 counterexamples (`srcRooted_refutes_algorithm1`, `edgelessUnit_refutes_rootOut`, `sevenCounter_refutes_subset_targets`, `noVp_refutes_step4_completeness`). Note that the Algorithm 1 decidability/coarseness, root-extension (`hasActualLabelling_iff_coarsest_extends`), and spider-criterion (`spiderGraph_hasActualLabelling_iff`, `spiderGraph_almostIsomorphic_cocompact_iff`) equivalences require source-freeness (`Quiver.IsSourceFree`, and `Nonempty (Quiver.Star R)` for root extension) as documented in `## Formalization Notes` below.

## Formalization Notes

This section records mathematical statement, definition, diagram, and algorithm discrepancies observed in the compiled source `main.tex` of Roman Gorazd, *Cocompact unfolding trees* (`arXiv:2507.07503v2`, updated `2025-09-30`, compiled lines 1–1456 ending at `\end{document}`), together with compiling Lean counterexamples under all stated assumptions and the corresponding repaired formalizations. In addition, `main.tex` lines 960, 1037, 1293, and 1348 print `"without edges"` where `"without sinks"` (`Quiver.HasNoSinks V`) is intended (matching lines 1118 and 1370), and `GraphRerootReachable` formalizes the convention at `main.tex` line 341 restricting `G^p` to vertices reachable from `p`.

### 1. Vertex Injectivity Missing in Tree Re-Rooting Functoriality

- **Source location**: Section 1, Lemma 1 (`main.tex` lines 163–185, `arXiv:2507.07503v2`).
- **Discrepancy**: The lemma states that any graph homomorphism (prefunctor) $\phi : \mathcal{T} \to \mathcal{T}'$ between directed trees and any $v \in V\mathcal{T}$ induce a homomorphism $\phi^v : \mathcal{T}^v \to (\mathcal{T}')^{\phi(v)}$ agreeing with $\phi$ on vertices and edges. When $\phi$ is not injective on vertices, an edge $e$ outside the root-to-$v$ path $p_v$ can map to an edge $\phi(e)$ lying on the root-to-$\phi(v)$ path $p_{\phi(v)}$, whose orientation is reversed in $(\mathcal{T}')^{\phi(v)}$.
- **Lean counterexample**: `Papers.arxiv_2507_07503.not_forall_prefunctor_treeReroot_counterexample` in `TreeReroot.lean` constructs finite directed trees `CherryTree` ($3$ vertices) and `EdgeTree` ($2$ vertices) and a root-preserving prefunctor `φ : CherryTree ⥤q EdgeTree` collapsing the two leaves of `CherryTree` onto the leaf of `EdgeTree`, proving `IsEmpty (TreeReroot CherryTree _ .b ⥤q TreeReroot EdgeTree _ (φ.obj .b))`.
- **Repaired theorem**: `prefunctorTreeReroot` in `TreeReroot.lean` adds the vertex-injectivity hypothesis `Function.Injective φ.obj` (and `quiverEquivTreeReroot` / `rootedQuiverEquivTreeReroot` hold for quiver isomorphisms).

### 2. Outgoing-Star Bijections Required Only Between Equivalent Vertices

- **Source location**: Section 1, Definition 3 (non-edge-collapsing (n.e.c.) graph equivalence relation, `main.tex` lines 253–258, `arXiv:2507.07503v2`).
- **Discrepancy**: The definition asks for bijections $\pi_{v,w} : o^{-1}(v) \to o^{-1}(w)$ for *all* pairs of vertices $v, w \in VG$ such that $e \sim f \iff \pi_{o(e),o(f)}(e) = f$. Such global bijections cannot exist whenever $G$ contains two vertices of unequal out-degree, even for the identity relation.
- **Lean counterexample**: `Papers.arxiv_2507_07503.not_exists_global_star_bijection_of_unequal_outdegree` in `GraphReroot.lean` exhibits a $2$-vertex finite quiver `TwoLoopVertex` with out-degrees $2$ and $1$, proving `Nonempty (Quiver.NonEdgeCollapsingRel TwoLoopVertex)` (via `Quiver.NonEdgeCollapsingRel.id`) while `¬ Nonempty (∀ u w : TwoLoopVertex, Quiver.Star u ≃ Quiver.Star w)`.
- **Repaired definition**: `Quiver.NonEdgeCollapsingRel` in `PaperLib.GroupTheory.GeometricGroupTheory.QuiverQuotient` requires `starEquiv : Quiver.Star u ≃ Quiver.Star w` only when `vertSetoid.r u w`, together with target compatibility `target_rel` ($t(e) \sim t(\pi_{u,w}(e))$) and reflexivity/transitivity coherence (`starEquiv_refl`, `starEquiv_trans`).

### 3. Root-to-$v_1$ Arrow Multiplicity Typo in Focal Unfolding Cycles

- **Source location**: Section 3, Definition of $\mathbf{FC}_{(k_i)_{i=0}^{N-1}}$ (`main.tex` line 1068, `arXiv:2507.07503v2`).
- **Discrepancy**: Line 1068 defines the root-to-$v_1$ edge set as $\{(R, v_1, i) \mid 1 \leq i \leq k_1\}$ rather than $1 \leq i \leq k_0$. (In contrast, Figure 1 at line 1097 for $(2,3,4)$ draws $2 = k_0$ edges from $R$ to the corresponding inner vertex, and the proof of Lemma 15 requires $k_0$ edges so that $R$ matches $v_0$ rather than $v_1$.) With $k_1$ edges from $R$ to $v_1$, a focal cycle with $k_0 \neq k_1$ fails to admit an actual labelling.
- **Lean counterexample**: `Papers.arxiv_2507_07503.focalCycleTypoK1_no_actualLabelling` in `FocalCycles.lean` instantiates `FocalCycleTypoQuiver` on $k = (2, 3, 4)$, proving it is finite, rooted, sink-free, satisfies $k_0 > 1$ and $t^{-1}(R) = \emptyset$, and satisfies `¬ HasActualLabelling (FocalCycleTypoQuiver hN k) .root`.
- **Repaired construction and lemma**: `Quiver.FocalCycleQuiver` (using $k_0$ arrows from `.root` to `.inner 1`) and `actualLabellingFocalCycleQuiver` in `FocalCycles.lean`.

### 4. Sink-Freeness Hypothesis Omitted in Section 3 Re-Rooting Lemma

- **Source location**: Section 3, Lemma 19 (unlabelled re-rooting lemma, `main.tex` lines 1306–1310, `arXiv:2507.07503v2`).
- **Discrepancy**: The lemma states that for any rooted graph $(G, R)$ with $t^{-1}(R) = \emptyset$ and any $r \in \mathcal{T}(G, R)$, $G$ admits an actual labelling if and only if $G^r$ does. Its proof (`main.tex` line 1314) explicitly invokes sink-freeness of $G$, which is omitted from lines 1306–1310. Without sink-freeness, a vertex in $G$ and its copy in $(G^r)_r$ can allow an actual labelling after re-rooting while $G$ itself admits none.
- **Lean counterexample**: `Papers.arxiv_2507_07503.not_hasActualLabelling_iff_graphRerootReachable_with_sink` in `RerootInvariance.lean` constructs a $3$-vertex finite rooted quiver `SinkRerootQuiver` (`v0 →² v1`, `v0 →¹ v2`, `v1 →¹ v2`, with sink `v2`) satisfying `t⁻¹(.v0) = ∅`, proving `HasActualLabelling (GraphRerootReachable sinkRerootWalk) .root` alongside `¬ HasActualLabelling SinkRerootQuiver .v0`.
- **Repaired theorem**: `hasActualLabelling_iff_graphRerootReachable` in `RerootInvariance.lean` includes `Quiver.HasNoSinks V` explicitly.

### 5. Omitted Edge in the Section 3C TikZ Sink Counterexample Diagram

- **Source location**: Section 3C, TikZ diagram showing necessity of `"no sinks"` (`main.tex` lines 1374–1394, `arXiv:2507.07503v2`).
- **Discrepancy**: The drawn $4$-vertex diagram has arrows $S \to^3 y$, $x \to^2 y$, $x \to z$, $y \to^3 x$, and $y \to z$, with no edge from $S$ to $z$. As drawn, `unfoldingRoot .S` has undirected degree $3$ while every non-root unfolding vertex has undirected degree $1$, $4$, or $5$. Because every undirected automorphism must fix `unfoldingRoot .S`, infinitely many orbits remain at distinct distances from the root, so the unfolding tree of the drawn graph is *not* cocompact.
- **Lean counterexample**: `Papers.arxiv_2507_07503.tikzSinkOriginal_properties` in `MainTheorem.lean` proves that `TikzSinkOriginal` is rooted at `.S` with $t^{-1}(S) = \emptyset$ and admits no actual labelling, and proves `¬ IsCocompactRootedTree (Quiver.UnfoldingVertex TikzSinkOriginal.S) _`.
- **Repaired witness**: `TikzSinkRepaired` and `tikzSinkRepaired_properties` in `MainTheorem.lean` add a single arrow `S ⟶ z`, preserving `Quiver.IsRootedGraph`, $t^{-1}(S) = \emptyset$, and `¬ HasActualLabelling`, while admitting an explicit $4$-label actual labelling on its unfolding tree (so its unfolding tree is cocompact).

### 6. Source-Freeness and Nonempty Root-Star Missing in Algorithm 1 & Root Extension

- **Source location**: Section 4, Algorithm 1 (`main.tex` lines 1403–1421) and root-extension criterion (`main.tex` lines 1423–1428, `arXiv:2507.07503v2`).
- **Discrepancy**: Algorithm 1 (lines 1403–1421) asserts that refining the partition via the predecessor condition $\exists l_p(v),\ \forall e \in t^{-1}(v),\ l_{i-1}(o(e)) = l_p(v)$ (line 1413) decides whether a finite graph $G$ admits a pre-actual labelling and yields the coarsest one. However, at any source vertex $v$ ($t^{-1}(v) = \emptyset$), $l_p(v)$ is unconstrained at line 1413 (`predCls` returns `∅` vs `Finset.univ` at non-sources), causing false negatives on graphs that admit a pre-actual labelling. Likewise, extending a coarsest pre-actual labelling of $G \setminus \{R\}$ to an actual labelling of $(G, R)$ (lines 1423–1428) leaves $l_R$ unconstrained when $o^{-1}(R) = \emptyset$ (requiring `Nonempty (Quiver.Star R)` alongside `Quiver.IsSourceFree (Quiver.ComplSubquiver ({R} : Set V))`).
- **Lean counterexamples**:
  - `Papers.arxiv_2507_07503.srcRooted_refutes_algorithm1` in `LabellingRefinement.lean` constructs the $3$-vertex finite rooted sink-free quiver `SrcRootedV` (`R →² v`, `v →¹ w`, `w →¹ w`) with $t^{-1}(R) = \emptyset$, proving `HasActualLabelling SrcRootedV .R` and `HasPreActualLabelling (Quiver.ComplSubquiver {.R})`, yet `¬ Quiver.IsSourceFree (Quiver.ComplSubquiver {.R})` and `preActualIter 2 = none`.
  - `Papers.arxiv_2507_07503.edgelessUnit_refutes_rootOut` in `LabellingRefinement.lean` constructs the $1$-vertex rooted edgeless quiver `(Unit, ())`, proving `Quiver.IsRootedGraph`, $t^{-1}(()) = \emptyset$, source-free complement, and `HasActualLabelling Unit ()`, while `¬ Nonempty (Quiver.Star ())`.
- **Repaired theorems**: `algorithm1_correct_and_coarsest`, `hasPreActualLabelling_iff_preActualIter_isSome`, `decidableHasPreActualLabelling`, `hasActualLabelling_iff_coarsest_extends`, and `spiderGraph_hasActualLabelling_iff` in `LabellingRefinement.lean` include `Quiver.IsSourceFree` (and `Nonempty (Quiver.Star R)` in `hasActualLabelling_iff_coarsest_extends`) explicitly.

### 7. Target-Inclusion Necessity Fails for Root-Extension Candidates

- **Source location**: Section 4, root-extension discussion (`main.tex` lines 1434 and 1436, `arXiv:2507.07503v2`).
- **Discrepancy**: Line 1434 claims that in a non-redundant, actually labelled rooted graph $(H, S)$, any vertex $v \in VH$ sharing an outgoing neighbour with $S$ must satisfy $t(o^{-1}(S)) \subseteq t(o^{-1}(v))$; line 1436 correspondingly claims $\gamma([n]) \subseteq t(o^{-1}(v))$ for some $v \in VG$ in a spider extension $\llangle G, \gamma \rrangle$. While the inclusion condition is *sufficient* to extend a pre-actual labelling (`actualLabelling_of_preActualLabelling_of_subset_targets`), it is not *necessary* because different vertices sharing a target label need not cover all root target vertices simultaneously.
- **Lean counterexample**: `Papers.arxiv_2507_07503.sevenCounter_refutes_subset_targets` in `Section4Counterexamples.lean` constructs the $7$-vertex finite rooted sink-free non-redundant quiver `SevenCounterVertex` with $t^{-1}(S) = \emptyset$, strongly connected non-redundant $H \setminus \{S\}$, and an explicit $4$-label `ActualLabelling`, while proving that no $v \neq S$ satisfies $t(o^{-1}(S)) \subseteq t(o^{-1}(v))$.
- **Repaired characterization**: `actualLabelling_of_preActualLabelling_of_subset_targets` in `SpiderClassification.lean` proves the valid converse, while `spiderGraph_hasActualLabelling_iff` in `LabellingRefinement.lean` gives the exact equivalence in terms of coarsest pre-actual label classes `CoarsestLabel cls`.

### 8. Step 4 Neighbour Search Completeness Fails Without Matching $l(v_p) = l_p(v)$

- **Source location**: Section 4, Step 4 of the decision procedure (`main.tex` lines 1447–1449, `arXiv:2507.07503v2`).
- **Discrepancy**: Step 4 searches only over vertices $v \in VG$ admitting an outgoing neighbour $v_p$ with $l(v_p) = l_p(v)$ under the coarsest pre-actual labelling $(l, l_p)$ of $G$, attaching $\gamma_v$ with multiset $t_m(o^{-1}(v)) \uplus \{v_p\}$. Even when $\llangle G, \gamma \rrangle$ is rooted, sink-free, non-redundant, and actually labelled (so its unfolding tree is cocompact), it can happen that no vertex $v \in VG$ possesses an outgoing neighbour $v_p$ with $l(v_p) = l_p(v)$ (because the missing label $l_p(v)$ appears at vertices not reachable in one outgoing step from $v$, while the root targets of $\gamma$ combine vertices from multiple $l$-classes).
- **Lean counterexample**: `Papers.arxiv_2507_07503.noVp_refutes_step4_completeness` in `Section4Counterexamples.lean` constructs a $20$-vertex strongly connected, source-free, sink-free, non-redundant quiver `NoVpVertex` and spider attachment `noVpGamma` such that `Quiver.SpiderGraph NoVpVertex noVpGamma` is rooted, sink-free, non-redundant, and actually labelled (hence has a cocompact unfolding tree), yet *no* $v \in V$ has an outgoing neighbour $v_p$ with `L.label v_p = L.prevLabel v` under *any* `PreActualLabelling` `L` on `NoVpVertex` (and in particular under `coarsestPreActualLabelling`).
- **Repaired criterion**: `spiderGraph_almostIsomorphic_cocompact_iff` (and `spiderGraph_almostIsomorphic_cocompact_iff_of_isStronglyConnected`) in `SpiderClassification.lean` replaces the Step 4 `(v, v_p)` scan with a search over `x_R : CoarsestLabel cls` and `γ : Fin m' → G` satisfying `spiderGraph_hasActualLabelling_iff` and `Quiver.GraphMonoid` equality unconditionally under standard Lean axioms.

## Canonical Shared Carriers

Statements are formulated directly over shared upstream carriers:
- `Mathlib.Combinatorics.Quiver.*`: `Quiver`, `Quiver.Path`, `Quiver.Star`, `Quiver.Costar`, `Prefunctor` (`⥤q`).
- `TauCeti.Combinatorics.Quiver.*`: `TauCeti.Quiver.underlyingGraph`, `TauCeti.Reorient`, `Prefunctor.mapTotal`.
- `PaperLib.Combinatorics.Quiver.InfinitePath`: `Quiver.HasNoSinks`, `Quiver.InfinitePath`.
- `PaperLib.Algebra.GraphAlgebra.HereditaryIdeal`: `Quiver.ComplSubquiver`, `Quiver.GraphMonoid`, `Quiver.GraphMonoid.of`.
- `PaperLib.GroupTheory.GeometricGroupTheory.UnfoldingTree`: `Quiver.UnfoldingVertex`, `Quiver.UnfoldingHom`, `Quiver.unfoldingRoot`, `Quiver.unfoldingUnderlyingGraph`, `SimpleGraph.IsLeafless`, `SimpleGraph.IsCocompact`, `SimpleGraph.orientedHalfTree`, `SimpleGraph.IsGeometricallyDense`, `Quiver.FocalCycleVertex`, `Quiver.FocalCycleQuiver`, `SimpleGraph.focalCycleTree`.
- `PaperLib.GroupTheory.GeometricGroupTheory.HalfTreeDensity`: `SimpleGraph.cocompactTree_isGeometricallyDense_or_focalCycle`, `SimpleGraph.exists_aut_image_halfTree_ssubset_of_not_focalCycle`.
- `PaperLib.GroupTheory.GeometricGroupTheory.QuiverQuotient`: `Quiver.Equiv`, `Quiver.RootedEquiv`, `Quiver.IsRootedGraph`, `Quiver.IsSourceFree`, `Quiver.NonEdgeCollapsingRel`, `Quiver.NecQuotient`, `Quiver.IsNonRedundant`, `Quiver.necQuotientEquivOfSurjectiveStarBij`, `Quiver.unfolding_iso_iff_exists_necQuotient_iso`, `Quiver.exists_rootPreserving_nonRedundant_necQuotient`.
- `PaperLib.GroupTheory.GeometricGroupTheory.SpiderUnfolding`: `Quiver.IsPrefixClosed`, `Quiver.AlmostIsomorphic`, `Quiver.AlmostIsomorphicUnfoldingTrees`, `Quiver.DisjointUnionQuiver`, `Quiver.MultiSpiderGraph`, `Quiver.SpiderGraph`, `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_of_graphMonoid_eq`.
- `PaperLib.GroupTheory.GeometricGroupTheory.SpiderDecomposition`: `Quiver.exists_multiSpider_almostIsomorphic_of_hasNoSinks`.
- `PaperLib.GroupTheory.GeometricGroupTheory.SpiderClassification`: `Quiver.almostIsomorphicUnfoldingTrees_multiSpider_iff`, `Quiver.almostIsomorphicUnfoldingTrees_spiderGraph_iff`.

## Module Overview & Source Correspondence

| Module | `main.tex` lines | Main declarations & mathematical role |
| :--- | :--- | :--- |
| [`TreeReroot.lean`](Papers/arxiv_2507_07503/TreeReroot.lean) | 143–252 | `IsDirectedTree`, `TreeReroot`, `prefunctorTreeReroot` (Lemma 1), `IsCocompactRootedTree` ↔ `SimpleGraph.IsCocompact`, `isLeafless_unfoldingUnderlyingGraph`, `not_forall_prefunctor_treeReroot_counterexample` |
| [`GraphReroot.lean`](Papers/arxiv_2507_07503/GraphReroot.lean) | 253–412 | `not_exists_global_star_bijection_of_unequal_outdegree`, `UnfoldingPrefix`, `GraphReroot` (Definition 4), `GraphRerootReachable`, `treeReroot_unfolding_equiv_graphReroot` (Lemma 4) |
| [`ActualLabelling.lean`](Papers/arxiv_2507_07503/ActualLabelling.lean) | 413–516 | `outTargetMultiset`, `CanonicalGraph` (Definition 6), `PreActualLabelling`, `ActualLabelling` (Definition 7), `necRelOfActualLabelling` (Lemma 5), `actualLabellingTreeReroot` (Lemma 6), `actualLabellingOfNecQuotient` (Lemma 7), `isCocompactRootedTree_unfolding_of_hasActualLabelling` |
| [`HalfTreeAut.lean`](Papers/arxiv_2507_07503/HalfTreeAut.lean) | 559–601 | Branch subtrees `UnfoldingTreeReroot`, `unfoldingAppend`, half-tree gluing `glueIndexedHalfTrees`, `autNeighborEquiv`, `reroot_iso_of_cons` (Lemma 8), `reroot_iso_of_loop_sq` (Lemma 9) |
| [`RerootLabels.lean`](Papers/arxiv_2507_07503/RerootLabels.lean) | 602–860 | `RerootOrbit`, `rerootLabel`, `rerootLabel_eq_of_common_target` (Lemma 10), `exists_path_reroot_iso_of_shared_root_child` (Corollary 1), `predRerootLabel`, `vertexLabelMultiset_eq_of_rerootLabel_eq` (Lemma 11), `subsingleton_rerootLabel_of_eq_of_ne` (Corollary 2), `subsingleton_rerootLabel_of_hom` (Lemma 12) |
| [`StronglyConnected.lean`](Papers/arxiv_2507_07503/StronglyConnected.lean) | 861–1058 | `IsCircularRootedGraph`, `subsingleton_rerootLabel_of_not_circular` (consequence of Lemma 12), `map_rerootLabel_outTargetMultiset_root_eq` (Corollary 3), `hasActualLabelling_of_nonCircular` (Theorem 1), `hasActualLabelling_of_circular` (Lemma 13), `hasActualLabelling_of_stronglyConnected_complRoot` (Theorem 1.1) |
| [`FocalCycles.lean`](Papers/arxiv_2507_07503/FocalCycles.lean) | 1059–1290 | `actualLabellingFocalCycleQuiver` (Lemma 15), `focalCycleTypoK1_no_actualLabelling`, `isStronglyConnected_complRoot_of_not_focalCycle` (Lemma 14), `IsPeriodicSeq`, `IsFullOfOnes`, `IsCyclicallyFullOfOnes`, `isNonRedundant_focalCycleQuiver_of_not_cyclicallyFullOfOnes` (Lemma 16), Lemma 17, Lemma 18 |
| [`RerootInvariance.lean`](Papers/arxiv_2507_07503/RerootInvariance.lean) | 1306–1346 | `hasActualLabelling_iff_graphRerootReachable` (Lemma 19), `not_hasActualLabelling_iff_graphRerootReachable_with_sink`, `hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star` |
| [`LabellingRefinement.lean`](Papers/arxiv_2507_07503/LabellingRefinement.lean) | 1396–1450 | `preActualIter` (Algorithm 1), `coarsestPreActualLabelling`, `decidableHasPreActualLabelling`, `spiderGraph_hasActualLabelling_iff`, `sum_graphMonoid_eq_cocompactSpiderAttachment_iff`, `srcRooted_refutes_algorithm1`, `edgelessUnit_refutes_rootOut` |
| [`MainTheorem.lean`](Papers/arxiv_2507_07503/MainTheorem.lean) | 1292–1395 | `hasActualLabelling_of_two_lt_card_star` (Theorem 1.2), `hasActualLabelling_of_isEmpty_incoming_root_of_isCocompact` (Theorem 1.3), `RootExpansion`, `isEmpty_hom_root_of_isCocompact` (Lemma 20), `isCocompactRootedTree_unfolding_iff_hasActualLabelling` (Theorem 2), `tikzSinkOriginal_properties`, `tikzSinkRepaired_properties` |
| [`SpiderClassification.lean`](Papers/arxiv_2507_07503/SpiderClassification.lean) | 1396–1450 | `isNonRedundant_disjointUnion_of_multiSpider`, `exists_multiSpider_one_of_almostIsomorphic_cocompact`, `spiderGraph_almostIsomorphic_cocompact_iff`, `spiderGraph_almostIsomorphic_cocompact_iff_of_isStronglyConnected`, `actualLabelling_of_preActualLabelling_of_subset_targets` |
| [`Section4Counterexamples.lean`](Papers/arxiv_2507_07503/Section4Counterexamples.lean) | 1434–1449 | `SevenCounterVertex` (`sevenCounter_refutes_subset_targets`), `NoVpVertex` (`noVp_refutes_step4_completeness`) |
| [`../arxiv_2507_07503.lean`](Papers/arxiv_2507_07503/) | — | Root module re-exporting all 12 leaf modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2507_07503
```
