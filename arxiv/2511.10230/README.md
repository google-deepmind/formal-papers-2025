# Testing $H$-Freeness on Sparse Graphs: The Case of Bounded Expansion (`arXiv:2511.10230v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Testing $H$-freeness on sparse graphs, the case of bounded expansion"* (`arXiv:2511.10230v1`), proving that $H$-freeness (and finite-family $\mathbb{H}$-freeness) is testable with one-sided error and constant query complexity in the random neighbor model on any graph class of bounded treedepth or bounded expansion.

## Formalization Notes

The notes below record mathematical discrepancies observed when formalizing `arXiv:2511.10230v1` (*"Testing $H$-freeness on sparse graphs, the case of bounded expansion"*, by Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny; sources in the source archive). Each note cites the exact compiled `.tex` location, gives a Lean-verified counterexample on genuine graph carriers satisfying the paper's standing assumptions, and describes the statement proved in the formalization.

---

### 1. Small-graph rejection branch in `Tester` (`2-prelim.tex:153`)

- **Compiled source claim**: Section 2.4 (`2-prelim.tex:153`) specifies that `Tester(n, H, ε, G)` *rejects* when `|H| > |G|`.
- **Note**: Whenever `|V(G)| < |V(H)|`, no injective map `V(H) → V(G)` exists, so `G` is automatically `H`-free (`free_of_card_lt`). Rejecting in this regime violates the one-sided error requirement (`2-prelim.tex:72`), which mandates accepting every `H`-free graph with probability `1`.
- **Lean counterexample**: `Papers.arxiv_2511_10230.counterexample_testerLiteralRejectProb_small_graph` (`TesterModel.lean`) proves that for every `n : ℕ`, `completeGraph (Fin 2)` is `completeGraph (Fin 3)`-free, yet `testerLiteralRejectProb n (completeGraph (Fin 3)) (completeGraph (Fin 2)) = 1`.
- **Formalization**: `testerRejectProb` and `testerAlg` (`TesterModel.lean`) accept (`rejectProb = 0`, `.ret true`) whenever `Fintype.card V < Fintype.card W` (`testerRejectProb_eq_zero_of_free`).

---

### 2. Total-query exponent and parameter order in Lemma 3.3 (`3-graph-version.tex:65-71, 118, 122`; `6-conf-appendix.tex:5-43`)

- **Compiled source claim**: Lemma 3.3 (`3-graph-version.tex:68-70`) states that if `RandomBoundedBFS(G', d, t)` returns a subgraph `F` of a `c`-degree preserving subgraph `G'` of `G` with probability at least `q`, then `RandomBoundedBFS(G, d, t)` returns `F` with probability at least `c^{d^t + 1} q`. Appendix A (`6-conf-appendix.tex:35-38`) argues that there are at most `d^t` edges in `F`, and the proof of Corollary 3.5 (`3-graph-version.tex:118, 122`) uses the same exponent `d^t + 1`. (Note also that `RandomBoundedBFS(G', d, t)` swaps `(d, t)` relative to Algorithm 1 `RandomBoundedBFS(G, t, d)` at `2-prelim.tex:126`.)
- **Note**: Across `t` BFS layers of breadth `d`, `RandomBoundedBFS(G, t, d)` performs up to `bfsMaxQueries d t = ∑ i < t, d^(i + 1)` random neighbor queries (`2-prelim.tex:133-135`), which exceeds `d^t` whenever `d ≥ 2` and `t ≥ 2`. The factor `c` is incurred once for the random root selection and once for each of up to `bfsMaxQueries d t` edge queries.
- **Lean counterexample**: `Papers.arxiv_2511_10230.counterexample_lemma35_literal_exponent` (`TesterModel.lean`) witnesses a 7-vertex complete binary tree `G'` on `S = binTreeActiveVerts` inside a 14-vertex ambient graph `G` (via `binTreeSubgraph` and `binTreeAmbientGraph` on `Fin 7 ⊕ Fin 7`) satisfying `IsDegreePreservingSubgraph G G' S (1 / 2)`, `t = 2`, `d = 2`, where `0 < randomBoundedBfsOnProb G' S 2 2 (· = G')` and
  `randomBoundedBfsProb G 2 2 (· = G') < (1 / 2) ^ (2 ^ 2 + 1) * randomBoundedBfsOnProb G' S 2 2 (· = G')`
  (because `randomBoundedBfsProb G 2 2 (· = G') = (1 / 2) ^ 7 * randomBoundedBfsOnProb G' S 2 2 (· = G')` with `bfsMaxQueries 2 2 + 1 = 7 > 5 = 2^2 + 1`).
- **Formalization**: `randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph` (`BfsModel.lean`) establishes the lifting bound with exponent `bfsMaxQueries d t + 1` in Algorithm 1's `(t, d)` order for all `d, t` (`randomBoundedBfsProb_ge_pow_add_one_of_le_one` recovers `d^t + 1` when `t ≤ 1`).

---

### 3. Isolated-vertex exclusion in Lemma 3.4 (`3-graph-version.tex:87-92`; `6-conf-appendix.tex:46-84`)

- **Compiled source claim**: Lemma 3.4 (`3-graph-version.tex:87-92`) assumes only that `H` has at least one edge (`|E(H)| ≥ 1`), and its proof (`6-conf-appendix.tex:63-65`) claims that at most `deg^{G[ℋ']}(v) ≤ α deg^G(v) / (4d)` copies in `ℋ'` contain a selected low-degree vertex `v`.
- **Note**: If `H` has an isolated vertex, edge-disjoint copies of `H` can share an isolated vertex at a vertex `v` of `G` without contributing incident edges to `deg^{G[ℋ']}(v)`. Pruning `v` can then delete arbitrarily many copies, and every nonempty subfamily `ℋ' ⊆ ℋ` containing `v` can have `deg^{G[ℋ']}(v) = 0 < (α / (4d)) deg^G(v)`. (While `Tester` strips isolated vertices before analyzing `H`, as noted at `3-graph-version.tex:94-95`, Lemma 3.4 itself is stated for any `H` with `|E(H)| ≥ 1`.)
- **Lean counterexample**: `Papers.arxiv_2511_10230.counterexample_lemma33_isolated_vertex` (`SubgraphReduction.lean`) exhibits `H = K₂ ⊔ K₁` (with `H.edgeFinset.Nonempty` and `¬ HasNoIsolatedVertices H`), the `1`-degenerate 6-vertex graph `G = K₁,₃ ⊔ K₂`, and a family `ℋ` of `3 ≥ (1/2) * 6` edge-disjoint copies of `H` in `G` mapping the isolated vertex to degree-1 vertex `4` of `G`; no subfamily `ℋ' ⊆ ℋ` of size at least `(1 / 2) * 6 / 2` is `(1 / 8)`-degree preserving.
- **Formalization**: `exists_degreePreservingCopySet_of_isSubgraphDegenerate` and `exists_degreePreservingCopySet_of_isDegenerate` (`SubgraphReduction.lean`) include the `HasNoIsolatedVertices H` hypothesis.

---

### 4. Complement probability in the proof of Lemma 4.14 (`4-td-algorithm.tex:382`)

- **Compiled source claim**: In the proof of Lemma 4.14 (`4-td-algorithm.tex:382`), the probability that `RandomBoundedBFS` finds an edge from `h(s)` to an inner vertex of `F` in one step is stated to be `"at least 1 - (m_F / deg^H(u))^{Δ_H} = Ω_H(1)"`.
- **Note**: Besides writing `deg^H(u)` in place of `deg^H(s)`, the probability that a single uniform neighbor query from `h(s)` *misses* the `m_F` edges of `F` incident to `s` is `1 - m_F / deg^H(s)`, not `m_F / deg^H(s)`. When `m_F = deg^H(s)`, the literal formula evaluates to `1 - 1^{Δ_H} = 0`, failing to witness a positive `Ω_H(1)` lower bound.
- **Lean counterexample**: `Papers.arxiv_2511_10230.counterexample_lemma413_proof_formula` (`BfsDiscovery.lean`) instantiates `H = G = P_3` (`0 - 1 - 2`) ordered `0 < 2 < 1` with source `s = 0` and parallel part `F = {1}`, giving `m_F = 1`, `deg^H(0) = 1`, and `Δ(P_3) = 2`; the literal expression `1 - (m_F / deg^H(0))^{Δ(P_3)}` equals `0`, whereas the true 1-step discovery probability is `1`.
- **Formalization**: `sourceDiscoveryProb_pos` proves `0 < 1 - (1 - m_F / deg^H(s))^{Δ_H}`, and `bfsStateProb_one_source_to_part_ge` / `bfsStateProb_add_one_source_to_part_ge` (`BfsDiscovery.lean`) prove the `sourceDiscoveryProb` lower bound on `RandomBoundedBFS`.

---

### 5. Off-by-one step count in Lemma 4.15 (`4-td-algorithm.tex:394-398`)

- **Compiled source claim**: Lemma 4.15 (`4-td-algorithm.tex:394-398`) assumes BFS depth `t > |F|` and step `n ≤ t - (|F| - 1)`, and asserts that if `h(u)` (`u ∈ F`) has been discovered at step `n`, then `h(F)` and the sources adjacent to `F` are discovered at step `n + |F| - 1`.
- **Note**: When `|F| = 1`, step `n + |F| - 1 = n` gives zero additional BFS layers after discovering `h(u)` to query the edges from `h(u)` to its adjacent sources; in general, traversing a parallel part of size `|F|` and querying out from its vertices to adjacent sources requires `|F|` additional steps (requiring `n + |F| ≤ t`).
- **Lean counterexample**: `Papers.arxiv_2511_10230.counterexample_lemma414_step_count` (`BfsDiscovery.lean`) instantiates `H = G = P_5` (`0 - 1 - 2 - 3 - 4`) ordered `0 < 2 < 4 < 1 < 3`, parallel part `F = {1}` (`|F| = 1`), `t = 2 > |F|`, and `n = 0 ≤ 2 - (|F| - 1)` starting from `bfsInitState 1`; after `0 + |F| - 1 = 0` steps, the probability of having discovered `F` and its adjacent sources `0` and `2` is `0`.
- **Formalization**: `bfsStateProb_part_ge` and `bfsStateProb_add_part_ge` (`BfsDiscovery.lean`) prove full discovery of `h(F)` and all adjacent sources after `|F|` (respectively `rem + |F|`) BFS steps, matching `n + |F| ≤ t`.

## Source & Attribution

- **Title**: *Testing $H$-freeness on sparse graphs, the case of bounded expansion*
- **Author(s)**: Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny
- **Copyright**: Copyright © 2025 Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny (`\Copyright{Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny}` in `writeup.tex`)
- **Source**: <https://arxiv.org/abs/2511.10230> (`arXiv:2511.10230v1`; arXiv `cs.DS` / `math.CO`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Self-contained bounded-expansion proof**: In Section 3.3 (`3-graph-version.tex:195-200`), the paper initially sketches Theorem 3.8 by invoking Czumaj and Sohler (FOCS 2019) via excluded minors and then gives a self-contained proof for bounded treedepth in Section 4 (`4-td-algorithm.tex`). Our formalization proves Theorem 3.8 (`isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass`) directly from Lemma 3.7 and Theorem 4.17 (`exists_multiBfsProb_of_hasTreedepthLe_noIsolated`), avoiding external minor-closed black boxes altogether.
- **Compiled source coverage**: All formalizable definitions, propositions, algorithms, observations, lemmas, corollaries, and theorems across `{writeup,1-intro,2-prelim,3-graph-version,4-td-algorithm,5-conclusion,6-conf-appendix}.tex`, together with the $P_5$ diamond-chain construction from `counter_example_td.pdf` and the sparsity hierarchy inclusions used in Section 2.2 and Fact 3.2 (bounded treedepth $\subseteq$ bounded expansion $\subseteq$ bounded degeneracy), are formalized in Lean 4 (while the broader 19-class diagram in `graph-classes.pdf` provides expository context).
- **Notation & formalization notes**:
  - While `2-prelim.tex:30` verbally defines the depth of a tree order as the maximal 0-indexed level of its vertices, the subsequent arguments (`2-prelim.tex:49` for $p$-treedepth colorings, Fact 3.2, and `4-td-algorithm.tex:129, 137` indexing $d^k$ level tuples for treedepth $d$) use vertex-count depth `max (level + 1)`; `SimpleGraph.TreeOrder.depth` and `SimpleGraph.HasTreedepthLe` follow this standard vertex-count convention.
  - Statements relying on Lemma 3.4 (`exists_degreePreservingCopySet_of_isSubgraphDegenerate`, Corollary 3.5, Lemma 3.7) make explicit the hypotheses `HasNoIsolatedVertices H` and `H.edgeFinset.Nonempty` (following `Tester`'s initial isolated-vertex removal in `2-prelim.tex:153, 158`) and track explicit constant dependence on `d` or `ℓ(𝒞, |H|)`.
  - In Lemma 3.6 (`exists_subset_treedepth_le_of_admitsPTreedepthColoring`), the active-vertex union graph `activeCopyUnionGraph ℋ'` has treedepth at most `|V(H)|`, while the ambient union graph `copyUnionGraph ℋ'` on all of `V(G)` has treedepth at most `max |V(H)| 1` (equal to `|V(H)|` whenever `V(H)` is nonempty).
  - In Lemma 4.4 (`exists_uniformlyLayeredEmbedding_of_hasTreedepthLe`), `G[ℋ']` has treedepth at most `|V(H)|` (rather than strictly equal to `|V(H)|`), and multiple colors sharing a tree-order level are refined by `linearOrderRefiningLevel` (matching Footnote 2 of `4-td-algorithm.tex:147`).
  - In Lemma 4.13 (`4-td-algorithm.tex:353`), the proof's prefix `!(\Delta_H - 1)` is formalized with standard factorial `(\Delta_H - 1)!` (`neighborhoodDiscoveryProb`).
  - In Lemma 4.16 (`bfsStateProb_component_discovery_ge`), the depth condition `|C| < t` is generalized to `Fintype.card C.supp ≤ t`, covering the boundary case `t = |H| = |C|` used in Theorem 4.17 (`4-td-algorithm.tex:446`).
  - Five compiled statement/proof discrepancies identified during formalization (accompanied by compiling counterexamples on genuine graph carriers) are documented in `## Formalization Notes`.

## Upstream Reusable Foundation

- `PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet` (built on `Mathlib` and `TauCeti`): provides canonical `SimpleGraph.HasNoIsolatedVertices` and `SimpleGraph.hasNoIsolatedVertices_induce_support`.
- `PaperLib.Combinatorics.StructuralDecomposition.Treedepth`: provides canonical `SimpleGraph.HasTreedepthLe` and `SimpleGraph.treedepth`.
- `PaperLib.Combinatorics.SimpleGraph.TreeOrder` (built on `PaperLib.Combinatorics.StructuralDecomposition.Treedepth` and `PaperLib.Combinatorics.SimpleGraph.Degeneracy`): defines `SimpleGraph.TreeOrder` and `SimpleGraph.IsTreeEmbedding`, establishes their equivalence with canonical `SimpleGraph.HasTreedepthLe`, and proves `HasTreedepthLe.isSubgraphDegenerate_sub_one`.
- `PaperLib.Combinatorics.SimpleGraph.PTreedepthColoring`: defines `SimpleGraph.IsPTreedepthColoring`, `SimpleGraph.AdmitsPTreedepthColoring`, `SimpleGraph.IsTreedepthAtMostClass`, `SimpleGraph.IsBoundedTreedepthClass`, `SimpleGraph.IsBoundedExpansionClass`, and `SimpleGraph.IsBoundedDegeneracyClass`, and proves `IsBoundedTreedepthClass.isBoundedExpansionClass` and Fact 3.2 (`IsBoundedExpansionClass.isBoundedDegeneracyClass`).

## Module Map (`namespace Papers.arxiv_2511_10230`)

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2511_10230`](Papers/arxiv_2511_10230/) | Root export | Re-exports all modules below |
| [`Defs.lean`](Papers/arxiv_2511_10230/Defs.lean) | Def 2.1, §§2.1, 2.3, 2.4, §3.1 | `copyVertexFinset`, `copyEdgeFinset`, `IsEdgeDisjointFamily`, `copyUnionGraph`, `activeCopyUnionGraph`, `nonIsolatedVerts`, `nonIsolatedSubgraph`, `IsEpsFar`, `IsEpsFarSubgraphFree`, `IsFamilySubgraphFree`, `IsDegreePreservingSubgraph`, `IsDegreePreservingCopySet` |
| [`FarnessAndCopies.lean`](Papers/arxiv_2511_10230/FarnessAndCopies.lean) | §§2.1, 2.3, 2.4, Prop 2.5, Lem 3.1 | `free_mono`, `copyToDeleteEdgesEmbedding`, `exists_isEpsFarSubgraphFree_div_card_of_isEpsFarFamilySubgraphFree`, `exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree` |
| [`BfsModel.lean`](Papers/arxiv_2511_10230/BfsModel.lean) | §2.4, Alg 1 (`RandomBoundedBFS`), Lem 3.3, App A | `validNeighborQueries`, `validLayerQueries`, `BfsState`, `bfsNextState`, `bfsStateProb`, `bfsStateExpect`, `randomBoundedBfsProb`, `bfsMaxQueries`, `randomBoundedBfsProb_ge_of_isDegreePreservingSubgraph`, `randomBoundedBfsProb_ge_pow_add_one_of_le_one` |
| [`UniformLayering.lean`](Papers/arxiv_2511_10230/UniformLayering.lean) | §4 intro (`counter_example_td.pdf`), §4.1 (Defs 4.1, 4.3, Lems 4.2, 4.4), §4.2 (Defs 4.5–4.6, Obs 4.7–4.8) | `p5Graph`, `p5DiamondGraph`, `p5DiamondFamily`, `hasTreedepthLe_p5DiamondGraph`, `IsUniformlyColored`, `exists_uniformlyColored_subset`, `UniformlyLayeredEmbedding`, `exists_uniformlyLayeredEmbedding_of_hasTreedepthLe`, `IsSource`, `IsInnerVertex`, `ParallelPart`, `unique_partition_sources_and_parallelParts`, `UniformlyLayeredEmbedding.IsCompatibleOrder` |
| [`SubgraphReduction.lean`](Papers/arxiv_2511_10230/SubgraphReduction.lean) | §§3.1–3.2, Lem 3.4, Lem 3.6, Cor 3.5 & Lem 3.7 copy sets, App A | `isEpsFarSubgraphFree_activeCopyUnionGraph_of_mul_card_le`, `exists_degreePreservingCopySet_of_isSubgraphDegenerate`, `exists_degreePreservingCopySet_of_isDegenerate`, `counterexample_lemma33_isolated_vertex`, `exists_edgeDisjoint_treedepth_le_of_admitsPTreedepthColoring`, `exists_treedepth_le_and_degreePreservingCopySet_of_isEpsFarSubgraphFree` |
| [`TesterModel.lean`](Papers/arxiv_2511_10230/TesterModel.lean) | §§2.3–2.4, Prop 2.6, `Tester` | `multiBfsOnProb`, `multiBfsProb`, `testerSingleRoundProb`, `testerRejectProb`, `testerLiteralRejectProb`, `RandomNeighborAlg`, `testerAlg`, `IsOneSidedConstantQueryTestableOnClass`, `IsSubgraphFreeTestableOnClass`, `IsFamilySubgraphFreeTestableOnClass`, `isFamilySubgraphFreeTestableOnClass_of_forall`, `counterexample_testerLiteralRejectProb_small_graph`, `counterexample_lemma35_literal_exponent` |
| [`ParallelParts.lean`](Papers/arxiv_2511_10230/ParallelParts.lean) | §4.2 (Defs 4.9, 4.11, Obs 4.10, Alg 2, Lem 4.12) | `AdjToPart`, `AreCompatiblePartCopies`, `IsCompatiblePartAssignment`, `reconstructCopyInUnionOfCompatibleParts`, `IsPort`, `PartDiscoveryHistory`, `exists_port_max_colorLevel`, `PartDiscoveryHistory.areCompatiblePartCopies`, `PartDiscoveryHistory.reconstructComponentCopyInUnion` |
| [`BfsDiscovery.lean`](Papers/arxiv_2511_10230/BfsDiscovery.lean) | §4.3 (Lems 4.13, 4.14, 4.15) | `neighborhoodDiscoveryProb`, `bfsStateProb_add_one_neighborhood_ge`, `sourceDiscoveryProb`, `bfsStateProb_add_one_source_to_part_ge`, `counterexample_lemma413_proof_formula`, `partDiscoveryProb`, `bfsStateProb_part_ge`, `bfsStateProb_add_part_ge`, `counterexample_lemma414_step_count` |
| [`ComponentDiscovery.lean`](Papers/arxiv_2511_10230/ComponentDiscovery.lean) | §4.3 (Lem 4.16) | `componentDiscoveryProb`, `bfsStateProb_component_discovery_ge` |
| [`MainTheorems.lean`](Papers/arxiv_2511_10230/MainTheorems.lean) | Thm 4.17, Cor 3.5, Lem 3.7, Thm 3.8, finite-family corollaries | `testerRejectProb_nonIsolatedSubgraph_le`, `copy_of_compatible_components`, `exists_multiBfsProb_of_hasTreedepthLe_noIsolated`, `isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`, `isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`, `exists_copySet_testerRejectProb_of_isDegenerate`, `exists_treedepth_le_testerRejectProb_of_isBoundedExpansionClass`, `isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass`, `isFamilySubgraphFreeTestableOnClass_of_isBoundedExpansionClass`, `p5DiamondGraph_joint_nonvacuity` |

## Joint Non-Vacuity & Verification

`Papers.arxiv_2511_10230.p5DiamondGraph_joint_nonvacuity` simultaneously verifies on `𝒞 := fun ⦃V⦄ G ↦ ∃ _ : Finite V, G.HasTreedepthLe 5` and the $P_5$ diamond-chain graph `p5DiamondGraph 2` that `𝒞` has treedepth at most `5`, bounded treedepth, bounded expansion, and bounded degeneracy, that `p5Graph`-freeness is one-sided constant-query testable on `𝒞`, and that at proximity parameter `ε = 1/7` the concrete bounded-query tester accepts `⊥` with probability `1` and rejects `p5DiamondGraph 2` (which is `(1/7)`-far from `p5Graph`-free) with probability at least `2/3`.

To build and verify axioms:

```bash
lake build PaperLib.Combinatorics.SimpleGraph.TreeOrder PaperLib.Combinatorics.SimpleGraph.PTreedepthColoring Papers.arxiv_2511_10230
lake exe axioms --module PaperLib.Combinatorics.SimpleGraph.TreeOrder
lake exe axioms --module PaperLib.Combinatorics.SimpleGraph.PTreedepthColoring
lake exe axioms --module Papers.arxiv_2511_10230
```
