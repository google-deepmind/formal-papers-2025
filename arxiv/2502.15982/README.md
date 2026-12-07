# Hunting a Rabbit: Complexity, Approximability and Some Characterizations (`arXiv:2502.15982`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Walid Ben-Ameur, Harmender Gahlawat, and
Alessandro Maddaloni, *"Hunting a rabbit: complexity, approximability and some characterizations"*
(`arXiv:2502.15982`, `mainTCS.tex`).

## Source & Attribution

- **Title**: *Hunting a rabbit: complexity, approximability and some characterizations*
- **Author(s)**: Walid Ben-Ameur, Harmender Gahlawat, Alessandro Maddaloni
- **Copyright**: Copyright © 2026 Walid Ben-Ameur, Harmender Gahlawat, Alessandro Maddaloni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15982 (`arXiv:2502.15982v2`); DOI: https://doi.org/10.1016/j.tcs.2026.115946; Theoretical Computer Science (Rank #230)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Complete coverage**: Every compiled definition, construction, lemma, proposition, theorem, and
  corollary from `mainTCS.tex` and its supporting figures
  (`ReductionRestricted.pdf`, `reduc2.pdf`, `forbid.pdf`, `BC.pdf`) is formalized inside
  `namespace Papers.arxiv_2502_15982`.
- **Repaired source discrepancy**: One repairable prose-vs-figure discrepancy in the source text
  (Proposition 4.1's prose vs. Figure 2 in `mainTCS.tex:306`) is documented with a formal
  counterexample, sharp repair, and full downstream proofs in [Formalization Notes](#formalization-notes), alongside
  two minor proof-prose typos (`mainTCS.tex:206`, `mainTCS.tex:651`).

---

## Shared `PaperLib` & `TauCeti` Foundations

### Newly Added `PaperLib` Modules

- [`PaperLib/Computability/Complexity/VertexBisection/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/VertexBisection/Defs.lean):
  Balanced vertex separators (`SimpleGraph.IsBalancedVertexSeparator`), vertex bisection number
  (`SimpleGraph.vertexBisectionNum`), exact formulas for edgeless and complete graphs,
  isomorphism invariance, decision language `Computability.vertexBisectionLanguage`, and
  unconditional membership in `Computability.InNP` (`vertexBisectionLanguage_inNP`).
- [`PaperLib/Computability/Complexity/VertexBisection/NPComplete.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/VertexBisection/NPComplete.lean):
  Polynomial-time many-one reduction from `Computability.independentSetLanguage` to
  `Computability.vertexBisectionLanguage`, proving unconditional NP-completeness
  (`Computability.vertexBisectionLanguage_isNPComplete`).

### Key Reused `PaperLib` / `TauCeti` Modules

- `PaperLib.Combinatorics.Digraph.{Basic,Boundary}` (`Digraph`, `Digraph.outImage`,
  `SimpleGraph.toDigraph`)
- `PaperLib.Combinatorics.SimpleGraph.KonigEgervary` (`SimpleGraph.matchingNum`,
  `SimpleGraph.IsBipartite.matchingNum_eq_vertexCoverNum`)
- `PaperLib.Computability.Complexity.{PolynomialTime,KarpReduction,CookLevin,IndependentSet,ThreePartition}`
  (`ComputableInPolyTime`, `PolyTimeManyOneReducible`, `InP`, `InNP`, `IsNPHard`, `IsNPComplete`,
  `threeSATLanguage`, `threePartitionLanguage`, `independentSetLanguage`)
- `TauCeti.Combinatorics.Digraph.Menger` (`Digraph.exists_paths_vertexSeparator_card_eq`,
  `TauCeti.ArrowWalk`, `TauCeti.ReachableAvoiding`)

---

## Module Map

| Module | Paper Section / Results | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2502_15982.lean`](Papers/arxiv_2502_15982/) | Barrel re-export | Publicly imports all 20 paper modules |
| [`Defs.lean`](Papers/arxiv_2502_15982/Defs.lean) | §2: Game model, escape walks, hunting numbers, $K_n$, $K_n^\circ$ | `rabbitTerritory`, `IsWinningStrategy`, `IsBoundedWinningStrategy`, `not_isWinningStrategy_iff_exists_escapeWalk`, `huntingNumber`, `restrictedHuntingNumber`, `boundedHuntingNumber`, `huntingNumber_completeLoopedGraph`, `huntingNumber_completeGraph` |
| [`Constructions.lean`](Papers/arxiv_2502_15982/Constructions.lean) | §2–5: Graph operations & complexity languages | `bipartiteLift`, `loopedCliqueLift`, `simpleCliqueLift`, `digraphJoin`, `layeredDigraph`, `stCutNum`, `restrictedHuntingLanguage`, `digraphHuntingLanguage`, `simpleHuntingLanguage`, `bipartiteHuntingLanguage`, `boundedHuntingLanguage`, `boundedHuntingFixedLanguage` |
| [`GraphOperations.lean`](Papers/arxiv_2502_15982/GraphOperations.lean) | §2–3: Non-decontamination, lifts, joins, clique-paths | `noDecontamination_of_lt_restrictedHuntingNumber`, `huntingNumber_bipartiteLift`, `huntingNumber_loopedCliqueLift`, `huntingNumber_simpleCliqueLift`, `huntingNumber_digraphJoin_bounds`, `cliquePathGraph`, `huntingNumber_cliquePathGraph_join_self` |
| [`PolyHelpers.lean`](Papers/arxiv_2502_15982/PolyHelpers.lean) | Complexity plumbing | Paper-local `ComputableInPolyTime` combinators & graph encoding helpers |
| [`StrictThreePartition.lean`](Papers/arxiv_2502_15982/StrictThreePartition.lean) | §4.1: Strict list 3-Partition reduction | `StrictThreePartitionInstance`, `strictThreePartitionLanguage`, `polyTimeManyOneReducible_threeSAT_strictThreePartition` |
| [`RestrictedHardness.lean`](Papers/arxiv_2502_15982/RestrictedHardness.lean) | §4.1: Proposition 4.1 (`P:hard`) & erratum counterexample | `threePartitionToRestrictedHunting_mem_iff`, `restrictedHuntingLanguage_isNPHard`, `restrictedHardnessProseGraph_counterexample` |
| [`ComplexityAndApproximation.lean`](Papers/arxiv_2502_15982/ComplexityAndApproximation.lean) | §4.2: Proposition 4.2 (`pro:loop`), Theorem 4.3 (`th:main`) | `prop42Digraph`, `huntingNumber_prop42Digraph_eq_iff`, `digraphHuntingLanguage_isNPHard`, `bipartiteHuntingLanguage_isNPHard`, `simpleHuntingLanguage_isNPHard` |
| [`Inapproximability.lean`](Papers/arxiv_2502_15982/Inapproximability.lean) | §4.2: Theorems 4.4 (`th:add`) and 4.5 | `theorem44_additive_approx_upper`, `theorem44_additive_approx_abs`, `theorem45_dense_isNPHard`, `theorem45_dense_exact_alg`, `theorem45_sparse_bipartite_isNPHard`, `theorem45_sparse_simple_isNPHard`, `theorem45_sparse_exact_alg` |
| [`BipartiteAlgorithm.lean`](Papers/arxiv_2502_15982/BipartiteAlgorithm.lean) | §5.1: Polytime bipartite recognition & 2-coloring | `inP_isBipartite`, `exists_polyTime_bipartition` |
| [`UnitMaxFlow.lean`](Papers/arxiv_2502_15982/UnitMaxFlow.lean) | §5.1–5.2: Deterministic polytime unit max-flow/min-cut | `IsUnitFlow`, `unitFlowValue_le_unitSTCutCap`, `exists_polyTime_unitMaxFlow_minCut` |
| [`ExactVertexBisection.lean`](Papers/arxiv_2502_15982/ExactVertexBisection.lean) | §5.1: Lemma 5.2 (Exact Vertex Bisection) | `IsExactVertexBisection`, `exactVertexBisectionNum`, `vertexBisectionNum_eq_min_exactVertexBisectionNum`, `exactVertexBisectionLanguage_isNPHard` |
| [`BisectionStableSeparator.lean`](Papers/arxiv_2502_15982/BisectionStableSeparator.lean) | §5.1: Lemma 5.4 (Bisection Stable Separator) | `IsBisectionStableSeparator`, `bisectionStableSeparatorNum`, `bssLanguage`, `evbToBSS_mem_iff` |
| [`TwoStepHunting.lean`](Papers/arxiv_2502_15982/TwoStepHunting.lean) | §5.1: Lemmas 5.2–5.4, Props 5.5–5.6, Cor 5.7 equality | `two_mul_boundedHuntingNumber_two_eq`, `exactVertexBisectionLanguage_isNPComplete`, `bssLanguage_isNPComplete`, `boundedHuntingFixedLanguage_two_isNPComplete`, `boundedHuntingNumber_two_inequalities`, `IsBipartite.boundedHuntingNumber_two_eq` |
| [`FixedParamHunting.lean`](Papers/arxiv_2502_15982/FixedParamHunting.lean) | §5: Observation 5.1 | `boundedHuntingNumber_fixed_const_inP`, `boundedHuntingNumber_two_le_const_inP` |
| [`BoundedTimeComplexity.lean`](Papers/arxiv_2502_15982/BoundedTimeComplexity.lean) | §5.2: Lemma 5.8 & Prop 5.9 equivalence | `isBoundedWinningStrategy_reverse`, `isBoundedWinningStrategy_three_reverse`, `boundedHuntingNumber_sum_completeGraph_three_iff` |
| [`BoundedTimeNPComplete.lean`](Papers/arxiv_2502_15982/BoundedTimeNPComplete.lean) | §5.2: Prop 5.9, Lemma 5.10 (`lplus2`), Obs `(*)`, Thm 5.11 | `boundedHuntingFixedLanguage_three_isNPComplete`, `gadgetT`, `gadgetT_outImage_eq_univ`, `boundedHuntingNumber_sum_gadgetT_add_two_iff`, `boundedHuntingFixedLanguage_isNPComplete`, `boundedHuntingLanguage_isNPComplete`, `boundedHuntingPolyBoundLanguage_isNPComplete` |
| [`LayeredCutApproximation.lean`](Papers/arxiv_2502_15982/LayeredCutApproximation.lean) | §5.2: Proposition 5.12 bounds & tightness | `isLayeredSTCut_iff_not_reachableAvoiding`, `stCutNum_eq_sSup_internallyDisjointPaths`, `boundedHuntingNumber_le_stCutNum_le_mul`, `completeGraph_three_two_separation`, `pathGraph_three_two_tightness` |
| [`PolyTimeAlgorithms.lean`](Papers/arxiv_2502_15982/PolyTimeAlgorithms.lean) | §5.1–5.2: Cor 5.7 (`InP`) & Prop 5.12 (`InP`) | `exists_polyTime_bipartite_boundedHuntingTwo`, `bipartiteHuntingFixedTwoLanguage_inP`, `exists_polyTime_stCutNum`, `stCutLanguage_inP` |
| [`OneHunterSimple.lean`](Papers/arxiv_2502_15982/OneHunterSimple.lean) | §3 / §6: 1-hunterwin simple graphs & `4n` round bound | `spiderThree`, `huntingNumber_toDigraph_le_one_iff`, `huntingNumber_toDigraph_eq_zero_iff`, `huntingNumber_toDigraph_eq_one_iff` |
| [`OneHunterLoops.lean`](Papers/arxiv_2502_15982/OneHunterLoops.lean) | §6: 1-hunterwin graphs with optional loops (`H₁–H₄`) | `HasTwoConnectedLoops`, `forbidH1`–`forbidH4`, `HasForbiddenOneHunterSubgraph`, `huntingNumber_le_one_iff_not_hasForbidden`, `huntingNumber_eq_one_iff_not_hasForbidden`, `loopedPathThree` |

---

## Verification

On the frozen commit, the paper barrel and newly added `PaperLib` modules satisfy:

```bash
lake build \
  PaperLib.Computability.Complexity.VertexBisection.Defs \
  PaperLib.Computability.Complexity.VertexBisection.NPComplete
lake exe runLinter --no-build \
  PaperLib.Computability.Complexity.VertexBisection.Defs \
  PaperLib.Computability.Complexity.VertexBisection.NPComplete
lake exe module-system 'Papers.arxiv_2502_15982' \
  PaperLib.Computability.Complexity.VertexBisection.Defs \
  PaperLib.Computability.Complexity.VertexBisection.NPComplete
lake exe axioms --module 'Papers.arxiv_2502_15982' \
  PaperLib.Computability.Complexity.VertexBisection.Defs \
  PaperLib.Computability.Complexity.VertexBisection.NPComplete
```

## Formalization Notes

This file records discrepancies identified while formalizing
`mainTCS.tex` (`arXiv:2502.15982`, DOI
`10.1016/j.tcs.2026.115946`). The substantive prose discrepancy in Proposition 4.1 is repairable,
paired with a formal counterexample proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and followed by a complete formalization of the repaired statement and all
downstream results.

---

### 1. Proposition 4.1 (`\label{P:hard}`, `mainTCS.tex:306`): Prose Adjacency vs. Figure 2

- **Source location**: `mainTCS.tex:306` vs. Figure 2
  (`ReductionRestricted.pdf`).
- **Discrepancy**: In the prose construction of the graph $G$ from a Strict 3-Partition instance,
  `mainTCS.tex:306` states that each block $X'_i$ is fully connected to $U$ and omits edges between
  $X'_i$ and $Y$. By contrast, Figure 2 (`ReductionRestricted.pdf`) connects each $X'_i$ to $Y$ and
  connects $Y$ to $U$, with no direct edges between $X'_i$ and $U$.
- **Formal counterexample**: Under the literal prose graph (`restrictedHardnessProseGraph`), the
  claimed equivalence $h_S(G) \le \beta$ for positive Strict 3-Partition instances fails already on
  the valid positive instance `[2, 2, 2]` ($m = 1$, $\beta = 6$).
  - Theorem: `Papers.arxiv_2502_15982.restrictedHardnessProseGraph_counterexample`
    (`Papers/arxiv_2502_15982/RestrictedHardness.lean`), proving
    `[2, 2, 2] ∈ strictThreePartitionLanguage` together with
    `6 < restrictedHuntingNumber (restrictedHardnessProseGraph [2, 2, 2]).toDigraph ...`.
- **Resolution & downstream formalization**: Adopting the Figure 2 adjacency ($X'_i$ fully joined
  to $Y$, $Y$ fully joined to $U$, and no $X'_i$–$U$ edges) yields the exact equivalence
  `threePartitionToRestrictedHunting_mem_iff` and proves Proposition 4.1
  (`restrictedHuntingLanguage_isNPHard`) as well as all downstream results in Section 4.2
  (`ComplexityAndApproximation.lean`, `Inapproximability.lean`).

---

### 2. Minor Proof-Prose Typos (Statements Valid as Written)

- **`mainTCS.tex:206`** (Lemma 3.2): In the proof of the bipartite lift
  equality $h(B_G) = h(G)$, the reverse direction writes $h(B_G) \le h(G)$ where $h(G) \le h(B_G)$
  is proved and required (`Papers.arxiv_2502_15982.huntingNumber_bipartiteLift` in
  `GraphOperations.lean`).
- **`mainTCS.tex:651`** (Theorem 6.1): In the $H_4$ forward case of the
  1-hunterwin characterization with loops, the 3-spider walk is written `xx'a_1b'_2` where
  `xx'a_1b'_1` is intended (`Papers.arxiv_2502_15982.not_isAcyclic_or_not_free_bipartiteLift_iff`
  and `huntingNumber_le_one_iff_not_hasForbidden` in `OneHunterLoops.lean`).
