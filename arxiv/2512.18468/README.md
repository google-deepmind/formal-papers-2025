# A Cop–Robber Game on Metric Graphs (`arXiv:2512.18468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuous-time zero-visibility cop–robber pursuit–evasion game on
metric graphs studied by Daniel Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`).

## Source & Attribution

- **Title**: *A cop–robber game on metric graphs*
- **Authors**: Daniel Berend and Michael D. Boshernitzan
- **Copyright**: Copyright © 2025 Daniel Berend and Michael D. Boshernitzan (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2512.18468](https://arxiv.org/abs/2512.18468), formalized from
  version `arXiv:2512.18468v1` (2025-12-20, `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind as set
  forth in Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2512_18468/`, the
  re-export module `Papers/arxiv_2512_18468.lean`, and the companion documentation files `README.md`
 constitute an AI-generated formalization adapted from `arXiv:2512.18468v1` by
  translating the paper's definitions, theorems, propositions, lemmas, remarks, and proofs into
  formal Lean 4 declarations. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

Every definition, theorem, proposition, lemma, benchmark example, and formalizable mathematical
remark in the compiled LaTeX source of `arXiv:2512.18468v1` is formalized inside
`namespace Papers.arxiv_2512_18468` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using no external megatheorems and no conditional assumptions on the proved results:

- **Metric graph carrier**: Compact metric graphs (including multigraphs with parallel edges and
  self-loops) are represented directly on the shared `MetricGraph V BEdge Ray` carrier equipped with
  its intrinsic shortest-path metric `MetricSpace G.Point` (`PaperLib.Analysis.MetricGraph`).
- **Critical cop speed**: `Papers.arxiv_2512_18468.CriticalSpeed` models achieved critical speeds
  $s$ (`CriticalSpeed.exact s`) and unachieved infimal thresholds $s^+$ (`CriticalSpeed.plus s`)
  with the linear order $s_1 < s_1^+ < s_2$ for $s_1 < s_2$, and
  `Papers.arxiv_2512_18468.criticalSpeed` assigns
  $s^*(G) \in \mathrm{WithTop}(\mathrm{CriticalSpeed})$.
- **Open conjecture**: The authors' conjecture in Section 2 that $s^*(S_k) = (2k - 3)^+$ for every
  $k \ge 3$ and positive edge-length assignment $\boldsymbol{\ell}$ is recorded as the `Prop`
  predicate `Papers.arxiv_2512_18468.StarCriticalSpeedConjecture`; none of the proved theorems
  assume it.

## Section-to-Module Mapping

| Source section (`arXiv:2512.18468v1`) | Module | Formalized contents |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 2 setup | `Papers/arxiv_2512_18468/Defs.lean` | Compactness characterization (`compactSpace_point_iff_isCompactGraph`), `CriticalSpeed` linear order, `IsCopStrategy`, `IsRobberStrategy`, `Captures`, `IsWinningStrategy`, `IsWinningTime`, `HasWinningSpeed`, `criticalSpeed`, isometric/combinatorial invariance, disconnectedness evasion (`not_exists_continuous_capture_of_not_preconnectedSpace`), point benchmark $s^*(\mathcal{T}_0) = 0$ (`criticalSpeed_trivialTree`), and path benchmark $s^*(\mathcal{I}_L) = 0^+$ (`criticalSpeed_segmentGraph`). |
| Section 1 cycle benchmark, Section 2 subdivision note & Section 3 | `Papers/arxiv_2512_18468/Structural.lean` | Leaf-edge shortening monotonicity $s^*(G') \le s^*(G)$ (`shortenLeafEdge`, `criticalSpeed_shortenLeafEdge_le`, `criticalSpeed_attachLeafSegment_mono`), uniform scaling invariance $s^*(cG) = s^*(G)$ (`scaleEdges`, `criticalSpeed_scaleEdges`), interior edge subdivision invariance (`criticalSpeed_subdivideEdge`), and exact cycle critical speed $s^*(\mathcal{C}_L) = 1^+$ (`criticalSpeed_cycleGraph`). |
| Section 2 & Section 4 setup | `Papers/arxiv_2512_18468/StarBasic.lean` | $k$-star metric graph `starGraph`, $1$-Lipschitz arm coordinates `starArmCoord`, path specializations $s^*(S_1) = s^*(S_2) = 0^+$ (`criticalSpeed_starGraph_one`, `criticalSpeed_starGraph_two`), open `StarCriticalSpeedConjecture`, growth root $\lambda > 1$ (`starGrowthRoot`), and single-arm excursion estimates (`starExcursion`, `excursion_outward_stay_and_bound`, `excursion_full_arm_clear_or_capture`). |
| Section 2 & Section 4 main bound | `Papers/arxiv_2512_18468/Stars.lean` | Cyclic active-arm selector `starActiveArm`, one-iteration free-zone expansion (`starGraph_one_iteration_expansion`), periodic bi-infinite geometric schedule (`starGeometricSchedule`, `starGeometricSchedule_expansion_or_capture`), $3$-star clearing schedule (`starThreeClearSchedule`), and $s^*(S_k) \le (2k - 3)^+$ for $k \ge 3$ (`hasWinningSpeed_starGraph_of_gt`, `criticalSpeed_starGraph_le`). |
| Section 2 & Section 5 comb coordinates | `Papers/arxiv_2512_18468/CombBasic.lean` | Comb (centipede) metric graph `combGraph` ($k$-vertex backbone with $k$ attached leaves), unit comb `combUnitGraph`, local $3$-star inclusion/projection (`combStarIncl`, `combStarProj`), and endpoint $1$-Lipschitz coordinates (`combInitCoord`, `combFinalCoord`). |
| Section 2 & Section 5 comb strategy | `Papers/arxiv_2512_18468/Combs.lean` | Iterative $3$-star clearing along the comb backbone and existence of positive edge lengths with $s^*(B_k, \boldsymbol{\ell}) \le 3^+$ for $k \ge 3$ (`hasWinningSpeed_combUnitGraph_of_three_lt`, `criticalSpeed_combUnitGraph_le`, `exists_combGraph_criticalSpeed_le_three_plus`). |
| Section 5 double-tree covering walk | `Papers/arxiv_2512_18468/CoveringWalk.lean` | Total bounded-edge length `totalEdgeLength`, walk vertex/edge incidence and loop splicing (`Walk.visitsVertex`, `Walk.usesEdge`, `Walk.spliceAt`), double-tree closed covering walk of length $2\Lambda$ (`exists_covering_closed_walk`), speed-$s$ walk trajectory `walkCurve`, and arbitrary-start closed covering curve of length $\le 2\Lambda$ (`exists_covering_curve_from`). |
| Section 2 & Section 5 finiteness proof | `Papers/arxiv_2512_18468/Finiteness.lean` | Vertex-collar distance and tent projection (`collarDist`, `collarStarProj`, `collarStarIncl`), local vertex-collar clearing at speed $s_0 > 2k_v + 1$ (`exists_vertex_collar_clear_loop`), two-stage pursuit with $\alpha$-speedup, finiteness of the critical speed $s^*(G) < \infty$ (`exists_hasWinningSpeed`, `criticalSpeed_ne_top`, `criticalSpeed_lt_top`), and unconditional existence of an optimal strategy (`exists_winningSpeed_and_isOptimalStrategy`). |
| Section 2 & Section 5 optimality proofs | `Papers/arxiv_2512_18468/OptimalStrategy.lean` | Existence of time-optimal winning strategies and closedness $\mathcal{T} = [T_0, \infty)$ (`exists_isOptimalStrategy`, `winningTimes_eq_Ici`, `posWinningTimes_eq_Ici`), unit-circle strict pre-horizon capture (`exists_isOptimalStrategy_strict_capture_cycleGraph`), endpoint-pinned strict-partition characterization of `totalVariation`, maximal-speed theorem $V_f = s T_0$ and constant-speed parameterization (`totalVariation_eq_mul_of_isOptimalStrategy`, `hasConstantSpeedOnWith_of_isOptimalStrategy`), and zero Lebesgue time spent at any point (`volume_preimage_singleton_eq_zero_of_isOptimalStrategy`). |
| Paper re-export | `Papers/arxiv_2512_18468.lean` | Public re-export of all nine modules above. |
