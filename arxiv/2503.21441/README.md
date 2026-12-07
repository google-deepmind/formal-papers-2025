# A Tolerant Independent Set Tester (`arXiv:2503.21441`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Cameron Seth, *A Tolerant Independent Set Tester*
(`arXiv:2503.21441`). All compiled definitions, lemmas, theorems, and the Remark 3 lower-bound
construction are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Tolerant Independent Set Tester*
- **Author(s)**: Cameron Seth
- **Copyright**: Copyright © 2025 Cameron Seth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21441 (`arXiv:2503.21441v1`); arXiv:2503.21441
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2503_21441.lean`](Papers/arxiv_2503_21441/) — top-level re-export umbrella.
- [`Defs.lean`](Papers/arxiv_2503_21441/Defs.lean) — induced edge counts, `higherDegSet`, `subgraphEdgeDensity`,
  `HasRhoIndepSet`, `IsClose`, `IsEpsFar` (bridged to `Cslib.DenseGraphTesting.editDist` and
  `Cslib.DenseGraphTesting.IsFar`), `StepOp`, `Fingerprint`, `mrr`, and Algorithms 1 & 2
  (`fingerprintGen`, `containerGen`).
- [`Chernoff.lean`](Papers/arxiv_2503_21441/Chernoff.lean) — Hoeffding convex domination
  (`sum_powersetCard_le_sum_pi_of_convex`), hypergeometric MGF and Chernoff bound
  (`hypergeometric_chernoff`, `lem:chernoff`), hypergeometric Chebyshev lower tail
  (`hypergeometric_chebyshev_lower`), and the canonical-tester bridge
  (`acceptProb_canonicalTester_eq_powersetCard`) to `Cslib.DenseGraphTesting.canonicalTester`.
- [`InitialContainment.lean`](Papers/arxiv_2503_21441/InitialContainment.lean) — `degree_threshold_existence_ln` and
  `degree_threshold_existence` (`lem:degreeThresholdExistence`), `mrr_lower_bound`
  (`eqn:weakGCLProgress1`), `step_progress_of_chooseBestStep`, `fingerprintGen_final_edgeCount_le`,
  `post_threshold_bounds`, and `weak_containment` (`lem:weakContainment`).
- [`Revision.lean`](Papers/arxiv_2503_21441/Revision.lean) — `revision_lemma` (`lem:revision`).
- [`Container.lean`](Papers/arxiv_2503_21441/Container.lean) — `graph_container_lemma` (`lem:GCL`).
- [`TesterHelpers.lean`](Papers/arxiv_2503_21441/TesterHelpers.lean) — `tolerantIndepSetDecision`,
  `completeness_bad_count_le`, `card_filter_fingerprints_le`, and
  `card_powersetCard_superset_inter_ge_le`.
- [`TolerantTester.lean`](Papers/arxiv_2503_21441/TolerantTester.lean) — `tolerant_independent_set_tester`
  (`thm:tolerantTester` + Remark 1 `2/3` vs `1/3` bounds) and
  `tolerant_independent_set_tester_nonvacuous`.
- [`RegularCounting.lean`](Papers/arxiv_2503_21441/RegularCounting.lean) — `d_regular_isEpsFar` and
  `counting_sparse_subgraphs_regular` (`thm:countingSparseSubgraphs`).
- [`RegularLowerBound.lean`](Papers/arxiv_2503_21441/RegularLowerBound.lean) — `disjointCompleteBipartite`,
  `disjointCompleteBipartite_isRegularOfDegree`, and
  `disjointCompleteBipartite_sparse_subgraphs_lower_bound` (`rem:countSparseSubgraphsExample`),
  plus `graph_container_lemma_nonvacuous` and `counting_sparse_subgraphs_regular_nonvacuous`.

## Paper-to-Lean Map

All declarations live in `namespace Papers.arxiv_2503_21441`.

| Source item (`main.tex`) | Lean declaration |
| :--- | :--- |
| `ρ`-IndepSet, `ε`-close, `ε`-far (`main.tex:130-141`) | `HasRhoIndepSet`, `IsClose`, `IsEpsFar`, `isEpsFar_of_cslib_isFar`, `isClose_hasRhoIndepSet_iff`, `isEpsFar_hasRhoIndepSet_iff` |
| Triviality for `ε ≥ ρ² / 2` (`main.tex:160`) | `not_isEpsFar_hasRhoIndepSet_of_ge` |
| Theorem 1 (`thm:tolerantTester`, `main.tex:162-165`, `324-390`) & Remark 1 (`main.tex:392-395`) | `tolerant_independent_set_tester` |
| Definition 1 (`def:fingeprint`, `main.tex:211-218`) | `StepOp`, `Fingerprint`, `Fingerprint.IsOn`, `Fingerprint.verts` |
| Lemma 1 (`lem:GCL`, `main.tex:222-233`, `733`) | `graph_container_lemma` |
| Theorem 2 (`thm:countingSparseSubgraphs`, `main.tex:269-273`, `832-877`) | `counting_sparse_subgraphs_regular` |
| Notations: `S_{↑v}`, edge density (`main.tex:287-295`) | `inducedEdgeCount`, `higherDegSet`, `subgraphEdgeDensity` |
| Lemma 2 (`lem:chernoff`, `main.tex:300-308`) | `hypergeometric_chernoff` |
| Definition 2 (`def:MRR`, `main.tex:491-495`) | `stepThreshold`, `stepRatio`, `mrr` |
| Algorithm 1 (`alg:Fingerprint`, `main.tex:499-520`) | `applyOp`, `chooseBestStep`, `fingerprintLoop`, `fingerprintGen` |
| Algorithm 2 (`alg:Container`, `main.tex:522-541`) | `containerAt`, `containerGen` |
| Lemma 3 (`lem:degreeThresholdExistence`, `main.tex:559-563`) | `degree_threshold_existence` |
| Lemma 4 (`lem:weakContainment`, `main.tex:578-587`) | `weak_containment` |
| Lemma 5 (`lem:revision`, `main.tex:664-674`) | `revision_lemma` |
| `d`-regular farness claim (`main.tex:836-839`) | `d_regular_isEpsFar` |
| Remark 3 (`rem:countSparseSubgraphsExample`, `main.tex:880-892`) | `disjointCompleteBipartite`, `disjointCompleteBipartite_isRegularOfDegree`, `disjointCompleteBipartite_sparse_subgraphs_lower_bound` |

## Upstream Reuse

- `Mathlib`: `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.IsRegularOfDegree`,
  `SimpleGraph.interedges`, `ConvexOn`.
- `PaperLib`: `PaperLib.Combinatorics.SimpleGraph.Container` (`SimpleGraph.inducedDeg`).
- `TauCeti`: `TauCeti.Probability.Distributions.Hypergeometric` (`hypergeometricMeasure`,
  `hypergeometricWeight`, expectation and variance identities) and `TauCeti.Data.Finset.Powerset`
  (`Finset.card_filter_powersetCard_card_inter`).
- `CslibFrontier` / `Cslib`: `CslibFrontier.Computability.PropertyTesting.DenseGraph` (`editDist`,
  `IsFar`, `canonicalTester`, `acceptProb`, `isQueryBounded_canonicalTester`),
  `Cslib.ProbOracleComp.IsQueryBounded`, and `CslibFrontier.Probability.PMF.Uniform`.

## Implementation Notes

- **Integer rounding (`main.tex:328` footnote)**: The source paper omits explicit floor notation
  for `ρ n` and `ρ s`. Here `HasRhoIndepSet G ρ` uses subset cardinality `⌊ρ * n⌋₊`, and in
  `tolerant_independent_set_tester` the sampled witness size is `⌊(1 - ε / (8 ρ²)) ρ s⌋₊`, which
  yields completeness `≥ 89/100 > 2/3` and soundness `≤ 1/8 < 1/3` in a single canonical sample
  using `lem:chernoff` and a hypergeometric Chebyshev tail bound.
- **Explicit Remark 3 constants**: In `disjointCompleteBipartite_sparse_subgraphs_lower_bound`,
  using minor-half size `⌊d / (128 k)⌋₊` and major-half size `> d / 4` makes every constructed
  subgraph satisfy `subgraphEdgeDensity G J ≤ (1 / k) * (d / n)` with injectivity across copies
  and yields the explicit lower bound `2 ^ ((n / 2) * (1 + 1 / (2 d) + (1 / 256) log₂(128 k) / k))`.
