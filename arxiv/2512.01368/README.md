# Future Cover of a Sofic Shift (`arXiv:2512.01368v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Klaus Thomsen, *On the future cover of a sofic shift* (`arXiv:2512.01368v4` `v4`, compiled source `futurecover3.tex`, lines `1–1901` through `\end{document}`; uncompiled post-`\end{document}` lines are excluded), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Every compiled definition, construction, lemma, proposition, theorem, corollary, and concrete example in `futurecover3.tex:1–1901` is formalized faithfully on canonical `Mathlib` and `PaperLib` carriers.

## Source & Attribution

* **Title**: *On the future cover of a sofic shift*
* **Author / Creator**: Klaus Thomsen
* **Journal / Venue**: `arXiv math.DS` (2026) (`arXiv:2512.01368v4`, updated `2026-11-17`)
* **Source URL**: <https://arxiv.org/abs/2512.01368>
* **Copyright**: Copyright © 2026 Klaus Thomsen (retained by the author under CC BY 4.0)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Warranty Disclaimer**: Provided as-is without warranties of any kind (see CC BY 4.0 §5 at
  <https://creativecommons.org/licenses/by/4.0/legalcode#s5>).
* **Adaptation & Non-Endorsement Notice**: This directory (and its exported root module
  [`Papers/arxiv_2512_01368.lean`](Papers/arxiv_2512_01368/)) contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original preprint above.
  Modifications consist of translating mathematical definitions, statements, and proofs into Lean 4
  and documenting the formalization. No endorsement of this adaptation by the original author is
  implied.

## Canonical Upstream Modules

The formalization states all results on shared symbolic-dynamics and hyperspace carriers imported
from `Mathlib` and `PaperLib`:

* `PaperLib.Dynamics.SymbolicDynamics.LabeledGraph`: labeled graphs, walks, homomorphisms,
  isomorphisms, hereditary subgraphs, edge shifts, presented shifts, right-resolvingness,
  word/vertex follower sets, and follower separation.
* `PaperLib.Dynamics.SymbolicDynamics.GraphComponents`: positive-length paths, recurrent
  communicating components, terminal/source components, and strongly connected graphs.
* `PaperLib.Dynamics.SymbolicDynamics.FollowerSetGraph`: merged graphs (`[H]`),
  follower-set graphs, and finiteness for sofic shifts.
* `PaperLib.Dynamics.SymbolicDynamics.RightClosing`: backward/forward asymptoticity, unstable
  sets, right-closing factor maps, delay recoding, and fiber cardinality bounds.
* `PaperLib.Dynamics.SymbolicDynamics.FischerPresentation`: synchronizing/magic words, minimal
  right-resolving presentations (two-sided Fischer cover), uniqueness, and doubly transitive points.
* `PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov` & `MarkovTrace`: edge transition
  matrices, SFT Markov shifts, and topological transitivity/mixing criteria.
* `PaperLib.Topology.Hyperspace.Vietoris`: `NonemptyCompacts` hyperspace topology and induced
  maps.

## Module Map

All declarations live in `namespace Papers.arxiv_2512_01368`, re-exported by
[`Papers/arxiv_2512_01368.lean`](Papers/arxiv_2512_01368/):

| Module | Paper Scope (`futurecover3.tex`) | Key Formalized Contents |
| :--- | :--- | :--- |
| [`Regularity.lean`](Papers/arxiv_2512_01368/Regularity.lean) | §2.1–§2.2, Lemma `\label{27e-09-25}` | `lemma_05_05_25x`, `rayFollowerSet`, `lemma_27e_09_25`, `IsRegularVertex`, `IsRegularGraph`, `lemma_31_08_25x`, `Subshift.IsRegularPoint`, `regularRays`, `lemma_02_09_25x`, `lemma_12_09_25b`, `lemma_02_09_25bx`. |
| [`RegularityExamples.lean`](Papers/arxiv_2512_01368/RegularityExamples.lean) | §2.2 Examples & Lemma `\label{12-09-25b}` sharpness | `exNonRegularGraph` & `exNonRegularGraph_witness_mem_rayFollowerSet`, `evenZeroShiftGraph` (`0`-even shift), `evenNonSyncGraph`, `counterexNonRRGraph` & `lemma_12_09_25b_counterexample`, `evenFutureGraph` (Fig. `\label{11-09-25cx}`). |
| [`FutureCover.lean`](Papers/arxiv_2512_01368/FutureCover.lean) | §2.3 Future cover `\mathbb{K}(Y)` | `FutureCoverVertex`, `FutureCoverEdge`, `futureCoverGraph`, `alphaMap`, `futureCoverLabelMap`, `lemma_04_09_25f`, `lemma_02_10_24fx`, `lemma_04_09_25h`, `lemma_11_09_25g`, `lemma_12_09_25j`, `lemma_11_09_25ix`, `cor_12_09_25`, `lemma_02_09_25dx`. |
| [`KriegerTheorem.lean`](Papers/arxiv_2512_01368/KriegerTheorem.lean) | §2.4 Krieger's theorem | `isRegularPoint_iff_of_subshiftEquiv`, `thm_Krieger` (`\label{Krieger}` + `\eqref{24-11-24x}`), `lemma_03_02_25ax`, `futureCoverConjugacy` API. |
| [`TerminalComponent.lean`](Papers/arxiv_2512_01368/TerminalComponent.lean) | §2.5 Terminal component & `\mathbb{F}(Y)` | `lemma_01_10_25`, `lemma_01_10_25a` (`IsFollowerSeparated` & `IsMagicWord`), `prop_29_09_25bx`, `lemma_30_09_25a`, `cor_30_09_25x`, `cor_30_09_25b` & `cor_30_09_25bx`. |
| [`UniversalCovers.lean`](Papers/arxiv_2512_01368/UniversalCovers.lean) | §3.1 & §3.3 Universal properties & `H_{reg}` | `prop_25_09_25`, `cor_29_09_25`, `cor_02_10_25c`, `lemma_20_11_25f`, `cor_19_10_25a`, `regularVertices`, `regularSubgraph` (`H_{reg}`), `prop_16_10_25e`. |
| [`MinimalCovers.lean`](Papers/arxiv_2512_01368/MinimalCovers.lean) | §3.2 Cover characterizations | `prop_20_11_25`, `lemma_21_06_26` (dense doubly transitive points), `prop_20_11_25a` & `prop_20_11_25a_of_sft`, `lemma_17_11_25g`, `lemma_17_11_25h`, `Subshift.IsRegularCode`, `prop_18_11_25a`, `lemma_18_11_25b`, `prop_20_11_25ax`. |
| [`UniversalCoverExamples.lean`](Papers/arxiv_2512_01368/UniversalCoverExamples.lean) | §3.1–§3.2 Examples `\label{03-10-25d}`, `\label{04-10-25}` | `exNonRegularFutureGraph`, `evenZeroShiftGraph_isRegularGraph`, `evenFutureGraph_equiv_futureCover` (Fig. `\label{11-09-25cx}`), `evenFutureGraph_not_factor_through_evenZeroShift`. |
| [`FollowerSetExamples.lean`](Papers/arxiv_2512_01368/FollowerSetExamples.lean) | §3.3 Example `\label{16-10-25}` / Fig. `\label{16-10-25c}` | `ex16MinimalGraph` (incl. `ex16MinimalGraph_presentedShift_isTopologicallyMixing`), `ex16FollowerGraph` (`≃ followerSetGraph`), non-regularity of vertex `5` (`10`), `ex16_futureCover_equiv_regularSubgraph`. |
| [`NonFactoringExamples.lean`](Papers/arxiv_2512_01368/NonFactoringExamples.lean) | §3.2 Prop. `\label{18-11-25a}` sharpness | Essential right-resolving witness `exNonFactorRRGraph` and `exists_rightResolving_not_factor_through_futureCover` showing `Subshift.IsRegularCode` cannot be omitted. |
| [`SubsetGraph.lean`](Papers/arxiv_2512_01368/SubsetGraph.lean) | §4.1–§4.2 Hyperspace & `H''` | `phiSharp`, `FiberCompacts`, `piSharp`, `fiberEquiv`, `lemma_25_06_25ax`, `subsetGraph` (`H''`), `subsetConjugacy`, `lemma_23_06_25dyx`, `subsetLiftEquiv`, `cor_17_11_25`. |
| [`SubsetSection.lean`](Papers/arxiv_2512_01368/SubsetSection.lean) | §4.2 Multiplicity & `β_H` | `componentMultiplicity`, `componentEdgeSet`, `spliceFrom`, `fiberPreimage`, `betaMap`, `lemma_28_12_25d` (source component closure), `lemma_28_12_25d_subset_closure_range`. |
| [`SubsetCanonicity.lean`](Papers/arxiv_2512_01368/SubsetCanonicity.lean) | §4.2 Strongly canonical `H'` | `asymptoticComponents`, `canonicalSubsetVertices`, `canonicalSubsetGraph` (`H'`), `betaCanonical`, `canonicalLabelMap`, `dense_backwardAsymptotic_canonicalSubsetGraph`, `canonicalLiftEquiv`, `thm_31_10_25hx`, `eq_30_10_25d`. |
| [`CanonicalCovers.lean`](Papers/arxiv_2512_01368/CanonicalCovers.lean) | §4.2 Covers `\mathbb{K}'(Y)` & `\mathbb{F}'(Y)` | `futureCanonicalGraph`, `futureCanonicalLabelMap`, `thm_20_01_26m`, `fischerCoverGraph`, `fischerCanonicalGraph`, `fischerCanonicalLabelMap`, `thm_20_01_26n`, `thm_20_01_26n_of_minimal`, even-shift concrete witnesses. |
| [`EvenShiftCanonicalExamples.lean`](Papers/arxiv_2512_01368/EvenShiftCanonicalExamples.lean) | §4.2 Even-shift comparison (`Ex \label{evenshift}`) | Canonical subset model helpers, `evenZeroCanonicalModel`, `evenFutureCanonicalModel` (with `not_mem_canonicalSubsetVertices_evenFutureGraph_ab_c`), `evenShift_four_covers_pairwise_nonEquiv`, `evenShift_four_covers_pairwise_nonConjugate`, `evenShift_four_covers_not_coverIsomorphic`. |

## Minor Source Conventions and Clarifications

* **Even-shift polarity**: Thomsen uses the `0`-even shift (even runs of `0` between `1`s), formalized as `evenZeroShiftGraph` alongside the conjugacy `evenZeroShiftEquiv` to the `1`-even shift `evenShiftGraph` from `FischerPresentation`.

## Formalization Notes

None.
