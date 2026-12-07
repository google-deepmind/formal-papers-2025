# Source-Oblivious Broadcast (`arXiv:2503.04511`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre Fraigniaud and Hovhannes A. Harutyunyan,
*"Source-Oblivious Broadcast"* (`arXiv:2503.04511`). All compiled theorems,
propositions, corollaries, facts, and remarks in `main.tex`
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Source-Oblivious Broadcast*
- **Author(s)**: Pierre Fraigniaud, Hovhannes A. Harutyunyan
- **Copyright**: Copyright © 2025 Pierre Fraigniaud, Hovhannes A. Harutyunyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04511 (`arXiv:2503.04511v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2503_04511` and are re-exported by
[`Papers/arxiv_2503_04511.lean`](Papers/arxiv_2503_04511/).

- [`Defs.lean`](Papers/arxiv_2503_04511/Defs.lean): Standard telephone-model broadcast protocols
  (`BroadcastProtocol`, `broadcastTimeFrom`, `broadcastTime`, valued in `ℕ∞`),
  fully-adaptive source-oblivious universal list schemes (`UniversalListScheme`,
  `faBroadcastTimeFrom`, `faBroadcastTime`), isomorphism invariance, subgraph monotonicity,
  the universal `⌈log₂ |V|⌉` doubling lower bound, prefix-skipping dynamics lemmas, and the
  leading-ones count `leadingOnes` (`L(n)`).
- [`Preliminaries.lean`](Papers/arxiv_2503_04511/Preliminaries.lean): Proof of Proposition 1 (`b_fa(G) ≤ 2 · min_s b(G, s)`),
  its Corollary (`b_fa(G) ≤ 2 · b(G)`), and Proposition 2 (the infinite family `twoOddCycles k` of
  two odd cycles `C_{2k+1}` glued at one vertex, achieving `b(G_k) = 2k + 1 < 2k + 2 ≤ b_fa(G_k)`).
- [`BroadcastGraphs.lean`](Papers/arxiv_2503_04511/BroadcastGraphs.lean): Proof of Theorem 1 via hypercubes
  (`SimpleGraph.hypercubeGraph` from `PaperLib.Combinatorics.SimpleGraph.HammingGraph`) and
  partial hypercubes (`partialHypercubeGraph n`), establishing `n`-node fully-adaptive broadcast
  graphs of maximum degree `≤ ⌈log₂ n⌉` and at most `(n / 2) · ⌈log₂ n⌉` edges, plus
  `b_fa(K_n) = ⌈log₂ n⌉`.
- [`BinomialTrees.lean`](Papers/arxiv_2503_04511/BinomialTrees.lean): Bitstring encoding of binomial trees `B_d`
  (`binomRoot`, `binomDim`, `binomChild`, `binomParent`, `binomDepth`, `binomRank`) and
  upward-closed leaf truncation `inTrunc`.
- [`MinBroadcastGraphs.lean`](Papers/arxiv_2503_04511/MinBroadcastGraphs.lean): Proof of Fact 1
  (`binomialSubtree_informed`), Theorem 2 (`exists_sparse_faBroadcastGraph` with explicit edge
  bound `≤ 3 · n · L(n)` and `exists_faBroadcastGraph_edge_bound` in `O(n · L(n))` form),
  the §1.3 Remark on linear-edge broadcast graphs (`exists_linear_faBroadcastGraph_of_range`),
  and a concrete non-vacuity witness (`mbgGraph_eleven_witness`) on `n = 11`.

## Mapping of Paper Results

| Paper result (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_04511` |
| :--- | :--- |
| Theorem 1 (`\label{theo:BG}`, L117–119) | `exists_faBroadcastGraph`, `faBroadcastTime_completeGraph`, `faBroadcastTime_hypercubeGraph`, `faBroadcastTime_partialHypercubeGraph` |
| Theorem 2 (`\label{theo:MBG}`, L127–129) | `exists_faBroadcastGraph_edge_bound`, `exists_sparse_faBroadcastGraph`, `faBroadcastTime_mbgGraph`, `card_edgeFinset_mbgGraph_le` |
| Remark (§1.3, L131–136) | `exists_linear_faBroadcastGraph_of_range`, `leadingOnes_eq_one_of_range` |
| Proposition 1 (`\label{prop:2b}`, L171–174) | `faBroadcastTime_le_two_mul_iInf_broadcastTimeFrom` |
| Corollary (§2, L193–195) | `faBroadcastTime_le_two_mul_broadcastTime` |
| Proposition 2 (`\label{prop:lafamille}`, L199–201) | `exists_infinite_family_broadcastTime_lt_faBroadcastTime`, `broadcastTime_twoOddCycles`, `two_mul_add_two_le_faBroadcastTime_twoOddCycles`, `broadcastTime_lt_faBroadcastTime_twoOddCycles` |
| Fact 1 (`\label{basic-remark}`, L309–311) | `binomialSubtree_informed` (with ground witness `mbgGraph_eleven_witness`) |

## Upstream Reuse

- `PaperLib.Combinatorics.SimpleGraph.HammingGraph`: `SimpleGraph.hypercubeGraph` and
  `SimpleGraph.card_edgeFinset_hypercubeGraph` (used directly as the canonical hypercube graph
  carrier for power-of-2 broadcast graphs and the ambient graph for partial hypercubes).
- `Mathlib`: `SimpleGraph`, `SimpleGraph.induce`, `SimpleGraph.Iso`, `ENat`, `Nat.clog`,
  `Nat.log`, and `Nat.digits`.
