# Hindrance from a Wasteful Common Independent Set (`arXiv:2501.04342v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Attila Joó, *Hindrance from a wasteful common independent set* (`arXiv:2501.04342v3`, `quasi_hindrance.tex`), proving **Theorem 1.2** (`Papers.arxiv_2501_04342.isHindered_of_cRank_lt`): for any two finitary matroids $M$ and $N$ on a common ground set $E$ and any common independent set $I \in \mathcal{I}(M) \cap \mathcal{I}(N)$, if $r(M / I) < r(N / I)$ in cardinal rank, then $(M, N)$ is hindered.

## Formalization Notes

Source examined: Attila Joó, *Hindrance from a wasteful common independent set* (`arXiv:2501.04342v3`, `quasi_hindrance.tex`).

1. **Section 3.3, Claim 3.6 (`\label{clm: base exchange path}`, `quasi_hindrance.tex:536`) and Lemma 3.8 (`\label{lem: base exchange path sequence}`, `quasi_hindrance.tex:589-591`)**:
   - **Note**: In Lemma 3.8 (`arXiv:2501.04342v3`, `quasi_hindrance.tex:589-591`), $B_M^\xi$ and $B_N^\xi$ are literally described as being obtained from $B_M$ and $B_N$ by adding the tails and deleting the heads of the arcs in $A(\mathcal{P}) \cap D(B_M)$ and in $A(\mathcal{P}) \cap D(B_N)$ respectively (similarly, Claim 3.6 line 536 writes parenthetically "(applying $D(B_N)$ instead of $D(B_M)$)"). Under this literal $N$-side rule (`applyArcsLeft N B_N ...`), $B_N^\xi$ need not be a base of $N$, even for a single path of length $3$.
   - **Counterexample witness (`Papers.arxiv_2501_04342.lemma38_literal_counterexample` in `Papers/arxiv_2501_04342/TransfiniteExchange.lean`)**: Take $E = \{0, 1, 2, 3\}$ with $M$ the rank-2 partition matroid having parallel pairs $\{0, 2\}$ and $\{1, 3\}$, $N$ the rank-2 rational vector matroid with $v(0) = (1,0)$, $v(1) = (0,1)$, $v(2) = v(3) = (1,1)$, and bases $B_M = B_N = \{0, 1\}$. Then $P_0 = [2, 0, 3, 1]$ is a single shortcut-free directed path in $D_{(M, N)}(B_M, B_N)$ (with $(2, 0), (3, 1) \in D_M(B_M)$ and $(0, 3) \in D_N^{-1}(B_N)$). However, $A(\mathcal{P}) \cap D_N(B_N) = \{(2, 0), (3, 1)\}$ as well, so adding tails and deleting heads along $A(\mathcal{P}) \cap D_N(B_N)$ yields $\{2, 3\}$, which is dependent in $N$ ($v(2) = v(3)$).
   - **Formalization**: As already specified in the body of Section 3.3 (`quasi_hindrance.tex:522-523`), in the proof of Claim 3.6 (`quasi_hindrance.tex:546`), and in the later uses in Claims 4.14 and 4.17 (`quasi_hindrance.tex:993-994, 1004`), the $N$-side operation adds the heads and deletes the tails of the arcs in $A(\mathcal{P}) \cap D_N^{-1}(B_N)$ (`applyArcsRight N B_N ...`, equivalently `applyArcsLeft N B_N (revDigraph ...)`). With this operation, Claim 3.6, Claim 3.7, and Lemma 3.8 hold in full (`isBase_applyArcs_path`, `induceDigraph_applyArcs_eq`, `isBase_applyArcs_seq`, `induceDigraph_applyArcs_seq_eq`).

## Source & Attribution

- **Title**: *Hindrance from a wasteful common independent set*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2025 Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04342 (`arXiv:2501.04342v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, observation, claim, lemma, corollary, and theorem in `quasi_hindrance.tex` (Sections 1–4) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.
- The hindrance predicates (`Matroid.IsWaveSet`, `Matroid.IsHindrance`, `Matroid.IsHindered`) and the wasteful hindrance conjecture (`Matroid.WastefulHindranceConjecture`) are imported from `PaperLib.Combinatorics.InfiniteMatroid.Hindrance`; `Papers.arxiv_2501_04342.isHindered_iff_exists_indep_not_spanning` verifies equivalence with the paper's `M`-independence-free phrasing, and `Papers.arxiv_2501_04342.wastefulHindranceConjecture` settles `Matroid.WastefulHindranceConjecture`. The introductory open conjecture recalled in Section 1 (Conjecture 1.1; Aharoni–Ziv 1998, Conjecture 3.3) is not assumed by any theorem here (see `Matroid.hasWaveCondition_of_not_isHindered` in `PaperLib.Combinatorics.InfiniteMatroid.Hindrance` and `Matroid.AharoniZivHallConjectureFor` in `PaperLib.Combinatorics.InfiniteMatroid.HallConjecture`).
- One minor source discrepancy in the literal $N$-side exchange phrasing of Claim 3.6 / Lemma 3.8 is amended via `applyArcsRight` (`D_N⁻¹(B_N)`), with counterexample `Papers.arxiv_2501_04342.lemma38_literal_counterexample` documented in `## Formalization Notes`.
- All paper-specific declarations live inside `namespace Papers.arxiv_2501_04342` on canonical `Mathlib` and `PaperLib` carriers (`Matroid α`, `Matroid.cRank`, `Matroid.contractTo`, `Matroid.IsHindrance`, `Matroid.IsHindered`, `Order.IsStationary`, `Cardinal.IsRegular`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_04342.Preliminaries` | §§2.1, 2.3, 4.1 (countable) | `IsDeltaSystem`, `exists_isStationary_preimage_singleton_of_lt`, `fodor_nonstationary_iUnion`, `exists_mem_fundCircuit_of_isCircuit`, `StrongCircuitElimination`, `IsScrawl`, `ofStrongCircuitElimination`, `isHindrance_of_delete_contract`, `isHindered_of_delete_contract`, `isHindered_iff_exists_indep_not_spanning`, `aug_path_or_bipartition`, `isHindered_of_cRank_le_aleph0` |
| `Papers.arxiv_2501_04342.KeyLemma` | §§2.1 (Fact 2.1), 3.1–3.2 | `not_isStationary_iUnion`, `unique_isCircuit_sdiff_singleton_of_indep`, `fundCircuit_exchange`, `exists_isCircuit_sdiff_finset_of_le`, `exists_deltaSystem_isCircuit_of_inter_lt` |
| `Papers.arxiv_2501_04342.AuxDigraph` | §§2.2, 3.3 (Claims 3.6–3.7) | `auxDigraph`, `revDigraph`, `pairDigraph`, `IsDirPath`, `ShortcutFree`, `exists_shortcutFree_subpath`, `exchangeSeqCircuitSet`, `applyArcsLeft`, `applyArcsRight`, `exists_isExchangeSeq_of_shortcutFree_path`, `exists_isExchangeSeq_right_of_shortcutFree_path`, `isBase_applyArcs_path`, `induceDigraph_applyArcs_eq` |
| `Papers.arxiv_2501_04342.TransfiniteExchange` | §3.3 (Lemma 3.8) | `isBase_applyArcs_seq`, `induceDigraph_applyArcs_seq_eq`, `lemma38_literal_counterexample` |
| `Papers.arxiv_2501_04342.Popularity` | §§4.1–4.2 | `exists_maximal_common_indep`, `cRank_contract_eq_add_cardinalMk`, `exists_regular_reduction_of_cRank_lt`, `IsBPath`, `IsBPathSystem`, `IsPopular`, `exists_bPathSystem_forall_isPopular`, `strongCircuitElimination_circuits_union_popular`, `popularityMatroid`, `isScrawl_popularityMatroid_of_isPopular` |
| `Papers.arxiv_2501_04342.BadEdges` | §4.3 | `badEdgesStep`, `badEdgesSeq`, `badEdges`, `closure_popularity_outNeighbors_sdiff_badEdges`, `badEdges_subset_closure_right`, `isBasis_right_inter_badEdges`, `isBase_contract_badEdges`, `not_exists_bPathSystem_pathTer_subset_badEdges`, `card_bPathSystem_meet_badEdges_lt`, `card_inter_badEdges_lt_of_sdiff`, `card_petals_inter_badEdges_lt` |
| `Papers.arxiv_2501_04342.PathSequence` | §4.4 (part 1) | `ValidPathSeq`, `ValidPathSeq.ter_injective`, `ValidPathSeq.pairwiseDisjoint_listVertices`, `ValidPathSeq.len_lt_ord_succ`, `exists_maximal_validPathSeq`, `ValidPathSeq.snoc`, `card_validPathSeq_lt` |
| `Papers.arxiv_2501_04342.MainTheorem` | §4.4 (part 2) & §1 | `isBase_delete_badEdges_union_ter`, `applyArcsRight_seq_inter_badEdges`, `hindranceSet_subset_applyArcsRight`, `contract_badEdges_indep_hindranceSet`, `not_contract_badEdges_spanning_hindranceSet`, `isBase_delete_badEdges_hindranceSet`, `isHindrance_of_regular_reduction`, `isHindered_of_cRank_lt`, `wastefulHindranceConjecture` |
| `Papers.arxiv_2501_04342` | All | Root module re-exporting all eight paper modules |
