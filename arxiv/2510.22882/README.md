# Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Amit Joshi, *"Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge"* (`arXiv:2510.22882`).

All theorems, algorithmic invariants, sharp upper and lower bounds, non-vacuity witnesses, and formal refutations are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge*
- **Author(s)**: Amit Joshi
- **Copyright**: Copyright © 2025 Amit Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22882 (`arXiv:2510.22882v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization verifies the core definitions, data structure, algorithm, and correctness results of `arXiv:2510.22882` under standard Lean axioms:

- **Problem setup & canonical co-ranking (Sections 1 & 3)**: Extended sentinel values (`±∞`), lexicographic tie-breaking `(v, t)`, existence and uniqueness of the canonical co-rank vector, and global merge-partitioning properties.
- **Addressable indexed binary heap (Section 4, Algorithm 1)**: Computable min-heap (and order-dual max-heap) with `O(1)` `peek`, `O(log m)` `insert` and `updateKey`, and `O(m)` (`3m + 1` words) auxiliary space.
- **Multi-way co-ranking algorithm & Theorem 1 (Section 5, Algorithm 2)**: Computable water-filling initialization, halving loop, invariant preservation, clean termination (never triggering the degenerate `Δ = 0` branch), and convergence to the unique canonical co-rank vector.
- **Local extremal optimality (Section 5, Lemma 1)**: Unconditional proof that any extremal unit transfer `(p, q)` minimizes the next-step imbalance potential `Φ` among all feasible unit transfers.
- **Valid complexity bounds (Section 6)**: Per-list `O(log n_t)` halving bound, `O(log m)` heap sift swaps per round, `O(m)` (`9m + 2` words) space, sharp round upper bound `∑_{t : n_t > 0} (1 + ⌈log_2 n_t⌉) ≤ m (1 + ⌈log_2 N⌉)`, and total heap work `O((m + ∑_t log(n_t + 1)) log m)`.

Two literal claims in the source preprint do not hold in full generality and are formally refuted under standard Lean axioms (detailed below in **Formalization Notes**): the literal transfer-reordering claim of **Lemma 2** (`main.tex:264-268`), and the uniform-in-`(m, N)` complexity bounds $T = \mathcal{O}(\log(\sum_{t=1}^m n_t))$ rounds and $\mathcal{O}(\log(\sum_t n_t)\log m)$ total time of **Section 6** (`main.tex:316-333`, also stated in the Abstract `main.tex:55`, Introduction `main.tex:86-93`, and Conclusion `main.tex:353`). Theorem 1 itself does not depend on either claim and is proved unconditionally.

## Formalization Notes

- **Lemma 2 (Exchange of transfer order, `main.tex:264-268`, `arXiv:2510.22882`)**: The literal statement asserts that in any sequence of feasible unit transfers that strictly decreases `Φ`, executing an extremal transfer `(p, q)` earlier than a non-extremal transfer `(u, v)` preserves feasibility and never worsens intermediate values of `Φ`. Our three disproof theorems show that this fails both when `(p, q)` is extremal only at the later state — where it may be infeasible initially (`Papers.arxiv_2510_22882.lemma_exchange_order_refuted_dynamic_infeasible`) or strictly increase intermediate `Φ` on strictly distinct sequences (`Papers.arxiv_2510_22882.lemma_exchange_order_refuted_dynamic_worsens_phi`) — and when `(p, q)` is extremal at both the initial and final states (`(0, 2)` extremal at both `i_0` and `i_2`), where every permutation placing `(p, q)` first can strictly increase `Φ` at step 2 (`Papers.arxiv_2510_22882.lemma_exchange_order_refuted_static_worsens_phi`). The underlying greedy insight is recovered cleanly in two sharp results: `Papers.arxiv_2510_22882.adjacent_extremal_exchange` (for two adjacent steps when `(p, q)` is extremal at the start) and `Papers.arxiv_2510_22882.greedy_extremal_sequence_optimal` (global `k`-step optimality of greedy extremal trajectories over all feasible unit-transfer sequences, proved via prefix/suffix multiset counting). No downstream results in the formalization depend on Lemma 2 (Theorem 1 is proved independently via `halvingPotential`).
- **Section 6 complexity analysis (`main.tex:316-333`, Abstract `main.tex:55`, Introduction `main.tex:86-93`, Conclusion `main.tex:353`, `arXiv:2510.22882`)**: While each individual list `t` can be the limiting side of a halving update at most `O(log n_t)` times (`Papers.arxiv_2510_22882.init_listPotential_le`), each round only halves the available slack/headroom of one limiting list among `m`, so the sum `∑_t (Ub[t] - Lb[t])` need not shrink geometrically and indeed remains constant (`2 * k * 2^r`) in round 1 of `adversarialFamily k r` (`Papers.arxiv_2510_22882.sumBoundWidth_no_geometric_decay`). Consequently, aggregating across `m` lists gives `∑_{t : n_t > 0} (1 + ⌈log_2 n_t⌉)` rounds (`Papers.arxiv_2510_22882.coRankRounds_le_roundBudget`), which is tight up to a constant factor of `2` as shown by `Papers.arxiv_2510_22882.adversarialFamily_rounds_ge` (`k(r + 1) ≤ coRankRounds` on `m = 2k` strictly sorted lists of length `2^r`). For fixed `m`, this recovers `O(log(∑_t n_t))` rounds (`Papers.arxiv_2510_22882.coRankRounds_le_m_mul_clog`), whereas uniformly in `(m, N)` the round count can be `Ω(m)` even for unit-length lists (`Papers.arxiv_2510_22882.complexity_log_sum_rounds_refuted`, `Papers.arxiv_2510_22882.complexity_log_sum_log_m_refuted`). The uniform-in-`(m, N)` runtime bound $\mathcal{O}(\log(\sum_t n_t) \log m)$ (`main.tex:55, 92, 324, 330, 353`) was not formalized as it depends on the refuted round bound, and is replaced by the tight upper bounds `Papers.arxiv_2510_22882.coRankRounds_le_roundBudget`, `Papers.arxiv_2510_22882.coRankRounds_le_m_mul_clog`, `Papers.arxiv_2510_22882.coRankHeapSwaps_le_roundBudget`, and `Papers.arxiv_2510_22882.coRankHeapSwaps_le_m_mul_clog`.
- **Theorem 1 proof sketch (`main.tex:288`, `arXiv:2510.22882`)**: The proof sketch for Theorem 1 remarks that `Φ(i)` strictly decreases at each step of Algorithm 2. Because Algorithm 2 moves `Δ = min(⌈(i_p - Lb[p])/2⌉, ⌈(Ub[q] - i_q)/2⌉)` units in a single round rather than a single unit, a halving jump can overshoot the optimal frontier and strictly increase `Φ` (`Papers.arxiv_2510_22882.phi_strictly_increases_in_alg_step`, where `L = ![[0, 0, 10], [5, 100, 100]]`, `K = 3` moves `Φ` from `5` to `100` in round 1). Theorem 1 itself is unaffected and is proved unconditionally via `halvingPotential`, which strictly decreases by at least `1` at every round.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_22882` | Status |
| :--- | :--- | :--- |
| Section 3: Feasibility, sentinels, `Φ(i)`, canonical co-rank (`L123-159`) | `ExtVal`, `BoundaryKey`, `IsFeasible`, `IsValidCoRank`, `IsCanonicalCoRank`, `imbalancePotential`, `canonicalCoRank_isCanonical`, `IsCanonicalCoRank.unique`, `IsValidCoRank.prefix_le_suffix` | Proved |
| Section 4 / Algorithm 1: Indexed heap (`L162-179`) | `IndexedMinHeap`, `IndexedMinHeap.insertWithCost_spec`, `IndexedMinHeap.updateKeyWithCost_spec`, `IndexedMinHeap.WellFormed.peek_isMin`, `IndexedMinHeap.buildWithCost_spec` | Proved |
| Section 5 / Algorithm 2: Multi-way co-ranking (`L187-238`) | `waterFill`, `waterFill_isFeasible`, `CoRankState`, `initCoRankStateWithCost_spec`, `coRankStep`, `coRankStep_spec_of_ne`, `multiWayCoRankExec`, `multiWayCoRank` | Proved |
| Lemma 1: Local extremal optimality (`L248-253`) | `lemma_local_extremal_optimality` | Proved |
| Lemma 2: Exchange of transfer order (`L264-268`) | `lemma_exchange_order_refuted_dynamic_infeasible`, `lemma_exchange_order_refuted_dynamic_worsens_phi`, `lemma_exchange_order_refuted_static_worsens_phi`; repairs `adjacent_extremal_exchange`, `greedy_extremal_sequence_optimal` | Refuted (with sharp repairs) |
| Theorem 1: Convergence and validity (`L279-282`) | `theorem_convergence_and_validity`, `multiWayCoRank_valid_frontier` (proof-sketch `Φ`-overshoot note: `phi_strictly_increases_in_alg_step`) | Proved |
| Section 6: Per-list shrinking, per-round heap cost, `O(m)` space (`L313-315, 322-325, 332`) | `init_listPotential_le`, `coRankRounds_le_roundBudget`, `coRankRounds_le_m_mul_clog`, `coRankHeapSwaps_le_of_rounds`, `coRankHeapSwaps_le_roundBudget`, `coRankHeapSwaps_le_m_mul_clog`, `coRankState_space_linear` | Proved |
| Section 6: Uniform `O(log(∑ n_t))` rounds, `O(log(∑ n_t) log m)` time, geometric decay of `∑(Ub - Lb)` (`L316-333, 55, 86-93, 353`) | `adversarialFamily_rounds_ge`, `complexity_log_sum_rounds_refuted`, `complexity_log_sum_log_m_refuted`, `sumBoundWidth_no_geometric_decay` | Refuted (tight bounds proved) |
| Joint non-vacuity witnesses | `witness_theorem_convergence_and_validity`, `witness_lemma_local_extremal_optimality`, `witness_indexedMinHeap` | Proved |

## Module Overview

- `Papers/arxiv_2510_22882.lean`: Root export module re-exporting all five submodules.
- `Papers/arxiv_2510_22882/Defs.lean`: Extended sentinel values `ExtVal`, lexicographic `BoundaryKey`, `IsFeasible`, `IsValidCoRank`, `IsCanonicalCoRank`, canonical construction `canonicalCoRank`, separation lemma `canonical_separation`, uniqueness, and merge-partitioning multiset theorems.
- `Papers/arxiv_2510_22882/IndexedHeap.lean`: Addressable binary min-heap `IndexedMinHeap` implementing Algorithm 1 with full layout and heap-order invariants, `O(1)` `peek`, `O(log m)` `insert` and `updateKey` swap bounds, and `O(m)` space.
- `Papers/arxiv_2510_22882/Algorithm.lean`: Water-filling initialization, Algorithm 2 state and transition `coRankStep`, `CoRankInvariant`, `halvingPotential` termination proof, fuel independence, and Theorem 1 (`theorem_convergence_and_validity`).
- `Papers/arxiv_2510_22882/Exchange.lean`: Unit transfers, Lemma 1 (`lemma_local_extremal_optimality`), sharp adjacent and global greedy exchange theorems, three formal refutations of Lemma 2's literal reordering claim, and the `Φ`-overshoot counterexample for the Theorem 1 proof sketch.
- `Papers/arxiv_2510_22882/Complexity.lean`: Sharp Section 6 upper bounds, `adversarialFamily` and exact `k(r + 1)` round lower bound, refutations of uniform `O(log(∑ n_t))` rounds, `O(log(∑ n_t) log m)` runtime, and geometric decay of `∑(Ub - Lb)`, plus concrete 3-sequence non-vacuity witnesses.
