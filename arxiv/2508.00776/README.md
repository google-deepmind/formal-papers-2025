# From Dynamic Programs to Greedy Algorithms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dieter van Melkebeek, *From Dynamic Programs to Greedy Algorithms* (`arXiv:2508.00776`).

All definitions, algorithms, theorems, and non-vacuity witnesses are formalized in `namespace Papers.arxiv_2508_00776` and proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering Sections 1–5 of the paper:

1. **Interval Scheduling (Sections 2.1–2.3):** weighted dynamic programming (Algorithms 1–2), the Bellman-expansion derivation of the earliest-finish-time-first greedy algorithm for unit values (Algorithm 3), and exact subinstance-count analyses for ESTF (`≤ n + 1`), an exponential-blowup order (Figure 1, `≥ 2^m`), and EFTF (upper bound `≤ n(n+1)/2 + 1` and Figure 2 lower bound `≥ m(m+1)/2`).
2. **Knapsack (Section 3):** weighted 0/1 knapsack dynamic programming, Bellman-expansion derivation of the lightest-weight-first greedy algorithm for unit values (Algorithm 4), and equivalence with the longest feasible sorted prefix.
3. **Shortest Paths & Dijkstra's Algorithm (Sections 4.1–4.2):** finite weighted digraphs with real edge lengths, Definition 1 (`+∞` / `-∞` / finite minimum), simple shortest paths via cycle cutting, prefix principle of optimality, Bellman equations, recursive Bellman expansion into Type (a)/(b)/(c) terms, pigeonhole elimination of Type (c) and domination of Type (b) under nonnegative weights, the greedy cut equation, priority-queue key equivalence, and full iterative Dijkstra distance and shortest-path-tree correctness.
4. **Abstract Monotonicity Framework (Section 5):** the relational commutativity condition $S \circ \beta \subseteq \beta \circ R$ and its inductive optimality guarantee for greedy algorithms.

## Source & Attribution

- **Title**: *From Dynamic Programs to Greedy Algorithms*
- **Author(s)**: Dieter van Melkebeek
- **Copyright**: Copyright © 2025 Dieter van Melkebeek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00776 (`arXiv:2508.00776v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [Papers/arxiv_2508_00776.lean](Papers/arxiv_2508_00776/): top-level umbrella re-exporting all six submodules.
- [IntervalScheduling.lean](Papers/arxiv_2508_00776/IntervalScheduling.lean): Sections 2.1–2.2 (problem definitions, Bellman equations, Algorithms 1–3, Bellman-to-greedy derivation, and non-vacuity witness).
- [IntervalSchedulingOrders.lean](Papers/arxiv_2508_00776/IntervalSchedulingOrders.lean): Sections 2.1 and 2.3 (subinstance-count upper and lower bounds for ESTF, Figure 1 bad order, and EFTF / Figure 2).
- [Knapsack.lean](Papers/arxiv_2508_00776/Knapsack.lean): Section 3 (0/1 and unit-value knapsack DP, repaired Bellman rewrite and literal counterexample, Algorithm 4, longest-prefix characterization, and non-vacuity witness).
- [ShortestPaths.lean](Papers/arxiv_2508_00776/ShortestPaths.lean): Sections 4 and 4.1 (weighted digraph walks, Definition 1, cycle-cutting existence of simple shortest paths, prefix optimality, and Bellman equations).
- [Dijkstra.lean](Papers/arxiv_2508_00776/Dijkstra.lean): Section 4.2 (recursive Bellman expansion, Type (a)/(b)/(c) decomposition, cut equation, priority-queue key equivalence, full iterative Dijkstra algorithm, shortest-path tree reconstruction, and non-vacuity witnesses).
- [Monotonicity.lean](Papers/arxiv_2508_00776/Monotonicity.lean): Section 5 (relational monotonicity condition `S ○ β ⊆ β ○ R`, hierarchy of greedy properties, inductive optimality, and non-vacuity witness).

## Statement Correspondence

All declarations below live under `namespace Papers.arxiv_2508_00776` and correspond to compiled `main.tex` (`arXiv:2508.00776`).

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| §2 Weighted Interval Scheduling (`L156-171`) | `intervalSet`, `IsCompatible`, `intervalValue`, `intervalOptSubset` | Half-open intervals `Set.Ico (s i) (f i)` |
| §2.1 ESTF subproblem structure (`L174-184`) | `IsDPSubinstance`, `isDPSubinstance_estf_is_suffix`, `dpSubinstances_card_le_estf` | At most `n + 1` distinct subinstances under ESTF |
| Fig. 1 Bad ordering `≥ 2^m` (`L186-200`) | `badOrderStart`, `badOrderFinish`, `badOrder_valid`, `badOrder_subinstance_mem`, `badOrder_dpSubinstances_card_ge` | `2m`-interval family yielding `≥ 2^m` subinstances |
| Eq. `eq:is:OPT` & `eq:is:next` (`L202-214`) | `intervalOpt`, `nextInterval`, `nextInterval_le_iff`, `nextInterval_mono_finish` | `OPT(i)` and `next(i)` on ESTF-sorted intervals |
| Eq. `eq:is:bellman` (`L216-225`) | `intervalOpt_bellman` | Bellman recurrence for weighted interval scheduling |
| Algorithm 1 `alg:is` (`L227-244`) | `intervalDPTable`, `intervalDPValue`, `intervalDPTable_eq_opt`, `intervalDPValue_correct` | Bottom-up DP table with `Tuple.sort` ESTF ordering |
| Algorithm 2 `alg:is:retrieval` (`L246-267`) | `intervalDPRetrieveSorted`, `intervalDPRetrieve`, `intervalDPRetrieveSorted_correct`, `intervalDPRetrieve_correct` | Top-down optimal compatible subset retrieval |
| Eq. `eq:is:bellman:rewritten` (`L278-281`) | `unitIntervalOpt_bellman_rewritten` | Unit-value specialization of Bellman recurrence |
| Eq. `eq:is:expanded`, `eq:is:special`, `eq:is:monotone` (`L282-289`) | `unitIntervalOpt_expanded`, `unitIntervalOpt_extract_one`, `unitIntervalOpt_monotone_step` | Recursive expansion and monotonicity in `next(j)` |
| Eq. `eq:is:arg` & `eq:is:star` (`L290-296`) | `unitIntervalOpt_eq_one_add_next_of_min_next`, `unitIntervalOpt_eq_one_add_next_of_min_finish` | Minimum `next(j)` and earliest-finish-time optimality |
| Algorithm 3 `alg:uis` (`L297-311`) | `greedyIntervalScheduleSorted`, `greedyIntervalSchedule`, `greedyIntervalScheduleSorted_correct`, `greedyIntervalSchedule_correct` | Proved directly from the Bellman-expansion lemmas |
| §2.3 EFTF upper bound (`L314-319`) | `eftfParamSubset`, `isDPSubinstance_eftf_form`, `dpSubinstances_card_le_eftf` | At most `n(n+1)/2 + 1` distinct subinstances under EFTF |
| Fig. 2 EFTF lower bound (`L320-346`) | `eftfLowerStart`, `eftfLowerFinish`, `eftfLower_monotone_finish`, `eftfTargetSubset_reachable`, `eftfLower_dpSubinstances_card_ge` | `2m`-interval EFTF family yielding `≥ m(m+1)/2` subinstances (see Formalization Notes on caption) |
| §3 Knapsack & `eq:ks:OPT` (`L350-370`) | `IsKnapsackFeasible`, `knapsackOptSubset`, `knapsackOpt`, `knapsackOpt_antitone_idx`, `knapsackOpt_monotone_cap` | Nonnegative integer weights `w_i ∈ ℕ`, capacity `W ∈ ℕ`, and real values `v_i` |
| Eq. `eq:ks:bellman` & DP (`L371-380`) | `knapsackOpt_bellman`, `knapsackDPTable`, `knapsackDPTable_eq_opt`, `knapsackDPRetrieve`, `knapsackDPRetrieve_correct` | Bellman recurrence, DP table, and retrieval |
| Eq. `eq:ks:bellman:rewritten` (`L390-392`) | `unitKnapsackOpt_bellman_rewritten`, `unitKnapsack_bellman_literal_counterexample` | Repaired `OPT(i+1, w - w_i)` + literal counterexample (see Formalization Notes) |
| Eq. `eq:ks:expanded` & monotonicity (`L394-403`) | `unitKnapsackOpt_expanded`, `unitKnapsackOpt_expanded_empty`, `unitKnapsackOpt_monotone_chain_succ`, `unitKnapsackOpt_monotone_chain`, `unitKnapsackOpt_eq_one_add_of_min_weight` | Expansion and lightest-weight optimality |
| Algorithm 4 `alg:uks` & longest prefix (`L404-418`) | `greedyKnapsackSorted`, `greedyKnapsack`, `greedyKnapsackSorted_correct`, `greedyKnapsack_correct`, `greedyKnapsackSorted_eq_longest_prefix` | Loop index increment `i ← i + 1` restored per `L418` |
| Def. 1 `distance` (`L424-432`) | `DigraphWalk`, `walkLength`, `IsShortestWalk`, `dist`, `dist_eq_top_iff`, `dist_eq_bot_iff`, `dist_eq_coe_iff` | Exact 3-case `+∞` / `-∞` / finite minimum on finite digraphs |
| §4 Simple shortest paths & prefix optimality (`L444-446`) | `IsSimpleWalk`, `exists_simple_walk_le`, `exists_simple_shortestWalk`, `isShortestWalk_prefix` | Cycle cutting and prefix principle of optimality |
| Eq. `eq:sssp:bellman:d` (`L451-454`) | `dist_bellman`, `dist_bellman_attained` | Bellman equations for all `t ≠ s` in finite digraphs |
| §4.2 Recursive Bellman expansion (`L473-483`) | `bellmanExpand`, `bellmanExpand_eq_dist`, `typeATerms`, `typeBTerms`, `typeCTerms`, `bellmanExpand_eq_inf_abc` | Proved for all expansion levels `k ≥ 1` |
| §4.2 Type (b) & Type (c) elimination (`L484-488`) | `typeC_not_simple`, `typeB_ge_typeA`, `dist_eq_inf_typeAB` | Holds for all levels `k ≥ |V| - 1` under nonnegative lengths |
| Eq. `eq:sssp:greedy` & PQ key `λ(v)` (`L489-495`) | `dijkstra_min_cut_eq`, `dijkstra_greedy_step`, `pqKey`, `iInf_pqKey_eq_iInf_dist` | Cut minimization and priority-queue equivalence |
| §4.2 Iterative Dijkstra & tree (`L446, 462-495`) | `DijkstraResult`, `dijkstra`, `dijkstra_settled_iff`, `dijkstra_dist_eq`, `dijkstra_pred_spec`, `dijkstraWalk`, `dijkstraWalk_spec`, `dijkstraWalk_prefix_consistent` | Exact distances and prefix-consistent simple shortest paths |
| §5 Monotonicity `eq:rel` (`L497-515`) | `BetterGlobal`, `betterGlobal_iff`, `IsLocallyOptimal`, `IsGreedyPrefix`, `BestGlobal`, `GreedyPrefixOptimal`, `BetterGlobal.toBestGlobal`, `BestGlobal.toGreedyPrefixOptimal`, `greedyPrefix_exists_ge`, `greedy_complete_optimal` | Relational commutativity `S ○ β ⊆ β ○ R` on `SetRel` |
| Non-vacuity witnesses | `intervalScheduling_nonvacuity`, `knapsack_nonvacuity`, `dijkstra_nonvacuity`, `shortestPaths_three_cases_witness`, `monotonicity_nonvacuity` | Concrete intended-domain instances |

## Formalization Notes

During formalization of `arXiv:2508.00776` (`main.tex`), two minor typographical slips in compiled statements were identified, verified with Lean counterexamples under standard Lean axioms, and formalized alongside their intended statements:

1. **First-argument index in `eq:ks:bellman:rewritten` (`main.tex:391`, `arXiv:2508.00776`):** The displayed unit-value Bellman rewrite reads $\mathrm{OPT}(i, w) = \max(1 + \mathrm{OPT}(i, w - w_i), \mathrm{OPT}(i+1))$, omitting the $+1$ in the first argument of the first branch (and the second argument $w$ in the second branch), whereas the immediately following expansion `eq:ks:expanded` (`main.tex:395`) uses the intended $1 + \mathrm{OPT}(j+1, w - w_j)$. Taken literally, $1 + \mathrm{OPT}(i, w - w_i)$ permits reusing item $i$ and fails on $n = 1, w_1 = 1, W = 2$, where $\mathrm{OPT}(0, 2) = 1$ while $1 + \mathrm{OPT}(0, 1) = 2$. This is formally witnessed by `Papers.arxiv_2508_00776.unitKnapsack_bellman_literal_counterexample`, while the intended recurrence is proved in `Papers.arxiv_2508_00776.unitKnapsackOpt_bellman_rewritten` (with standing-hypothesis non-vacuity witnessed by `Papers.arxiv_2508_00776.knapsack_nonvacuity`) and yields all downstream Section 3 results.
2. **Ordering name in the caption of Figure 2 (`fig:is:earliest-start`, `main.tex:342`, `arXiv:2508.00776`):** The figure caption states that processing intervals "earliest start time first" yields $\Theta(n^2)$ distinct subproblems, whereas the surrounding text (`main.tex:318, 345`) specifies "earliest finish time first". Under earliest start time first, `Papers.arxiv_2508_00776.dpSubinstances_card_le_estf` proves that the number of distinct subproblems is always at most $n + 1$ (refuting a $\Theta(n^2)$ count for ESTF on every instance of size $n$). Under the intended earliest finish time first order, `Papers.arxiv_2508_00776.dpSubinstances_card_le_eftf` and `Papers.arxiv_2508_00776.eftfLower_dpSubinstances_card_ge` prove the matching upper bound $\le n(n+1)/2 + 1$ and lower bound $\ge m(m+1)/2$ on the $2m$-interval Figure 2 family (with standing-hypothesis non-vacuity witnessed by `Papers.arxiv_2508_00776.intervalScheduling_nonvacuity`).
