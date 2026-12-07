# An Analysis of the Correctness and Computational Complexity of Path Planning in Payment Channel Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Analysis of the Correctness and Computational Complexity of Path Planning in Payment Channel Networks*
- **Author(s)**: Padraig Corcoran, Rhyd Lewis
- **Copyright**: Copyright © 2025 Padraig Corcoran, Rhyd Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11419 (`arXiv:2501.11419v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2501.11419`, covering all definitions, algorithms, lemmas, theorems, and the appendix recurrence theorem unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including unconditional proofs of the two external literature pillars cited in the paper (Kaufman–Smith 1993 Theorem 4 for consistent time-dependent Dijkstra search, and Orda–Rom 1990 / Zeitz 2023 NP-hardness of forbidden-waiting TDN shortest path).

The formalization builds directly on canonical upstream carriers and libraries:
- `Digraph` and `Digraph.reverse` (`CslibFrontier`), `TauCeti.ArrowWalk` and `ArrowWalk.IsPath` (`TauCeti`),
- `Cslib.Algorithms.Lean.Dijkstra` (`spec`, `CostHoare`, `Native.Fibonacci.{framed,amortized,inv_input}`), `Dictionary.Memory`, and `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`) for $O(|E| + |V| \log |V|)$ runtime and concrete Fibonacci-heap plus predecessor-table word-RAM memory bounds,
- `Cslib.Complexity.{SubsetSum,SubsetSum_npHard,PolyTimeReducible,NPHard}` and `Turing.MultiTapeTM.ComputableInPolyTime` (`CslibFrontier`) for deterministic polynomial-time Karp reductions and NP-hardness.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2501_11419` across eight standalone modules:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | LN and TDN models, **Definition 1**, **Theorem 1**, **Theorem 2**, **Lemma 3**, **Lemma 4**, zero-source-fee transform (`LNNetwork.zeroSourceFees`), and worked examples (Figures 1 and 3). |
| `Recurrence.lean` | **Theorem 11** (Appendix A, Eq. (7)), path-aligned closed form, and exact verification of the Appendix Python script. |
| `DijkstraCorrectness.lean` | **Algorithm 1**, **Definition 2** (Algorithm $1'$), unconditional Kaufman–Smith (1993) Theorem 4, **Lemma 5**, and **Theorem 7**. |
| `BidirectionalCorrectness.lean` | **Algorithm 2**, **Theorem 10** (with explicit `LNNetwork.zeroSourceFees`), step-count domination & hub-and-spoke strict improvement, Figure 4 non-consistent counterexample, formalization-note counterexamples, and joint non-vacuity witness. |
| `ComplexityCore.lean` | Shared `TDNListInstance`/`LNListInstance` carriers, `predSpec` state-transition specification (priority queue, `c`, `G^T`, and predecessor dictionary `p`), `TDNRuns` amortized execution judgment, and `GoodTDN` invariant. |
| `Complexity.lean` | Operational `predSpec` Dijkstra clients (`alg1PrimeClient`, `alg1Client`) tracking both `c` and `p`, **Lemma 6**, and **Theorem 8** (`CostHoare`, `Asymptotics.IsBigO`, and linked Fibonacci-heap + predecessor-table word-RAM bounds). |
| `BidirectionalComplexity.lean` | Operational `predSpec` client (`alg2Client`) for **Algorithm 2** tracking both `c` and `p`, Section 6 $O(|E| + |V| \log |V|)$ `CostHoare` / `Asymptotics.IsBigO` and Fibonacci-heap + predecessor-table bounds, and complexity non-vacuity witness. |
| `NPHardness.lean` | **Theorem 9**: unconditional NP-hardness of forbidden-waiting TDN shortest path and (strictly) non-consistent LN path planning via Karp reduction from `SubsetSum`. |

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_11419.*`) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (Section 4, L159–164) | `reverse_search_iff`, `reverse_search` | `Defs.lean` |
| **Algorithm 1** (Section 4, L168–189) | `alg1Step`, `alg1`, `alg1Client` | `DijkstraCorrectness.lean`, `Complexity.lean` |
| **Definition 1** (Section 5, L197–202) | `IsConsistentFee`, `IsConsistentExtFee` | `Defs.lean` |
| **Theorem 2** (Section 5, L205–210) | `LNNetwork.linearFee_isConsistent`, `consistent_iff_deriv_ge_neg_one` | `Defs.lean` |
| **Lemma 3** (Section 5, L220–225) | `LNNetwork.barrierFee_isConsistent`, `withBarrier_isConsistent` | `Defs.lean` |
| **Lemma 4** (Section 5, L230–235) | `LNNetwork.tdn_ln_equivalence`, `tdn_ln_equivalence_general` | `Defs.lean` |
| **Definition 2** (Algorithm $1'$, Section 5, L238–240) | `alg1PrimeStep`, `alg1Prime`, `alg1PrimeClient` | `DijkstraCorrectness.lean`, `Complexity.lean` |
| **Lemma 5** (Section 5, L242–247) | `alg1Prime_ln_correct`, `kaufman_smith_tdn_dijkstra_correct`, `alg1PrimeClient_correct` | `DijkstraCorrectness.lean`, `Complexity.lean` |
| **Lemma 6** (Section 5, L249–254) | `alg1Prime_complexity_bigO`, `alg1Prime_fibonacci_memory_complexity` | `Complexity.lean` |
| **Theorem 7** (Section 5, L258–263) | `alg1_ln_correct`, `alg1_eq_alg1Prime` | `DijkstraCorrectness.lean` |
| **Theorem 8** (Section 5, L265–270) | `alg1_complexity_bigO`, `alg1_fibonacci_memory_complexity` | `Complexity.lean` |
| **Figure 4** non-consistent example (Section 5, L272–285) | `nonconsistent_counterexample` | `BidirectionalCorrectness.lean` |
| **Theorem 9** (Section 5, L288–293) | `lnPathPlanning_npHard`, `nonConsistentLNPathPlanning_npHard`, `tdnNoWaitPath_npHard` | `NPHardness.lean` |
| **Section 6** hub-and-spoke & complexity (L299–312, L356) | `alg2_steps_le_alg1_steps`, `hubSpoke_alg2_fewer_steps`, `alg2_complexity_bigO`, `alg2_fibonacci_memory_complexity` | `BidirectionalCorrectness.lean`, `BidirectionalComplexity.lean` |
| **Theorem 10** (Section 6, L323–328) | `alg2_tdn_correct`, `alg2_ln_correct`, `alg2Client_correct` | `BidirectionalCorrectness.lean`, `BidirectionalComplexity.lean` |
| **Algorithm 2** (Section 6, L330–354) | `alg2Step`, `alg2`, `alg2Client` | `BidirectionalCorrectness.lean`, `BidirectionalComplexity.lean` |
| **Theorem 11** (Appendix A, Eq. (7), L398–433) | `recurrence_relation_solution`, `recurrence_relation_solution_of_nonneg`, `lnWalk_requiredAmount_closed_form`, `appendix_python_example_exact` | `Recurrence.lean` |

## Formalization Notes

1. **Relaxation fee argument in Algorithms 1 and 2 (`main.tex:182` and `main.tex:347`, `arXiv:2501.11419`)**: The pseudocode listings in Algorithm 1 (line 9, `main.tex:182`) and Algorithm 2 (line 13, `main.tex:347`) write $c_{v'} = c(v) + f_{br}((v, v'), a)$ rather than $c_{v'} = c(v) + f_{br}((v, v'), c(v) + a)$. Passing $a$ instead of $c(v) + a$ omits accumulated downstream fees from the proportional fee term and disagrees with the immediately following balance test $c(v) + a \le b(v, v')$ (`main.tex:183`, `main.tex:348`), Equation (4) (`main.tex:152`), and the worked examples (`main.tex:155`, `main.tex:274`). `Papers.arxiv_2501_11419.alg1_literal_line9_counterexample` (`BidirectionalCorrectness.lean`) verifies this discrepancy on the Figure 3 path $s \to i \to t$ (giving fee $7$ instead of $7.6$), while `alg1`, `alg2`, `alg1_ln_correct`, `alg2_ln_correct`, `alg1Client`, and `alg2Client` implement the intended update $c(v) + f_{br}((v, v'), c(v) + a)$ and are jointly inhabited on the Figure 3 network by `ln_path_planning_nonvacuity`.
2. **Zero-fee-at-source prerequisite for Algorithm 2 (`main.tex:311`, `main.tex:323-328`, `main.tex:344`, `arXiv:2501.11419`)**: Section 6 (`main.tex:311`) introduces the transformation $f_b(s, v) = 0, f_r(s, v) = 0$ for arcs outgoing from the source $s$, which justifies Algorithm 2's early termination setting $c(s) = c(v)$ when a neighbor $v$ of $s$ is settled with sufficient balance (`main.tex:344`). Although Theorem 10 (`main.tex:323-325`) and Algorithm 2's input block (`main.tex:332-335`) do not repeat this transformation explicitly, `Papers.arxiv_2501_11419.alg2_requires_zeroSourceFees_counterexample` (`BidirectionalCorrectness.lean`) shows that without it Algorithm 2 returns fee $0$ on a single-arc LN whose optimal untransformed fee is $5$. Our formalization (`alg2_ln_correct`, `alg2Client_correct`) explicitly applies `LNNetwork.zeroSourceFees` (equivalently `hzero : ∀ u x, G.Adj u s → f u s x = 0`), matching the mathematical argument in `main.tex:311` and `main.tex:326-328`.

## Modeling Notes

- **Equation (2) and Appendix A numbering (`main.tex:120-123`, `main.tex:398-457`)**: For an $n$-arc path $e_1, \dots, e_n$ with $n+1$ vertices $v_1, \dots, v_{n+1}$, `main.tex:122` writes $a_{i-1} = a_i + f_{br}(e_i, a_i)$ and `main.tex:401` (Equation (7) in **Theorem 11**; referred to in the Python comment at `main.tex:453` as `Equation (6)`, whereas Equation (6) at `main.tex:213` defines $f_{br}^\infty$) indexes products and sums over $k \in [i+1, n+1]$, whereas the prose at `main.tex:118` and the Appendix Python listing (`main.tex:448-455`) align arc $i$ with the step from $a_{i+1}$ to $a_i$. `Recurrence.lean` proves both the exact literal statement of Equation (2) $\leftrightarrow$ Equation (7) (`recurrence_relation_solution`, `recurrence_relation_solution_of_nonneg`) and the 0-indexed path-aligned closed form (`recurrence_zero_indexed`, `lnWalk_requiredAmount_closed_form`, `appendix_python_example_exact`).
- **Operational complexity model and predecessor tracking (`predSpec`)**: The executable `Cslib` Dijkstra clients `alg1PrimeClient`, `alg1Client`, and `alg2Client` operate over `predSpec n K V`, composing `Cslib.Algorithms.Lean.Dijkstra.spec` (indexed min-priority queue, distance table `c`, and adjacency lists `G^T`) with an explicit predecessor dictionary `Dictionary.spec n n n` (`p`), implemented in word-RAM memory alongside `FibonacciHeap` by a second disjoint `Dictionary.Memory` block (`predMethods`). Their shared postcondition `TDNListInstance.HasGoalDist` certifies both exact optimal arrival cost in `c` and simple-path reconstruction via `reconstructWalk` from `p`. Following the paper's RAM complexity analysis (Lemmas 5–6, Theorem 8, Section 6), each arc-fee or travel-time oracle evaluation is charged $O(1)$ per relaxed arc alongside queue, distance, graph, and predecessor operations.
- **Fee and weight domains**: While prose statements alternate between integer-valued fee maps $f_{br} : E \times \mathbb{Z}^{\ge} \to \mathbb{Z}^{\ge}$ and nonnegative real proportional rates $f_r : E \to \mathbb{R}^{\ge}$ (with real intermediate amounts such as $17.6$ and $3.4$), the general graph, TDN, and Dijkstra correctness developments are polymorphic over ordered additive weight types `W` (instantiated to both `NNReal` for `LNNetwork` and `ℕ` for integer-weighted `Cslib` Dijkstra clients and `NPHardness`).
