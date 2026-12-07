# A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle Graphs*
(compiled TeX title: *Improved Approximation for Broadcasting in k-cycle Graphs*) by Jeffrey
Bringolf, Anne-Laure Ehresmann, and Hovhannes A. Harutyunyan (`arXiv:2509.26426`).

All definitions, constructive broadcast schemes, approximation bounds, complexity bounds, and
appendix analyses are formalized without `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with three small source-statement discrepancies documented with
compiling counterexamples and sharp repairs in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle Graphs*
- **Author(s)**: Jeffrey Bringolf, Anne-Laure Ehresmann, Hovhannes A. Harutyunyan
- **Copyright**: Copyright © 2025 Jeffrey Bringolf, Anne-Laure Ehresmann, Hovhannes A. Harutyunyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26426 (`arXiv:2509.26426`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2509_26426` across the modules under
`Papers/arxiv_2509_26426/`:

- `Papers/arxiv_2509_26426/Broadcast.lean`: Classical telephone broadcasting model
  (`BroadcastScheme`, `MultiBroadcastScheme`, `informedAt`, `broadcastTime` $b(v, G)$, and
  `graphBroadcastTime` $b(G)$) built on Mathlib's `SimpleGraph` and `SimpleGraph.dist`.
- `Papers/arxiv_2509_26426/KCycleGraph.lean`: $k$-cycle graphs $G_k$ (`KCycleGraph`,
  `KCycleVertex`, `KCycleGraph.toSimpleGraph`), embeddings of Mathlib's
  `SimpleGraph.cycleGraph`, cycle-flip automorphisms, shortest-path distances, and constructive
  schedule realization from `center`.
- `Papers/arxiv_2509_26426/LowerBounds.lean`: Center-call capacity bounds, `Lemma 1`, sharp
  repaired `Lemma 2` (`j < m` and `j > m`), a compiling counterexample to the literal `j > m`
  offset in `Lemma 2`, and global triangular/two-call capacity bounds.
- `Papers/arxiv_2509_26426/OriginatorComparison.lean`: Structural simulation proving
  `b(v_c, G_k) ≤ b(u, G_k)` for every vertex `u ∈ V(G_k)`.
- `Papers/arxiv_2509_26426/SimpleKCycle.lean`: `Algorithm 1` (`SIMPLE-K-CYCLE`), including
  length-aware call schedules (`simpleKCycleCenterCallsExact`, `simpleKCycleCycleCallsExact`),
  constructive broadcast scheme verification (`simpleKCycle_exists_scheme`), `Theorem 1`
  (`u = v_c`), `Theorem 2` (`u ≠ v_c`), and unified vertex- and graph-level
  `(1.5 - ε)`-approximation bounds.
- `Papers/arxiv_2509_26426/Complexity.lean`: Certified standard-basis Word RAM programs
  (`Cslib.WordRAM`) computing the full `2k`-word `Algorithm 1` call schedule (suppressing the
  second call to `0` when no uninformed vertices remain) and `t_A(u, G)` in `O(k) ⊆ O(n)`
  instructions, together with uniform polynomial-time Word RAM bounds under the transdichotomous
  word-size assumption `w ≥ logWidth 3 n`.
- `Papers/arxiv_2509_26426/SpecialCases.lean`: Appendix results for equal-length $k$-cycle
  graphs, the `4/3` upper bound for equal-length cycles, the `1.5`-tightness family
  `tightApproxFamily` (`l_1 = 2k + 2, l_{i≥2} = 2`) with the explicit limit `t_A(v_c) / b(v_c) → 3/2`
  (`tightApproxFamily_ratio_tendsto`, alongside `tightApproxGraph`), both optimality families
  (`t_A(v_c) ≥ 2k` and `t_A(v_c) < 2k`), and a joint non-vacuity witness (`joint_non_vacuity_witness`).

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2509_26426`) |
| :--- | :--- |
| Definition 1 (`main.tex:52-54`) | `BroadcastScheme`, `broadcastTime`, `graphBroadcastTime` |
| Section 2 $k$-cycle graphs (`L73-105`) | `KCycleGraph`, `KCycleVertex`, `KCycleGraph.toSimpleGraph`, `KCycleGraph.cycleEmbedding` |
| Lemma 1 (`main.tex:106-112`) | `lemma1_numCycles_add_one_le`, `lemma1_cycle_lower_bound`, `lemma1_cycle_lower_bound_two_mul` |
| Lemma 2 (`main.tex:113-115`, repaired) | `lemma2_lower_bound_of_lt`, `lemma2_lower_bound_of_gt`, `lemma2_cycle_lower_bound_repaired`, `lemma2_literal_counterexample` |
| Section 5 originator bound `t_opt(u) ≥ t_opt(v_c)` (`L234`) | `broadcastTime_center_le`, `numCycles_add_one_le_broadcastTime` |
| Algorithm 1 `SIMPLE-K-CYCLE` (`main.tex:132-165`) | `simpleKCycleCenterCallsExact`, `simpleKCycleCycleCallsExact`, `simpleKCycleTime`, `simpleKCycle_exists_scheme` |
| Theorem 1 (`main.tex:178-222`) | `theorem1_center_add_bound`, `theorem1_center_two_mul`, `theorem1_center_approx_ratio` |
| Theorem 2 (`main.tex:229-276`) | `theorem2_cycle_add_bound`, `theorem2_cycle_two_mul`, `theorem2_cycle_approx_ratio` |
| Unified vertex & graph approximation | `simpleKCycle_approx_ratio`, `simpleKCycle_graph_approx_ratio` |
| Linear-time (`O(k) ⊆ O(n)`) Word RAM complexity (Abstract, Sec. 3) | `simpleKCycleSchedule_computesListInTime`, `simpleKCycleTime_uniformComputableInO_numCycles`, `simpleKCycleTime_uniformComputableInO_numVertices` |
| Uniform polynomial-time Word RAM & combined theorem (Thms. 1–2) | `simpleKCycleTime_uniformComputableInPolyTime`, `simpleKCycleSchedule_uniformComputableListInPolyTime`, `simpleKCycle_linear_time_approx` |
| Appendix: Equal-length $k$-cycle bounds (`L446-458`) | `equalLengthGraph`, `simpleKCycleTimeCenter_equalLength_of_gt`, `broadcastTime_center_equalLength`, `equalLength_ratio_sandwich` |
| Appendix: Equal-length `4/3` bound & `1.5`-tightness limit (`L459`) | `equalLength_ratio_le_four_thirds`, `equalLength_ratio_attains_four_thirds`, `tightApproxFamily`, `tightApproxFamily_ratio_tendsto`, `tightApproxGraph`, `approx_ratio_approaches_three_halves` |
| Appendix: Optimality for `t_A(v_c) ≥ 2k` (`L471-472`) | `simpleKCycle_optimal_stepTwo` |
| Appendix: Optimality for `t_A(v_c) < 2k` (`L467, 474-475`) | `simpleKCycle_optimal_lt_two_mul`, `appendix_line475_offset_correction` |
| Joint non-vacuity witness (`3`-cycle `[8, 6, 4]`) | `exampleKCycleGraph`, `joint_non_vacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2509.26426` (`main.tex`), three
small discrepancies in intermediate statements and appendix calculations were identified and
resolved with compiling witnesses and sharp repairs. Both main theorems (`Theorem 1` and
`Theorem 2`) hold unconditionally as stated.

1. **Index offset in `Lemma 2` (`main.tex:113-115`):**
   The compiled text states $b(w) \ge d + \lceil (l_j + 2j - 2)/2 \rceil$ for all
   $1 \le j \le k$, $j \ne m$, where $w \in C_m$ lies at distance $d$ from $v_c$. Among
   $\{C_1, \dots, C_j\} \setminus \{C_m\}$, there are $j$ cycles when $j < m$ (giving the
   stronger bound $b(w) \ge d + \lceil (l_j + 2j - 1)/2 \rceil$, formalized in
   `Papers.arxiv_2509_26426.lemma2_lower_bound_of_lt`), whereas there are only $j - 1$ cycles
   when $j > m$ (giving the sharp bound $b(w) \ge d + \lceil (l_j + 2j - 3)/2 \rceil$, formalized
   in `Papers.arxiv_2509_26426.lemma2_lower_bound_of_gt` and combined in
   `Papers.arxiv_2509_26426.lemma2_cycle_lower_bound_repaired`). The literal $j > m$ formula is
   exceeded by $1$ on $k = 2$, $l_1 = l_2 = 3$, $m = 1$, $j = 2$, $d = 1$, where $b(w) = 3$
   while $d + \lceil (3 + 4 - 2)/2 \rceil = 4$; this counterexample is formally verified in
   `Papers.arxiv_2509_26426.lemma2_literal_counterexample`. `Theorem 2`
   (`Papers.arxiv_2509_26426.theorem2_cycle_approx_ratio`) remains unconditionally valid
   because `SIMPLE-K-CYCLE` calls cycles $C_i$ with $i > m$ at time $d + i - 1$ (one unit
   earlier than $d + i$), which exactly compensates for the $-1$ shift in the lower bound.

2. **Asymptotic `1.5`-tightness in the Appendix (`main.tex:446-459`):**
   The equal-length analysis (`main.tex:449-457`) correctly establishes
   $t_A(v_c) = \lceil (l + 3k - 2)/2 \rceil$ (for $l \ge k + 1$),
   $t_{\mathrm{opt}}(v_c) = \lceil (2k + l - 1)/2 \rceil$, and the sandwich inequality
   (`Papers.arxiv_2509_26426.equalLength_ratio_sandwich`). However, `main.tex:459` remarks
   that this equal-length ratio approaches $1.5$ when $k$ is large relative to $l_1$ (also
   printing `<` in place of `>`). Because the assumption $t_A(v_c) \ge 2k$ forces $l \ge k + 1$,
   the ratio on every equal-length $k$-cycle graph ($k \ge 1, l \ge 2$) is in fact bounded above
   by $4/3$, attained at $k = 2, l = 3$ (`Papers.arxiv_2509_26426.equalLength_ratio_le_four_thirds`,
   `Papers.arxiv_2509_26426.equalLength_ratio_attains_four_thirds`). The asymptotic
   $1.5$-tightness of `SIMPLE-K-CYCLE` is nonetheless true and is proved directly as a limit
   $t_A(v_c) / b(v_c) \to 3/2$ as $k \to \infty$ on the family
   `Papers.arxiv_2509_26426.tightApproxFamily` ($k \ge 2$, $l_1 = 2k + 2$,
   $l_2 = \dots = l_k = 2$), where $b(v_c) = k + 2$ and $t_A(v_c) = \lceil (3k + 2)/2 \rceil$,
   formalized in `Papers.arxiv_2509_26426.tightApproxFamily_ratio_tendsto` and
   `Papers.arxiv_2509_26426.tightApproxFamily_ratio_eventually` (as well as on the $l_1 = 2k + 3$
   family `Papers.arxiv_2509_26426.tightApproxGraph` and
   `Papers.arxiv_2509_26426.approx_ratio_approaches_three_halves`).

3. **Arithmetic offset typo in the `t_A(v_c) < 2k` Appendix optimality formula (`main.tex:467, 475`):**
   For $1 \le p < k$, the exact cycle-length profile on `main.tex:467` ($l_i = k + 2p - 2i + 2$
   for $1 \le i \le p$, $l_j = p + k - j + 1$ for $p < j \le k$) saturates the triangular
   broadcast capacity and makes `SIMPLE-K-CYCLE` optimal
   (`Papers.arxiv_2509_26426.simpleKCycle_optimal_lt_two_mul`). The summary chain on
   `main.tex:475` prints $l_1 = l_k + 2p + k - 1$ (which with $l_1 = k + 2p$ would force
   $l_k = 1 < 2$) instead of the true identity $l_1 = l_k + p + k - 1$; this arithmetic
   clarification is recorded in `Papers.arxiv_2509_26426.appendix_line475_offset_correction`.
