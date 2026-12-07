# Formalization of `arXiv:2511.11302v2`: Ore-type condition for antidirected Hamilton cycles in oriented graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Ore-type condition for antidirected Hamilton cycles in oriented graphs*
- **Author(s)**: Junqing Cai, Guanghui Wang, Yun Wang, Zhiwei Zhang
- **Copyright**: Copyright © 2025 Junqing Cai, Guanghui Wang, Yun Wang, Zhiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11302v2 (`arXiv:2511.11302v2`, 2025-12-30); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, preparatory lemmas, structural partitioning, alternating-path assembly, main theorem, and extremal sharpness constructions from Sections 1–5 of `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex` (`arXiv:2511.11302v2`, 2025-12-30).

All declarations in `Papers.arxiv_2511_11302` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

### Scope Notes

1. **Even vertex order in Theorem 4.1 (`non_expander_hasAntiDirectedHamiltonCycle`)**: Section 2 notes that every antidirected cycle must have an even number of vertices (formalized in `not_hasAntiDirectedHamiltonCycle_of_odd`), and Theorem 1.3 states `even n`. In Lean, `non_expander_hasAntiDirectedHamiltonCycle` explicitly takes the standing `Even (Fintype.card V)` assumption while matching the preprint's `0 < 1/n ≪ ν ≤ τ ≪ 1` quantifier hierarchy verbatim.
2. **Boundary `n = 4` in Proposition 1.4**: The extremal families in Figure 2 and Table 1 realize the sharp threshold $\sigma_{+-}(D) = \lceil (3n + 2) / 4 \rceil - 1$ for every even order $n \ge 6$ (`exists_sharp_no_antiDirectedHamiltonCycle`). At $n = 4$, no oriented graph satisfies $\sigma_{+-}(D) \ge 3$ (`no_oriented_graph_fin4_oreSum_ge_three`); see [Formalization Notes](#formalization-notes).
3. **Introductory background and Section 6 open problems**: Literature results recalled for motivation in Section 1 (Theorems 1.1 and 1.2) and Section 6 (Theorem 6.1), as well as the two open conjectures proposed in Section 6 (Conjectures 6.1 and 6.2) on vertex-pancyclicity at $\sigma_{+-}(G) \ge (3n - 3)/4$ and arbitrary orientations of Hamilton cycles at $\sigma_{+-}(G) \ge (3n + 2)/4$, are outside the proved results of Sections 1–5 and are not formalized here.
4. **Direction reversal in Lemma 4.2 (`exists_nicePartition_of_not_isRobustOutExpander`)**: Under `0 < 1/n ≪ ν ≪ τ, ε ≪ 1`, when the initial non-expander partition satisfies $|A| > |C|$, the proof of Lemma 4.2 reverses all arcs of $G$ and swaps $A$ and $C$, yielding an $(\varepsilon, 2 c_0 + 12)$-nice partition of `D.reverse` rather than `D` itself; `exists_not_nicePartition_of_not_isRobustOutExpander` constructs an infinite counterexample family showing this disjunction is sharp, and `non_expander_hasAntiDirectedHamiltonCycle` reduces the `D.reverse` branch via `hasAntiDirectedHamiltonCycle_reverse_iff`. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section / Results | Main Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2511_11302/Defs.lean) | Sec. 1–2, Sec. 4 (Definitions 2–5) | `oreSum`, `HasAntiDirectedHamiltonCycle`, `outNeighborsIn`, `inNeighborsIn`, `outDegreeIn`, `inDegreeIn`, `IsPartition4`, `IsNicePartition`, `IsGoodVertex`, `IsBadVertex`, `IsSpecialArc`, `IsAcceptable`, `IsDProperPath` |
| [Prep.lean](Papers/arxiv_2511_11302/Prep.lean) | Sec. 3 (Lemma 3.1, Proposition 3.2, Proposition 3.6, Lemmas 3.7–3.8) | `exists_degreePreserving_subset`, `exists_subgraph_minDegree_ge_avg`, `minSemidegree_ge_of_oreSum`, `containsCopy_of_oreSum_of_isRobustOutExpander`, `hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander`, `card_outDegreeIn_le_of_arcCountBetween_ge`, `card_inDegreeIn_le_of_arcCountBetween_ge`, `card_outDegreeIn_ge_of_arcCountBetween_le`, `card_inDegreeIn_ge_of_arcCountBetween_le` |
| [NicePartition.lean](Papers/arxiv_2511_11302/NicePartition.lean) | Sec. 4 (Lemma 4.2, Claims 1–2) | `exists_nicePartition_of_not_isRobustOutExpander`, `nonExpanderAsymmetricGraph`, `exists_not_nicePartition_of_not_isRobustOutExpander` |
| [BadVertices.lean](Papers/arxiv_2511_11302/BadVertices.lean) | Sec. 4 (Lemma 4.3, Claims 3–4) | `badVertices_in_A_and_arcCount_AB`, `exists_badVertices_bound_of_nicePartition_le`, `exists_badVertices_bound_of_nicePartition` |
| [SpecialArcs.lean](Papers/arxiv_2511_11302/SpecialArcs.lean) | Sec. 4 (Lemma 4.4) | Special-arc counting and matching estimates for nice partitions |
| [ProperPathsCore.lean](Papers/arxiv_2511_11302/ProperPathsCore.lean), [ProperPathsExtend.lean](Papers/arxiv_2511_11302/ProperPathsExtend.lean), [ProperPaths.lean](Papers/arxiv_2511_11302/ProperPaths.lean) | Sec. 4 (Lemma 4.5) | `exists_two_disjoint_dProperPaths_le`, `exists_two_disjoint_dProperPaths` |
| [PathAssemblyHelpers.lean](Papers/arxiv_2511_11302/PathAssemblyHelpers.lean), [PathAssemblyPC.lean](Papers/arxiv_2511_11302/PathAssemblyPC.lean), [PathAssemblyCase1.lean](Papers/arxiv_2511_11302/PathAssemblyCase1.lean), [PathAssemblyCase2.lean](Papers/arxiv_2511_11302/PathAssemblyCase2.lean), [PathAssembly.lean](Papers/arxiv_2511_11302/PathAssembly.lean) | Sec. 4 (Lemma 4.6, Figure 1) | `exists_antidirected_absorbing_path_at_delta`, `exists_antidirected_absorbing_path` |
| [NonExpanderExtend.lean](Papers/arxiv_2511_11302/NonExpanderExtend.lean) | Sec. 4 (Theorem 4.1 helpers) | `glue_altPath_orientedPath_to_antidirectedCycle`, `induce_outDegree_eq_outDegreeIn`, `induce_inDegree_eq_inDegreeIn`, `extend_odd_altPath_covering_D_subset`, `extend_even_altPath_covering_B_subset` |
| [MainTheorem.lean](Papers/arxiv_2511_11302/MainTheorem.lean) | Sec. 1–2 & 4 (Theorem 4.1, Theorem 1.3) | `not_hasAntiDirectedHamiltonCycle_of_odd`, `non_expander_hasAntiDirectedHamiltonCycle`, `hasAntiDirectedHamiltonCycle_of_oreSum` |
| [Extremal.lean](Papers/arxiv_2511_11302/Extremal.lean) | Sec. 1 & 5 (Proposition 1.4, Table 1, Figure 2) | `almostRegularTournament`, `extremalGraphA`, `extremalGraphB`, `extremalGraphC`, `exists_sharp_no_antiDirectedHamiltonCycle`, `no_oriented_graph_fin4_oreSum_ge_three` |

## Formalization Notes

### Statement Notes and Mathematical Discrepancies for `arXiv:2511.11302v2`

Source inspected: `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex` (`arXiv:2511.11302v2`, publication date 2025-12-30).

### 1. Extremal Sharpness Bound at `n = 4` (Proposition 1.4, Section 1 and Section 5)

- **Compiled statement**: Proposition 1.4 states:
  > *For any even integer $n \geqslant 4$, there are infinitely many oriented graphs $G$ on $n$ vertices with $\sigma_{+-}(G) = \lceil (3n + 2) / 4 \rceil - 1$ that do not contain an antidirected Hamilton cycle.*
- **Mathematical discrepancy at $n = 4$**:
  At $n = 4$, the formula gives $\lceil (3 \cdot 4 + 2)/4 \rceil - 1 = 3$. However, in Section 5 (Table 1 and Figure 2), the three extremal families cover only even orders $n \ge 6$:
  - Figure 2(a): $n = 8s + 6 \ge 6$ ($s \ge 0$);
  - Figure 2(b): $n = 4s \ge 8$ ($s \ge 2$; substituting $s = 1$ gives $|C| = 2s - 1 = 1$, whereas Figure 2(b) specifies that the unique vertex in $A$ has both an out-neighbor and an in-neighbor in $C$, which cannot occur in an oriented graph when $|C| = 1$);
  - Figure 2(c): $n = 4s + 2 \ge 6$ ($s \ge 1$).

  Indeed, **no** oriented graph $D$ on $4$ vertices satisfies $\sigma_{+-}(D) \ge 3$: any $4$-vertex oriented graph with $\sigma_{+-}(D) \ge 3$ must be a tournament (every non-arc $x \not\to y$ would otherwise force $d^+(x) + d^-(y) \ge 3$, while $d^+(v) + d^-(v) \le 3$ for every vertex $v$) with all out-degrees and in-degrees at least $1$. Summing degrees forces two vertices $u_1, u_2$ of out-degree $1$ and two vertices $w_1, w_2$ of out-degree $2$ (hence in-degree $1$). Non-adjacency of $(u_i, w_j)$ would yield $d^+(u_i) + d^-(w_j) = 2 < 3$, so both arcs $u_i \to w_1$ and $u_i \to w_2$ must be present; since $u_1$ and $u_2$ are adjacent in the tournament, whichever directs to the other has out-degree at least $3$, contradicting out-degree $1$.

  (Note also that for any fixed finite $n$, there are only finitely many digraphs on a fixed $n$-element vertex set; across all even orders $n \ge 6$, Proposition 1.4 produces an infinite family of sharp examples.)
- **Formalized counterexample and sharp repair**:
  - `Papers.arxiv_2511_11302.no_oriented_graph_fin4_oreSum_ge_three` (`Papers/arxiv_2511_11302/Extremal.lean`) proves `∀ D : Digraph (Fin 4), D.IsOriented → oreSum D < 3`.
  - `Papers.arxiv_2511_11302.exists_sharp_no_antiDirectedHamiltonCycle` (`Papers/arxiv_2511_11302/Extremal.lean`) formalizes Proposition 1.4 cleanly for every even integer `n ≥ 6`.

### 2. Direction Reversal in Nice-Partition Existence (Lemma 4.2, Section 4)

- **Compiled statement**: Lemma 4.2 states:
  > *Let $0 < 1/n \ll \nu \ll \tau, \varepsilon \ll 1$. Suppose $G$ is an $n$-vertex oriented graph with $\sigma_{+-}(G) \geqslant 3n/4 - O(\varepsilon n)$. If $G$ is not a robust $(\nu,\tau)$-outexpander, then $V(G)$ has an $\varepsilon$-nice partition $(A,B,C,D)$.*
- **Mathematical discrepancy under converse reversal**:
  In the proof of Lemma 4.2 (Section 4), the case $|A| > |C|$ is handled by reversing all arcs of $G$ and exchanging the labels of $A$ and $C$. This produces an $\varepsilon$-nice partition $(C, B, A, D)$ of the converse digraph $G^{\mathrm{rev}}$ rather than of $G$ itself: Definition 2 requires $e(A \cup D, C \cup D) \leqslant \varepsilon^2 n^2$, which after swapping $A \leftrightarrow C$ becomes $e_G(C \cup D, A \cup D) \leqslant \varepsilon^2 n^2$, whereas $e_G(A \cup D, C \cup D)$ (and every other partition of $G$) need not be bounded by $\varepsilon^2 n^2$.

  Explicitly, for any integer $m \geqslant 20$, let $G_m$ (`nonExpanderAsymmetricGraph m`) be the oriented graph on $n = 4m + 2$ vertices partitioned as $V(G_m) = B \sqcup C \sqcup D$ with $|B| = m + 1$, $|C| = 2m + 1$, and $|D| = m$, equipped with almost-regular tournaments on $B$ and $C$, no arcs inside $D$, and all arcs oriented $C \to B$, $B \to D$, and $D \to C$. Then:
  - $\sigma_{+-}(G_m) \geqslant 3m + 2 = (3n + 2)/4$;
  - $S = C \cup D$ has size $3m + 1 \in [\tau n, (1 - \tau)n]$ for $\tau \leqslant 1/5$, while $RN^+_{\nu, G_m}(S) \subseteq B \cup C$ has size at most $3m + 2 = |S| + 1 < |S| + \nu n$ whenever $\nu n > 1$, so $G_m$ is not a robust $(\nu,\tau)$-outexpander;
  - for any $K \geqslant 0$, $\varepsilon > 0$ with $(K + 8)\varepsilon \leqslant 1/40$, and any partition $(A_1, B_1, C_1, D_1)$ satisfying (NP1)–(NP2) and $e_{G_m}(D_1, D_1) \leqslant \varepsilon^2 n^2$, the tournament bounds inside $B$ and $C$ force $D_1$ to agree with $D$ up to $O(\varepsilon n)$, then $e_{G_m}(D_1 \cap D, C_1 \cap C) \leqslant \varepsilon^2 n^2$ forces $|C_1 \cap C| \leqslant \varepsilon n$, and (NP1) forces $|A_1 \cap C| \geqslant n/16$ and $|C_1 \cap B| \geqslant n/8$, yielding $e_{G_m}(A_1, C_1) \geqslant n^2 / 128 > \varepsilon^2 n^2$. Thus $G_m$ admits no $(\varepsilon, K)$-nice partition;
  - conversely, $(\emptyset, B, C, D)$ is an $(\varepsilon, \max(K, 1))$-nice partition of $G_m^{\mathrm{rev}}$ once $\max(K, 1)\varepsilon n \geqslant 1/2$, because $e_{G_m^{\mathrm{rev}}}(D, C \cup D) = e_{G_m}(C \cup D, D) = 0$.

  (In the proof of Theorem 4.1, passing to $G^{\mathrm{rev}}$ when needed introduces no obstruction because containing an antidirected Hamilton cycle is invariant under reversing all arcs.)
- **Formalized counterexample and sharp repair**:
  - `Papers.arxiv_2511_11302.exists_not_nicePartition_of_not_isRobustOutExpander` (`Papers/arxiv_2511_11302/NicePartition.lean`, backed by `nonExpanderAsymmetricGraph` and `not_isNicePartition_nonExpanderAsymmetricGraph`) proves that for every $K \geqslant 0$, small $\varepsilon, \tau, \nu > 0$, and $n_0$, there exist arbitrarily large even-order oriented graphs $D$ with $\sigma_{+-}(D) \geqslant (3n + 2)/4$ failing $(\nu, \tau)$-out-expansion that admit no $(\varepsilon, K)$-nice partition, whereas $D^{\mathrm{rev}}$ admits one.
  - `Papers.arxiv_2511_11302.exists_nicePartition_of_not_isRobustOutExpander` (`Papers/arxiv_2511_11302/NicePartition.lean`) formalizes the sharp disjunctive conclusion (`IsNicePartition D ε (2 * c₀ + 12) ... ∨ IsNicePartition D.reverse ε (2 * c₀ + 12) ...`), and `non_expander_hasAntiDirectedHamiltonCycle` (`MainTheorem.lean`) reduces the `D.reverse` branch via `hasAntiDirectedHamiltonCycle_reverse_iff`.

### 3. Even-Order Standing Hypothesis in Theorem 4.1 (Section 4)

- **Compiled statement**: Theorem 4.1 states:
  > *Let $0 < 1/n \ll \nu \leqslant \tau \ll 1$. Suppose $G$ is an $n$-vertex oriented graph with $\sigma_{+-}(G) \geqslant (3n+2)/4$. If $G$ is not a robust $(\nu,\tau)$-outexpander, then it contains an antidirected Hamilton cycle.*
- **Standing even-order requirement**: Section 2 remarks that *"an antidirected cycle must have an even number of vertices"*, and Theorem 1.3 restricts to *"even $n \geqslant n_0$"*; `Papers.arxiv_2511_11302.not_hasAntiDirectedHamiltonCycle_of_odd` (`Papers/arxiv_2511_11302/MainTheorem.lean`) formally verifies that no odd-order digraph admits an antidirected Hamilton cycle. Accordingly, `non_expander_hasAntiDirectedHamiltonCycle` explicitly includes the standing `Even (Fintype.card V)` hypothesis while matching the quantifier hierarchy `0 < 1/n ≪ ν ≤ τ ≪ 1` verbatim.
