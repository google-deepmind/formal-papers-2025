# Formalization of `arxiv-2507.10114`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: Note on extremal problems about connected subgraph sums  
**Authors**: Stijn Cambie, Carla Groenland  
**Venue**: *Graphs and Combinatorics* (2026), DOI `10.1007/s00373-026-03026-8`  
**Source Version**: `arXiv:2507.10114v1` (`main.tex`)  
**Umbrella Module**: [`Papers/arxiv_2507_10114.lean`](Papers/arxiv_2507_10114/) (`Papers.arxiv_2507_10114`)

## Source & Attribution

- **Title**: *Note on extremal problems about connected subgraph sums*
- **Author(s)**: Stijn Cambie, Carla Groenland
- **Copyright**: Copyright © 2025 Stijn Cambie, Carla Groenland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10114 (`arXiv:2507.10114v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every formalizable definition, equation, lemma, proposition, theorem, figure, counterexample, and extremal weighting in Sections 1–4 of the compiled LaTeX manuscript (`main.tex`, lines 93–393) is proved inside `namespace Papers.arxiv_2507_10114`. (The Section 3 prose remark citing Axenovich–Caro–Yuster `[ACY23]` and the Section 4 open research problem `Question 4.1` on trees are background discussion rather than claims proved in this manuscript.)

### Prefix-Sum Sidon Count in Proposition 3.2

- **Source location (`main.tex`, `arXiv:2507.10114v1`, Section 3, lines 256–262)**:
  Proposition 3.2 states literally that "$M(P_n)$ is the smallest integer $N$ such that there is a Sidon set $S \subseteq \{1, \dots, N\}$ of size $n$," arguing via prefix sums $s_k = \sum_{i=1}^k c(v_i)$ and their differences $s_k - s_j$.
- **Mathematical observation**:
  - The prefix sums $s_k = \sum_{i=1}^k c(v_i)$ for $k \in \{1, \dots, n\}$ omit the empty prefix $s_0 = 0$. Initial subpath sums $\sum_{i=1}^k c(v_i) = s_k - 0$ are positive differences against $s_0 = 0$, whereas interior subpath sums have the form $s_k - s_j$ with $1 \le j < k \le n$.
  - Requiring only $\{s_1, \dots, s_n\} \subseteq \{1, \dots, N\}$ to be a Sidon set permits a collision $s_k - 0 = s_m - s_j$ (equivalently $s_k + s_j = s_m$). Shifting to $S = \{0, s_1, \dots, s_n\} \subseteq \{0, \dots, N\}$ gives a Sidon set of size $n + 1$ in $\{0, \dots, N\}$ (equivalently $\{1, s_1 + 1, \dots, s_n + 1\} \subseteq \{1, \dots, N + 1\}$).
  - At $n = 2$, $S = \{1, 2\} \subseteq \{1, 2\}$ is a $2$-element Sidon set (corresponding to weights $(1, 1)$), whereas every SSD weighting on $P_2$ forces $M(P_2) = 3 \neq 2$.
  - At $n = 3$, $S = \{1, 2, 4\} \subseteq \{1, \dots, 4\}$ is a $3$-element Sidon set (corresponding to weights $(1, 1, 2)$), whereas every SSD weighting of $P_3$ forces $M(P_3) = 6 \neq 4$ (attained by $(1, 3, 2)$).
- **Compiling Lean refutations and repaired theorems (`SubgraphSumDistinct.lean`)**:
  - `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_two` (`M(P_2) = 3`) and `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_two` refute the literal $n$-element $\{1, \dots, N\}$ characterization at $n = 2$.
  - `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_three` (`M(P_3) = 6`) and `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_three` refute it at $n = 3$.
  - `Papers.arxiv_2507_10114.minSSDTotal_pathGraph` proves the sharp characterization equating $M(P_n)$ with the least $N$ such that $\{0, \dots, N\}$ contains a Sidon set of cardinality $n + 1$, and `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_add_one` proves the shifted $\{1, \dots, N\}$ characterization for $M(P_n) + 1$.

### Routine Source Conventions

- **Nonempty connected subgraphs**: Equation (1) (`main.tex`, line 107), Figure 1 (`line 198`), the proof of Theorem 1.3 (`line 231`), and Figure 2 (`lines 266–296`, e.g., $M(P_6) = 25$ and $M(C_4) = 13$) exclude the empty vertex subset; informal shorthand including `0` in `main.tex` lines 114 and 202 reflects this standard convention.
- **Vertex-set typographic slips**: `main.tex` lines 139 (`thr:12n^3`) and 157 (`lem:2n`) write `c' : V(G) → \mathbb{Z}^+` and line 164 writes $S(G_1, c) = S(G_2, c')$ for `c' : V(G') → \mathbb{Z}^+` and $S(G, c) = S(G', c')$.
- **Standing positivity and index hypotheses**: `main.tex` Proposition 3.3 implicitly assumes $1 \le n$ for $m(S_{n+1}) \le 2m(K_n)$ (since `m(K_0) = 0`) and $2 \le n$ for $m(C_n) \le 2m(P_{n-1})$ (formalized explicitly); Section 4 line 327 takes positive integer weights $c : V(G) \to \mathbb{Z}^+$ (as in eq. (1)) with $N < n^3 / 100$.

## Module Overview

| Module | Mathematical Content |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2507_10114/Defs.lean) | Connected subgraph sums $S(G, c)$, subgraph/induced-subgraph equivalences, disjoint union invariance, Sperner bound, realizable families $S(G; N)$, SSD weightings, $M(G)$, $m(G)$, containment monotonicity, and $M(K_n) = 2^n - 1$. |
| [`Reconstruction.lean`](Papers/arxiv_2507_10114/Reconstruction.lean) | Power-of-two reconstruction lemma, Theorem 1.2, Solomon Lo's conjecture, disconnected and unequal-order counterexamples, Erdős–Turán Sidon set construction in $\{1, \dots, 4n^2\}$, Theorem 1.3 ($12n^2$ vertex bound, $12n^3$ total bound, connected arbitrary-order case), and Section 4 cubic optimality ($S(K_n; N) \subseteq S(K_n^-; N)$ for $100 N < n^3$). |
| [`SubgraphSumDistinct.lean`](Papers/arxiv_2507_10114/SubgraphSumDistinct.lean) | Connected induced subgraphs of paths as closed intervals, repaired path–Sidon characterizations of $M(P_n)$ and $M(P_n) + 1$, refutations of the literal $n$-element Sidon claim at $n = 2, 3$, and comparison bounds between $m(K_n), m(S_{n+1})$ and $m(P_n), m(C_n)$. |
| [`OptimalWeightings.lean`](Papers/arxiv_2507_10114/OptimalWeightings.lean) | Exact SSD optimality proofs for Figure 2: $M(P_6) = 25$, $m(P_6) = 7$ (via `![2, 1, 7, 6, 5, 4]`), and $M(C_4) = 13$, $m(C_4) = 6$ (via `![2, 1, 4, 6]`). |
| [`../arxiv-2507.10114.lean`](Papers/arxiv_2507_10114/) | Top-level umbrella re-exporting all submodules. |

## Source-to-Declaration Correspondence

All declarations live in `namespace Papers.arxiv_2507_10114`.

| Compiled Source Location (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 1, eq. (1) (`lines 104–116`) | `Papers.arxiv_2507_10114.connectedSubgraphSums`, `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_subgraph`, `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_isInduced_subgraph`, `Papers.arxiv_2507_10114.connectedSubgraphSums_top` | Nonempty connected induced subgraphs, Mathlib `Subgraph.Connected` equivalence, and $K_n$ nonempty subset sums. |
| Section 1, Sperner bound (`lines 121–122`) | `Papers.arxiv_2507_10114.ncard_connected_sum_mem_le_choose`, `Papers.arxiv_2507_10114.ncard_connected_sum_mem_Ico_le_choose`, `Papers.arxiv_2507_10114.ncard_connectedSubgraphSums_inter_le_choose`, `Papers.arxiv_2507_10114.ncard_connectedSubgraphSums_inter_Ico_le_choose` | At most $\binom{n}{\lfloor n/2 \rfloor}$ connected subsets (and distinct sums) in intervals of length strictly below $\min_v c(v)$. |
| Section 1, $S(G; N)$ (`line 124`) | `Papers.arxiv_2507_10114.subgraphSumCollections`, `Papers.arxiv_2507_10114.subgraphSumCollections_eq_of_iso` | Graph-realizable collections of subgraph sum sets at total weight $N$. |
| Section 1, Conjecture 1.1 (`lines 125–128`) | `Papers.arxiv_2507_10114.subgraphSumCollections_two_pow_sub_one_ne` | Solomon Lo's conjecture: $S(G_1; 2^n - 1) \neq S(G_2; 2^n - 1)$ for non-isomorphic $n$-vertex $G_1, G_2$ ($G_1$ connected). |
| Section 1, Theorem 1.2 (`\label{thm:2^n-1}`, `lines 133–136`) | `Papers.arxiv_2507_10114.exists_weight_sum_eq_two_pow_sub_one_reconstructs` | Unique reconstruction weighting $c : V \to \{1, \dots, 2^n - 1\}$ with $c(G) = 2^n - 1$. |
| Section 1, Theorem 1.3 (`\label{thr:12n^3}`, `lines 138–140`) | `Papers.arxiv_2507_10114.exists_weight_le_twelve_mul_sq_reconstructs`, `Papers.arxiv_2507_10114.finite_of_connected_of_bddAbove_connectedSubgraphSums` | Reconstruction with $c(v) \le 12n^2$ and $c(G) \le 12n^3$, including the connected arbitrary-order case. |
| Section 1, disjoint union remark (`line 144`) | `Papers.arxiv_2507_10114.connectedSubgraphSums_sum`, `Papers.arxiv_2507_10114.connectedSubgraphSums_sum_self` | Disjoint union invariance $S(G \oplus_g G, c \sqcup c) = S(G, c)$. |
| Section 2, Lemma 2.1 (`\label{lem:2n}`, `lines 153–158`) | `Papers.arxiv_2507_10114.connectedSubgraphSums_powersOfTwo_iso` | Power-of-two weighting $c(v_i) = 2^{i-1}$ determines connected $G$ among $n$-vertex graphs. |
| Section 2, Figure 1 (`\label{fig:lemma_disconnected}`, `lines 166–200`) | `Papers.arxiv_2507_10114.exists_disconnected_same_connectedSubgraphSums_not_iso` | Disconnected $K_3 \oplus K_1$ vs $S_4$ on $4$ vertices both realizing $\{1, \dots, 8\}$. |
| Section 2, $K_n$ vs $P_{2^n-1}$ (`line 202`) | `Papers.arxiv_2507_10114.connectedSubgraphSums_top_powersOfTwo`, `Papers.arxiv_2507_10114.connectedSubgraphSums_pathGraph_ones`, `Papers.arxiv_2507_10114.connected_non_iso_same_connectedSubgraphSums` | Necessity of $|V(G')| = |V(G)|$ in Lemma 2.1 for $n \ge 2$. |
| Section 2, Claim 2.2 (`lines 212–214`) | `Papers.arxiv_2507_10114.exists_finset_Icc_card_eq_isAddSidon` | Erdős–Turán Sidon subset $S \subseteq \{1, \dots, 4n^2\}$ of cardinality $n$. |
| Section 3, Definition 3.1 & $M(G), m(G)$ (`lines 241–252`) | `Papers.arxiv_2507_10114.IsSSD`, `Papers.arxiv_2507_10114.isSSD_iff_subgraph`, `Papers.arxiv_2507_10114.minSSDTotal`, `Papers.arxiv_2507_10114.minSSDMax`, `Papers.arxiv_2507_10114.minSSDTotal_top`, `Papers.arxiv_2507_10114.minSSDTotal_le_of_isContained`, `Papers.arxiv_2507_10114.minSSDMax_le_of_isContained` | SSD definition, $M(G)$, $m(G)$, containment monotonicity, and $M(K_n) = 2^n - 1$. |
| Section 3, Proposition 3.2 (`lines 256–262`) | `Papers.arxiv_2507_10114.connected_induce_pathGraph_iff`, `Papers.arxiv_2507_10114.pathPrefixSum`, `Papers.arxiv_2507_10114.isAddSidon_range_pathPrefixSum`, `Papers.arxiv_2507_10114.minSSDTotal_pathGraph`, `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_add_one`, `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_two`, `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_two`, `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_three`, `Papers.arxiv_2507_10114.not_minSSDTotal_pathGraph_eq_sInf_Icc_one_three` | Repaired with $(n + 1)$-element Sidon sets in $\{0, \dots, N\}$ and refuted literally at $n = 2, 3$ (see Formalization Notes). |
| Section 3, Figure 2 (`\label{fig:P_n}`, `lines 266–296`) | `Papers.arxiv_2507_10114.isSSD_pathGraph_six_witness`, `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_six`, `Papers.arxiv_2507_10114.minSSDMax_pathGraph_six`, `Papers.arxiv_2507_10114.isSSD_cycleGraph_four_witness`, `Papers.arxiv_2507_10114.minSSDTotal_cycleGraph_four`, `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_four` | Optimal SSD weightings on $P_6$ ($M = 25, m = 7$) and $C_4$ ($M = 13, m = 6$). |
| Section 3, Proposition 3.3 (`lines 304–307`) | `Papers.arxiv_2507_10114.minSSDMax_top_le_starGraph`, `Papers.arxiv_2507_10114.minSSDMax_starGraph_le_two_mul_top`, `Papers.arxiv_2507_10114.minSSDMax_pathGraph_le_cycleGraph`, `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_le_two_mul_pathGraph_pred`, `Papers.arxiv_2507_10114.minSSDMax_pathGraph_pred_le`, `Papers.arxiv_2507_10114.minSSDMax_starGraph_and_cycleGraph_bounds` | Star–clique and path–cycle bounds $m(K_n) \le m(S_{n+1}) \le 2m(K_n)$ and $m(P_n) \le m(C_n) \le 2m(P_{n-1}) \le 2m(P_n)$. |
| Section 4, cubic optimality (`lines 326–331`) | `Papers.arxiv_2507_10114.subgraphSumCollections_top_subset_deleteEdge`, `Papers.arxiv_2507_10114.exists_not_iso_same_connectedSubgraphSums_of_sum_lt`, `Papers.arxiv_2507_10114.nonempty_subgraphSumCollections_top_eleven` | $S(K_n; N) \subseteq S(K_n^-; N)$ whenever $100 N < n^3$, direct strong-reconstruction lower bound, and non-vacuity witness at $n = 11, N = 11$. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2507_10114'
```
