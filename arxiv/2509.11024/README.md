# Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Lingwen Li,
> *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling Numbers*,
> `arXiv:2509.11024v1` (`math.CO`, 2025),
> staged LaTeX source in `main.tex`.

## Formalization Notes

Source file: `main.tex` (Lingwen Li, *Applying Hurlbert's Linear
Optimization Technique to Establish Bounds on Pebbling Numbers*, `arXiv:2509.11024v1`).

---

### Note 1: Odd-Cycle Pebbling Formula in Table 15 (`main.tex:880`)

1. **Source location and verbatim quote (`main.tex`, Section 3.2,
   Table 15, line 880)**:
   > `Cycles & For $k\geq 1$, $\pi(C_{2k})=2^k$ and $\pi(C_{2k+1})=2\left\lfloor (\frac{2k+1}{3}) \right\rfloor+1$ \\`

2. **Mathematical explanation of the discrepancy**:
   - Earlier in Section 1 (`main.tex:59`), the manuscript states the correct exponential formula
     $\pi(C_{2k+1}) = 2\lfloor 2^{k+1}/3 \rfloor + 1$ (proved in
     `Papers.arxiv_2509_11024.cycle_pebbling_odd`).
   - In Table 15 (`main.tex:880`), $2^{k+1}$ is misprinted as $2k + 1$. For $k = 2$ ($C_5$),
     $2\lfloor (2\cdot 2 + 1)/3 \rfloor + 1 = 3$, whereas $\pi(C_5) = 5$.

3. **Compiling Lean counterexample and exact evaluation (`Papers/arxiv_2509_11024/PebblingGame.lean`)**:
   - `Papers.arxiv_2509_11024.table15_odd_cycle_typo_counterexample` proves
     `2 * ((2 * 2 + 1) / 3) + 1 = 3 ∧ ((3 : ℕ∞) ≠ (cycleGraph 5).pebblingNumber)`.
   - `Papers.arxiv_2509_11024.cycle_pebbling_odd` and
     `Papers.arxiv_2509_11024.cycle_five_pebbling_eq_five` verify the exact formula
     `2 * (2 ^ (k + 1) / 3) + 1` and `(cycleGraph 5).pebblingNumber = 5`.

---

### Note 2: Parent-Doubling Scope in the Definition of a Tree Strategy (`main.tex:991-994`)

1. **Source location and verbatim quote (`main.tex`, Section 4.1,
   Definition 4.3 at lines 991–994)**:
   > `The strategy $S(T, r, \omega)$ of a rooted tree $(T,r)$ is a triple $(T,r,\omega)$ including a rooted tree $(T,r)$ and a weight function $\omega$ on $(T,r)$ which satisfies a fundamental property:`
   > `$$\omega(r) = 0, \omega(v^+) = 2\omega(v) \text{ for every } v\in V(G).$$`

2. **Mathematical explanation of the discrepancy**:
   - Reading $\omega(v^+) = 2\omega(v)$ literally for every child $v$ of the root $r$ (so $v^+ = r$)
     forces $0 = \omega(r) = \omega(v^+) = 2\omega(v)$ and hence $\omega(v) = 0$ on the entire tree
     by induction down from $r$. Likewise, vertices outside $T$ have no parent inside $T$ and
     must satisfy $\omega(v) = 0$ (plus $\omega(v) \ge 0$ everywhere) for the Weight Function Lemma
     to hold on nontrivial subtrees.
   - Following Hurlbert's linear optimization framework, the doubling relation
     $\omega(v^+) = 2\omega(v)$ applies strictly to non-root vertices $v \in V(T) \setminus \{r\}$
     whose parent $v^+$ is *not* the root ($v^+ \ne r$), together with $\omega(v) \ge 0$ and
     $\omega(v) = 0$ for $v \notin V(T)$. (The paper implicitly uses this standard convention in
     Figure 16, Figure 19, and Figure 21, where neighbors of $r$ carry positive weights.)

3. **Compiling Lean counterexample and adjusted formulation (`Papers/arxiv_2509_11024/WeightFunctionLemma.lean`)**:
   - `Papers.arxiv_2509_11024.literalStrategy_eq_zero` proves that any weight function satisfying
     `IsLiteralStrategy` (unguarded parent-doubling including $v^+ = r$) vanishes identically on
     `T.verts`.
   - `Papers.arxiv_2509_11024.literalStrategy_refuted_on_path` proves that on `pathGraph 3`
     rooted at `0`, the canonical path weight function `(0, 2, 1)` fails `IsLiteralStrategy` while
     satisfying the repaired predicate `Papers.arxiv_2509_11024.Strategy`.

---

### Note 3: All-Vertex Minimum in the Definition of $\kappa$ (`main.tex:1165`, `1295`, `1333`)

1. **Source location and verbatim quote (`main.tex`, Section 4.3,
   lines 1165, 1295, and 1333)**:
   > `$$\kappa = \min\left\{ \sum_{i=1}^{k} \omega_i(v_1), \sum_{i=1}^{k} \omega_i(v_2), \dots, \sum_{i=1}^{k} \omega_i(v_n) \right\} \subseteq \mathbb{Z}.$$`

2. **Mathematical explanation of the discrepancy**:
   - Since $\omega_i(r) = 0$ for every $r$-strategy $\omega_i$, taking the minimum over *all*
     vertices $v \in V(G)$ (including the root $r$) yields $\kappa = 0$, making $\chi / \kappa$
     undefined.
   - In the proof immediately following (`main.tex:1169`), $\kappa$ is used exclusively to lower-bound
     $\sum_{v \ne r} (\sum_{i=1}^k \omega_i(v)) C(v)$ over non-root vertices $v \ne r$, and the
     numerical evaluations $\kappa = 4$ (Petersen) and $\kappa = 6$ ($B_4$) take the minimum over
     $V(G) \setminus \{r\}$.

3. **Compiling Lean verification and repair (`Papers/arxiv_2509_11024/WeightFunctionLemma.lean`)**:
   - `Papers.arxiv_2509_11024.min_all_vertices_weight_eq_zero` (and
     `min_all_vertices_natWeight_eq_zero`) prove that the all-vertex minimum equals `0`.
   - `Papers.arxiv_2509_11024.linear_combination_root_bound` and
     `Papers.arxiv_2509_11024.linear_combination_pebbling_bound` use the non-root minimum
     `(Finset.univ.erase r).inf' hne (fun v ↦ ∑ i, w i v)`.

---

### Note 4: Figure 21 Weight Sum (`396` vs. `395`) and $T_3$ Edge Label for $B_4$ (`main.tex:1327-1357`)

1. **Source location and verbatim quote (`main.tex`, Section 4.3,
   Theorem 4.8 proof and Figure 21, lines 1333–1357)**:
   > `$$\kappa = \min\left\{ \sum_{i=1}^{k} \omega_i(v_1), \sum_{i=1}^{k} \omega_i(v_2), \dots, \sum_{i=1}^{k} \omega_i(v_n) \right\} = 6,$$`
   > `and`
   > `$$\chi = \sum_{i=1}^{k} \left( \sum_{v \neq r} \omega_i(v) \right) = 395.$$`
   > `Thus, we can compute: $\pi(G) \leq \frac{\chi}{\kappa} + 1 \approx 66.8$. Therefore, we conclude: $\pi(G) \leq 66$.`

2. **Mathematical explanation of the discrepancy**:
   - Inspecting the six Figure 21 images (`the_Bruhat_Strategy_1.png`, `the_Bruhat_Strategy_2.png`,
     `the_Bruhat_Strategy_3.png`), the individual strategy weight sums are:
     $w(T_1) = 70$, $w(T_2) = 71$, $w(T_3) = 64$, $w(T_4) = 63$, $w(T_5) = 63$, $w(T_6) = 65$, whose
     exact sum is $\chi = 396$ (not $395$). With $\kappa = 6$, this gives
     $\chi / \kappa + 1 = 396 / 6 + 1 = 67$ (whereas $395 / 6 + 1 = 66.833\ldots$ would still
     yield $\lfloor 66.833\ldots \rfloor = 66$).
   - Additionally, in `the_Bruhat_Strategy_2.png` ($T_3$), the vertex $v_{20}$ (weight $1$) is drawn
     connected by a thick tree edge to $v_{24}$ (weight $8$), which violates the parent-doubling
     condition $\omega(v_{24}) = 2\omega(v_{20})$; attaching $v_{20}$ instead to its neighbor
     $v_{19}$ (weight $2$) yields a valid tree strategy with the same vertex weights.
   - The theorem statement $\pi(B_4) \le 66$ (Theorem 4.8, `main.tex:1321-1325`) is
     nonetheless **true**, and is proved directly via the linear optimization method using a family
     of $7$ rooted tree strategies (with one counted with multiplicity $2$) satisfying $\kappa = 8$
     and $\chi = 522$, giving $\lfloor 522 / 8 \rfloor + 1 = 65 + 1 = 66$.

3. **Compiling Lean verification and proof of $\pi(B_4) \le 66$ (`Papers/arxiv_2509_11024/Applications.lean`)**:
   - `Papers.arxiv_2509_11024.fig21_bruhat_weight_sum_eq_396` formally verifies the individual
     weights $(70, 71, 64, 63, 63, 65)$, total sum $396 \ne 395$, $\kappa = 6$, $396 / 6 + 1 = 67$,
     and the $(v_{24}, v_{20})$ vs. $(v_{19}, v_{20})$ tree-strategy check.
   - `Papers.arxiv_2509_11024.bruhat4_pebbling_le_66` formally proves
     `weakBruhatFour.pebblingNumber ≤ 66` using `weakBruhatFour_vertexTransitive` and the
     verified $8$-strategy certificate (`κ = 8`, `χ = 522`).

---

### Note 5: Greedy/Maximum Path Partition Requirement in the Rooted Tree Formula (`main.tex:1364-1368`)

1. **Source location and verbatim quote (`main.tex`, Section 4.3,
   Theorem 4.9 at lines 1364–1368)**:
   > `Let $T$ be a tree with a root $r$. The pebbling number $\pi(T, r)$ is given by:`
   > `$$\pi(T, r)=\sum_{P \in \mathcal{P}} 2^{e_P}-|\mathcal{P}|+1,$$`
   > `where $e_P$ denotes the length (number of edges) of the path $P$, and $\mathcal{P}$ represents the set of edge-disjoint paths whose union forms $T$.`

2. **Mathematical explanation of the discrepancy**:
   - An arbitrary edge-disjoint path decomposition of $(T, r)$ need not achieve $\pi(T, r)$: any
     such partition yields a valid lower bound, whereas equality holds specifically for a
     *maximum* (Chung's greedy longest-path) rooted path partition.
   - On the 5-vertex broom tree (`0 - 1 - 2 - 3` with `1 - 4`, rooted at `0`), the non-greedy
     edge-disjoint path partition `{(0-1-4), (1-2-3)}` yields
     $(2^2 - 1) + (2^2 - 1) + 1 = 7$, while the greedy partition `{(0-1-2-3), (1-4)}` yields the
     exact rooted pebbling number $\pi(T, 0) = (2^3 - 1) + (2^1 - 1) + 1 = 9$.

3. **Compiling Lean counterexample and amended theorem (`Papers/arxiv_2509_11024/Applications.lean`)**:
   - `Papers.arxiv_2509_11024.tree_pebbling_arbitrary_partition_counterexample` formally verifies
     the $7 < 9 = \pi(\mathrm{broomTree}, 0)$ counterexample on `SimpleGraph.broomTree`.
   - `Papers.arxiv_2509_11024.tree_root_pebbling_number` (and `tree_root_pebbling_number_sub`)
     prove the exact formula under `SimpleGraph.IsGreedyRootedPathPartition P` (guaranteed to exist
     for every finite rooted tree by `SimpleGraph.exists_greedyRootedPathPartition`).

---

### Note 6: Missing Vertex-Transitivity or Per-Root Condition for the Global Linear-Combination Bound (`main.tex:1151-1178`)

1. **Source location and verbatim quote (`main.tex`, Section 4.3,
   lines 1151–1178)**:
   > `Consider a graph with strategies $S\left(T_1, r, \omega_1\right)$, $S\left(T_2, r, \omega_2\right)$, \dots, $S\left(T_k, r, \omega_k\right)$. ...`
   > `As our goal is to ensure the configuration is $r$-solvable, we conclude:`
   > `$$\pi(G) \leq \frac{\chi}{\kappa} + 1.$$`

2. **Mathematical explanation of the discrepancy**:
   - A family of strategies $S(T_i, r, \omega_i)$ at a **single** fixed root $r$ bounds only the
     rooted pebbling number $\pi(G, r) \le \lfloor \chi / \kappa \rfloor + 1$ (since the Weight
     Function Lemma applies to $r$-unsolvable configurations). Promoting this to the global
     pebbling number $\pi(G) = \max_v \pi(G, v)$ requires either vertex-transitivity (as in the
     paper's Petersen and $B_4$ applications) or a strategy family at every root $v \in V(G)$.
   - Without vertex-transitivity, a single-root family need not bound $\pi(G)$: on the path graph
     $P_3$ (`0 - 1 - 2`) rooted at its center vertex $r = 1$, the two single-edge strategies on
     $\{(1, 0)\}$ with weights $(1, 0, 0)$ and $\{(1, 2)\}$ with weights $(0, 0, 1)$ give
     $\kappa = 1 > 0$ and $\chi = 2$, yielding $\chi / \kappa + 1 = 3 = \pi(P_3, 1)$, which is
     strictly smaller than $\pi(P_3) = 4$.

3. **Compiling Lean counterexample and amended theorems (`Papers/arxiv_2509_11024/WeightFunctionLemma.lean`)**:
   - `Papers.arxiv_2509_11024.linear_combination_non_vertex_transitive_counterexample` proves that
     these two strategies on `pathGraph 3` rooted at `1` satisfy `IsNatTreeStrategy` and `Strategy`
     with `κ = 1`, `χ = 2`, `(pathGraph 3).rootPebblingNumber 1 = 3 ≤ 2 / 1 + 1`, and
     `((2 / 1 + 1 : ℕ) : ℕ∞) < (pathGraph 3).pebblingNumber = 4`.
   - `Papers.arxiv_2509_11024.linear_combination_root_bound` proves the unconditional rooted bound
     `G.rootPebblingNumber r ≤ χ / κ + 1`, `Papers.arxiv_2509_11024.linear_combination_pebbling_bound`
     proves the global bound under vertex-transitivity, and
     `Papers.arxiv_2509_11024.linear_combination_pebbling_bound_of_forall_roots` proves the
     global bound from a strategy family at every root `r : V`.

---

### Standing-Assumption Notes

- **Positivity / nonemptiness of graph orders ($n \ge 1$)**: Theorems for paths `P_n`, cycles
  `C_{2k}` / `C_{2k+1}`, and trees `(T, r)` carry their standard nonemptiness/order bounds
  (`1 ≤ n`, `1 ≤ k`, `2 ≤ n` in `path_total_weight_unsolvable`).
- **Petersen Figure 19 TikZ coloring (`main.tex:1273-1287`)**: In the TikZ drawing of strategy 3
  in Figure 19, edges `(4, 9)` and `(5, 10)` connecting vertices labeled `1` and `2` were left
  black rather than red; the mathematical vertex weights and spanning tree structure (`T_3` with
  those two parent edges) are valid and yield `κ = 4`, `χ = 36`, `π(P) = 10` as proved in
  `Papers.arxiv_2509_11024.Applications`.

## Source & Attribution

- **Title**: *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling Numbers*
- **Author(s)**: Lingwen Li
- **Copyright**: Copyright © 2025 Lingwen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11024 (`arXiv:2509.11024v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, corollaries, theorems, and graph examples in
`main.tex` (`arXiv:2509.11024v1`, Sections 1–4 and Table 15) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and no imported megatheorems. Both the Lemke–Kleitman zero-sum theorem (proved via
Chung's divisor-grid pebbling argument), the exact cycle pebbling formulas `π(C_{2k})` and
`π(C_{2k+1})`, hypercube pebbling `π(Q_d) = 2 ^ d` (via Chung's 2-pebbling induction), Hurlbert's
Weight Function Lemma, Chung's rooted tree pebbling formula, and the upper bound `π(B_4) ≤ 66` for
the fourth weak Bruhat graph are proved directly in Lean under standard Lean axioms. Six
statement/diagram discrepancies identified in the manuscript (together with compiling
counterexamples and amended formulations) are documented in `## Formalization Notes`.

Reusable mathematical foundations added to `PaperLib/` (building atop upstream
`PaperLib.Combinatorics.GraphPebbling.{Defs,PebblingNumber,WeightBound}` and
`PaperLib.Combinatorics.SimpleGraph.{SubtreeHull,HammingGraph}`):

- `PaperLib.Combinatorics.Additive.LemkeKleitman`: proof of the Lemke–Kleitman theorem via
  divisor-grid `(p₁, …, p_r)`-pebbling (`ZMod.lemkeKleitman`, `AddCommGroup.lemkeKleitman_zmod`).
- `PaperLib.Combinatorics.GraphPebbling.Rooted`: rooted pebbling universality and `ℕ∞`-valued
  rooted pebbling numbers (`SimpleGraph.rootPebblingNumber`), `π(G) = ⨆ r, π(G, r)`, finiteness
  iff preconnected, and distance lower bounds `2 ^ dist(u, r) ≤ π(G, r)`.
- `PaperLib.Combinatorics.GraphPebbling.PathGraph`: exact rooted and global pebbling numbers
  of finite paths (`SimpleGraph.rootPebblingNumber_pathGraph`, `SimpleGraph.pebblingNumber_pathGraph`)
  and concrete separation witnesses (`P_3`, edgeless `⊥ : SimpleGraph (Fin 2)`).
- `PaperLib.Combinatorics.GraphPebbling.WeightMethod`: Hurlbert's rooted subtree
  strategies (`SimpleGraph.IsTreeStrategy`, `SimpleGraph.IsNatTreeStrategy`), Weight Function
  Lemma, linear-optimization / strategy-family upper bounds, and exact even/odd cycle pebbling
  numbers (`SimpleGraph.pebblingNumber_cycleGraph_even`, `SimpleGraph.pebblingNumber_cycleGraph_odd`).
- `PaperLib.Combinatorics.GraphPebbling.TreeFormula`: rooted path partitions, greedy rooted
  path partitions, Chung's rooted tree pebbling theorem (`SimpleGraph.rootPebblingNumber_tree_eq`),
  and the 5-vertex broom tree sharpness witness (`SimpleGraph.broomTree_rootPebblingNumber_witness`).

## Module Overview

Entry point: `Papers.arxiv_2509_11024` (`Papers/arxiv_2509_11024.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_11024/Preliminaries.lean` | Section 2 & Figures 1, 20 | Bridges to `SimpleGraph` order, size, degree, subgraphs, paths, cycles, trees, Petersen graph symmetry (`petersen_vertexTransitive`), and fourth weak Bruhat graph `B_4` (`weakBruhatFour`, `weakBruhatFourIsoSymFour`, `weakBruhatFour_vertexTransitive`). |
| `Papers/arxiv_2509_11024/PebblingGame.lean` | Sections 1, 3.1–3.2, Table 15 | `lemke_kleitman_zeroSum`, `cycle_pebbling_even`, `cycle_pebbling_odd`, pebbling game API, `path_root_choice` (with endpoint iff), `path_pebbling_number`, `pebbling_number_ge_order`, `complete_graph_pebbling_number`, elementary `P_3`-split `cycle_five_pebbling_le_five`, `cycle_five_pebbling_eq_five`, `petersen_pebbling_eq_ten`, `hypercube_pebbling_number`, and `table15_odd_cycle_typo_counterexample`. |
| `Papers/arxiv_2509_11024/WeightFunctionLemma.lean` | Sections 4.1–4.2 & 4.3 (general bound) | `pathWeight`, `path_total_weight_unsolvable`, `path_base_case_weight`, `IsLiteralStrategy` refutation and repaired `Strategy`, `weight_function_lemma`, `ℕ∞`-valued `lpOptBound`, `rootPebblingNum_le_lpOptBound` (for all finite graphs), `linear_combination_pebbling_bound`, `linear_combination_pebbling_bound_of_forall_roots`, `linear_combination_non_vertex_transitive_counterexample`, and `min_all_vertices_weight_eq_zero`. |
| `Papers/arxiv_2509_11024/Applications.lean` | Section 4.3 & Figures 19, 21 | LP Petersen proof (`petersen_pebbling_eq_ten_lp`), fourth weak Bruhat graph bound (`bruhat4_pebbling_le_66`), Figure 21 discrepancy (`fig21_bruhat_weight_sum_eq_396`), rooted tree formula (`tree_root_pebbling_number`, `tree_graph_pebbling_number`), and `tree_pebbling_arbitrary_partition_counterexample`. |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Lemma 1.1 (`main.tex:39-44`, Lemke–Kleitman) | `Papers.arxiv_2509_11024.lemke_kleitman_zeroSum` |
| Section 1, Lemma 1.2 (`main.tex:55-61`, cycles `C_{2k}`, `C_{2k+1}`) | `Papers.arxiv_2509_11024.cycle_pebbling_even`, `Papers.arxiv_2509_11024.cycle_pebbling_odd` |
| Section 2, Definitions 2.1–2.5 & Example 2.6 (`main.tex:71-301`, Figures 1–6) | `Papers.arxiv_2509_11024.graphOrder`, `Papers.arxiv_2509_11024.graphSize`, `Papers.arxiv_2509_11024.subgraph_le_iff_verts_and_edgeSet`, `Papers.arxiv_2509_11024.petersen`, `Papers.arxiv_2509_11024.petersen_degree_three`, `Papers.arxiv_2509_11024.petersen_vertexTransitive` |
| Section 3.1, Pebbling Game definitions (`main.tex:432-460`) | `Papers.arxiv_2509_11024.PebblingConfig`, `Papers.arxiv_2509_11024.configSize`, `Papers.arxiv_2509_11024.pebblingMove`, `Papers.arxiv_2509_11024.IsRSolvable`, `Papers.arxiv_2509_11024.IsSolvable`, `Papers.arxiv_2509_11024.rootPebblingNumber`, `Papers.arxiv_2509_11024.pebblingNumber`, `Papers.arxiv_2509_11024.pebblingNumber_eq_iSup_rootPebblingNumber` |
| Section 3.2, Lemma 3.1 (`main.tex:465-469`, root choice on `P_n`) | `Papers.arxiv_2509_11024.path_root_choice` |
| Section 3.2, Lemma 3.2 (`main.tex:476-480`, path pebbling number) | `Papers.arxiv_2509_11024.path_pebbling_number` |
| Section 3.2, Lemma 3.3 (`main.tex:511-516`, `|V(G)| ≤ π(G)`) | `Papers.arxiv_2509_11024.pebbling_number_ge_order` |
| Section 3.2, Example 3.4 (`main.tex:528-531`, complete graph `K_n`) | `Papers.arxiv_2509_11024.complete_graph_pebbling_number` |
| Section 3.2, Lemma 3.6 & Corollary 3.7 (`main.tex:594-598`, `708-712`, Figures 10–12, `C_5`) | `Papers.arxiv_2509_11024.cycle_five_pebbling_le_five`, `Papers.arxiv_2509_11024.cycle_five_pebbling_eq_five` |
| Section 3.2, Example 3.5 (`main.tex:539-541`, `714-860`, Petersen) | `Papers.arxiv_2509_11024.petersen_pebbling_eq_ten` |
| Section 3.2, Table 15 (`main.tex:864-891`, hypercubes & odd-cycle typo) | `Papers.arxiv_2509_11024.hypercube_pebbling_number`, `Papers.arxiv_2509_11024.table15_odd_cycle_typo_counterexample` |
| Section 4.1, Lemma 4.1 (`main.tex:909-911`, path total weight) | `Papers.arxiv_2509_11024.pathWeight`, `Papers.arxiv_2509_11024.path_total_weight_unsolvable` |
| Section 4.1, Corollary 4.2 (`main.tex:961-966`, path base case) | `Papers.arxiv_2509_11024.pathMaxUnsolvableConfig`, `Papers.arxiv_2509_11024.path_base_case_weight` |
| Section 4.1, Definition 4.3 (`main.tex:991-996`, tree strategy discrepancy & repair) | `Papers.arxiv_2509_11024.IsLiteralStrategy`, `Papers.arxiv_2509_11024.literalStrategy_eq_zero`, `Papers.arxiv_2509_11024.literalStrategy_refuted_on_path`, `Papers.arxiv_2509_11024.Strategy`, `Papers.arxiv_2509_11024.treeMaxUnsolvableConfig` |
| Section 4.1, Lemma 4.4 (`main.tex:1000-1004`, Weight Function Lemma) | `Papers.arxiv_2509_11024.weight_function_lemma`, `Papers.arxiv_2509_11024.weight_function_lemma_erase` |
| Section 4.2, Corollary 4.5 (`main.tex:1107-1120`, LP bound) | `Papers.arxiv_2509_11024.lpOptBound`, `Papers.arxiv_2509_11024.rootPebblingNum_le_lpOptBound`, `Papers.arxiv_2509_11024.lpOptBound_lt_top_iff_forall_reachable`, `Papers.arxiv_2509_11024.lpOptBound_bot_fin_two_eq_top` |
| Section 4.3, Linear Combination Bound (`main.tex:1151-1178`, discrepancy & repairs) | `Papers.arxiv_2509_11024.linear_combination_root_bound`, `Papers.arxiv_2509_11024.linear_combination_pebbling_bound`, `Papers.arxiv_2509_11024.linear_combination_pebbling_bound_of_forall_roots`, `Papers.arxiv_2509_11024.linear_combination_non_vertex_transitive_counterexample`, `Papers.arxiv_2509_11024.min_all_vertices_weight_eq_zero` |
| Section 4.3, Theorem 4.6 & Lemma 4.7 (`main.tex:1183-1305`, Figure 19, Petersen LP) | `Papers.arxiv_2509_11024.petersen_pebbling_le_ten_lp`, `Papers.arxiv_2509_11024.petersen_pebbling_eq_ten_lp` |
| Section 4.3, Theorem 4.8 (`main.tex:1310-1357`, Figures 20–21, `B_4`) | `Papers.arxiv_2509_11024.weakBruhatFour`, `Papers.arxiv_2509_11024.weakBruhatFourIsoSymFour`, `Papers.arxiv_2509_11024.bruhat4_pebbling_le_66`, `Papers.arxiv_2509_11024.fig21_bruhat_weight_sum_eq_396` |
| Section 4.3, Theorem 4.9 (`main.tex:1364-1392`, rooted trees) | `Papers.arxiv_2509_11024.tree_root_pebbling_number`, `Papers.arxiv_2509_11024.tree_root_pebbling_number_sub`, `Papers.arxiv_2509_11024.tree_graph_pebbling_number`, `Papers.arxiv_2509_11024.tree_pebbling_arbitrary_partition_counterexample` |
