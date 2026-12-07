# Formalization of *When Many Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure* (`arXiv:2508.21749v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, proposition, theorem, and corollary from Mathias Weller and Norbert Zeh, *When Many Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure*.

## Formalization Notes

This note records five local mathematical discrepancies identified during the Lean 4 formalization of:

- **Title**: *When Many Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure*
- **Authors**: Mathias Weller, Norbert Zeh
- **Source**: `arXiv:2508.21749v3`, Discrete Mathematics & Theoretical Computer Science 28:2 (2026), `DOI: 10.46298/dmtcs.16446` (`main.tex`)

All counterexamples and amended theorems below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Upper Bound $t \le (2n-3)!!$ in Observation 8 (`obs:num-trees`)

- **Location**: `main.tex:873-885` (`arXiv:2508.21749v3`).
- **Note**: Observation 8 (`obs:num-trees`) asserts that for $n \ge 5$ and $t \ge 1$, the number of $t$-element subsets of rooted binary phylogenetic trees on $n$ leaves satisfies
  $$\binom{(2n-3)!!}{t} \ge \left(\frac{(2n-3)!!}{t}\right)^t > \frac{(n/2)^{tn}}{t^t},$$
  omitting the upper bound $t \le (2n-3)!!$. Whenever $t > (2n-3)!!$, there are zero $t$-element subsets ($\binom{(2n-3)!!}{t} = 0$), whereas $(n/2)^{tn}/t^t > 0$.
- **Lean 4 Counterexample**: `Papers.arxiv_2508_21749.erratum_obs_num_trees_counterexample` in `Papers/arxiv_2508_21749/ErrataCounterexamples.lean` ($n = 5$, $t = 106 > (2 \cdot 5 - 3)!! = 105$).
- **Formalization**: `Papers.arxiv_2508_21749.obs_num_trees` in `Papers/arxiv_2508_21749/RootedLowerBound.lean` restores the sharp hypothesis `ht_le : t ≤ (2 * n - 3)‼`. In `thm_r_bound` (Theorem 9, `main.tex:889-933`), the omitted regime $t > (2n-3)!!$ is handled directly because the stated lower bound on `minRootedRetic n t` is negative there, so every downstream theorem and corollary holds without extra assumptions (`thm_r_bound_exists` also exposes the explicit existential `∃ S` form for `1 ≤ t ≤ (2 * n - 3)‼`, and `minRootedRetic_isLeast` exposes the `IsLeast` characterization).

### 2. Missing Upper Bound $t \le (2n-5)!!$ in Observation 13 (`obs:u-num-trees`)

- **Location**: `main.tex:984-996` (`arXiv:2508.21749v3`).
- **Note**: Observation 13 (`obs:u-num-trees`) asserts that for $n \ge 6$ and $t \ge 1$, the number of $t$-element subsets of unrooted binary phylogenetic trees on $n$ leaves satisfies
  $$\binom{(2n-5)!!}{t} \ge \left(\frac{(2n-5)!!}{t}\right)^t > \frac{((n-1)/2)^{t(n-1)}}{t^t},$$
  omitting the upper bound $t \le (2n-5)!!$. Whenever $t > (2n-5)!!$, $\binom{(2n-5)!!}{t} = 0 < ((n-1)/2)^{t(n-1)}/t^t$.
- **Lean 4 Counterexample**: `Papers.arxiv_2508_21749.erratum_obs_u_num_trees_counterexample` in `Papers/arxiv_2508_21749/ErrataCounterexamples.lean` ($n = 6$, $t = 106 > (2 \cdot 6 - 5)!! = 105$).
- **Formalization**: `Papers.arxiv_2508_21749.obs_u_num_trees` in `Papers/arxiv_2508_21749/UnrootedLowerBound.lean` adds `ht_le : t ≤ (2 * n - 5)‼`, and `thm_u_r_bound` (Theorem 17, `main.tex:1181-1222`) handles $t > (2n-5)!!$ directly so all downstream unrooted lower bounds and asymptotic corollaries hold cleanly (`thm_u_r_bound_exists` also exposes the explicit existential `∃ S` form for `1 ≤ t ≤ (2 * n - 5)‼`, and `minUnrootedRetic_isLeast` exposes the `IsLeast` characterization).

### 3. Arbitrary Spanning-Tree Rigidity Gap in Proposition 14 (`prop:u-num-networks`), Claim (a)

- **Location**: `main.tex:1106-1108` (`arXiv:2508.21749v3`).
- **Note**: The proof of Claim (a) in Proposition 14 (`prop:u-num-networks`) fixes an arbitrary spanning tree $T_s$ of a leaf-connecting unrooted network $N \in \mathcal{N}^u_{n,r}$ and argues that an isomorphism $\phi : (N, \lambda_L, \lambda_E) \to (N, \lambda_L, \lambda_E')$ satisfying $\sigma_{(N,\lambda_L)} \subseteq \lambda_E, \lambda_E'$ forces $\phi(e) = e$ for every edge $e \in Q$ with $\lambda_E(e) \ne 0$, asserting: *"for every edge $e \in Q$ with $\lambda_E(e) \ne 0$, we have $\phi(e) = e$ because $e$ is the only edge with label $\lambda_E(e)$ and $\phi$ respects edge labels."* This conflates $\lambda_E'(\phi(e)) = \lambda_E(e)$ (which holds for an isomorphism to $(N, \lambda_L, \lambda_E')$) with $\lambda_E(\phi(e)) = \lambda_E(e)$. For an arbitrary spanning tree $T_s$, $N$ can admit a nontrivial automorphism $\phi$ fixing all leaves and $T_s$ edgewise while permuting the non-tree edges, giving an isomorphism to $(N, \lambda_L, \lambda_E')$ with $\lambda_E' = \lambda_E \circ \phi^{-1} \ne \lambda_E$ and $\phi(e) \ne e$.
- **Lean 4 Counterexample**: `Papers.arxiv_2508_21749.erratum_prop_u_num_networks_arbitrary_spanning_tree` in `Papers/arxiv_2508_21749/ErrataCounterexamples.lean` ($8$-vertex leaf-connecting network with $n = 2$, $r = 3$, spanning tree `ceTreeAdj`, automorphism swapping vertices $6 \leftrightarrow 7$ and mapping non-tree edge $s(5,6)$ to $s(5,7)$).
- **Formalization**: Using a canonical Trémaux (DFS) spanning tree `canonTremaux` rooted at leaf $1$ (`leafOneVertex`), every non-tree edge connects an ancestor to a descendant in the rooted tree order. At the shallowest non-fixed vertex $v$, the leaf-connecting path exits $v$'s sector into a strict ancestor $b$ of $p = \mathrm{parent}(v)$, giving $b$ four distinct neighbors $\{p_b, c_b, a, \phi(a)\}$ in $N$ and contradicting degree $3$. Formalized in `Papers.arxiv_2508_21749.uRetLabIso_eq` (`Papers/arxiv_2508_21749/UnrootedNetworks.lean`), yielding `prop_u_num_networks`, `cor_u_num_net_tree_pairs`, `thm_u_r_bound`, and all unrooted corollaries.

### 4. Undefined `(r - 2)!` at $r = 1$ in Proposition 14 (`prop:u-num-networks`) and Corollary 16 (`cor:u-num-net-tree-pairs`)

- **Location**: `main.tex:1021-1027, 1129, 1167-1175` (`arXiv:2508.21749v3`).
- **Note**: Both Proposition 14 (`prop:u-num-networks`) and Corollary 16 (`cor:u-num-net-tree-pairs`) quantify over $r \in \mathbb{N}^+$ ($r \ge 1$) while writing $(r - 2)!$ in the upper bounds $n! \cdot (r - 2)! \cdot 2^{2n + 6r - 6}$ and $2^{(t+2)(n + 3r - 3)} \cdot n! \cdot (r - 2)!$, and `main.tex:1129` applies Observation 2 (`obs:binom-bound`) to $(2r - 2)! = (r + (r - 2))!$. At $r = 1$, $r - 2 = -1$ and $(-1)!$ is undefined.
- **Formalization**:
  - `card_leafConnectingNetwork_le`, `prop_u_num_networks` (`Papers/arxiv_2508_21749/UnrootedNetworks.lean`), and `cor_u_num_net_tree_pairs` (`Papers/arxiv_2508_21749/UnrootedLowerBound.lean`) require the sharp hypothesis `hr : 2 ≤ r`.
  - Clean `r = 1` companions without `(r - 2)!` are formalized in `card_leafConnectingNetwork_one_le`, `prop_u_num_networks_one` (`UnrootedNetworks.lean`, proving `|𝒩^u_{n,1}| ≤ (2n - 1)!! ≤ n! * 2^(2n)`), and `cor_u_num_net_tree_pairs_one` (`UnrootedLowerBound.lean`, proving `≤ 2^((t + 2) * n) * n!`), and `thm_u_r_bound` handles $r = 1$ and $r \ge 2$ separately.

### 5. Missing `3 ≤ n + 3r` Guard at $n = 2, r = 0$ in Proposition 15 (`prop:u-num-trees-per-net`)

- **Location**: `main.tex:1138-1159` (`arXiv:2508.21749v3`).
- **Note**: Proposition 15 (`prop:u-num-trees-per-net`) states that every binary unrooted network $N \in \mathcal{N}_{n,r}$ displays at most $\binom{n + 3r - 3}{r} \le 2^{n + 3r - 3}$ trees on $n$ leaves, arguing (`main.tex:1156`) that *"exactly $n$ edges of $N$ are incident to leaves and are, therefore, in every spanning tree of $N$."* At $n = 2$ and $r = 0$, the single-edge tree $K_2$ has only $1 < 2$ edge total (shared by both leaves), $n + 3r - 3 = -1$, and $K_2$ displays $1$ tree, strictly exceeding $2^{2 + 3\cdot 0 - 3} = 2^{-1} = 1/2$.
- **Lean 4 Counterexample**: `Papers.arxiv_2508_21749.erratum_prop_u_num_trees_per_net_two_leaves` in `Papers/arxiv_2508_21749/ErrataCounterexamples.lean` (`K₂` on `Fin 2`, with $1$ edge, displaying $1 > 2^{-1}$ tree).
- **Formalization**: `Papers.arxiv_2508_21749.prop_u_num_trees_per_net` (`Papers/arxiv_2508_21749/UnrootedSpanningTrees.lean`) adds the sharp guard `h3 : 3 ≤ n + 3 * r`, which holds whenever $n \ge 3$ or $r \ge 1$ (so all callers in `cor_u_num_net_tree_pairs`, `cor_u_num_net_tree_pairs_one`, and `thm_u_r_bound` hold unconditionally).

## Source & Attribution

- **Title**: *When Many Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure*
- **Author(s)**: Mathias Weller, Norbert Zeh
- **Copyright**: Copyright © 2026 Mathias Weller, Norbert Zeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21749 (`arXiv:2508.21749v3`); DOI: https://doi.org/10.46298/dmtcs.16446; Discrete Mathematics & Theoretical Computer Science, vol. 28:2, Combinatorics (March 10, 2026) dmtcs:16446
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Package modules**: Concrete leaf modules under `Papers/arxiv_2508_21749/*.lean` (`Papers.arxiv_2508_21749`).
- **Discrepancies & Repairs**: Five local discrepancies in `main.tex` are documented in `## Formalization Notes` and repaired with sharp statements proving all downstream theorems (plus explicit Lean counterexamples in `ErrataCounterexamples.lean`):
  1. Observation 8 (`obs:num-trees`, `obs_num_trees`) requires `t ≤ (2 * n - 3)‼`.
  2. Observation 13 (`obs:u-num-trees`, `obs_u_num_trees`) requires `t ≤ (2 * n - 5)‼`.
  3. Proposition 14 Claim (a) (`prop:u-num-networks`, `uRetLabIso_eq`) requires a Trémaux spanning tree (`canonTremaux`) rather than an arbitrary spanning tree.
  4. Proposition 14 (`prop:u-num-networks`) and Corollary 16 (`cor:u-num-net-tree-pairs`) write `(r - 2)!` for `r ≥ 1` (undefined `(-1)!` at `r = 1`); repaired with `2 ≤ r` and companion `r = 1` theorems (`prop_u_num_networks_one`, `card_leafConnectingNetwork_one_le`, `cor_u_num_net_tree_pairs_one`).
  5. Proposition 15 (`prop:u-num-trees-per-net`, `prop_u_num_trees_per_net`) requires `3 ≤ n + 3 * r`, failing on the two-leaf tree `K₂` (`n = 2`, `r = 0`).
- **Standard Degree Conventions**: In Section 2, `RawRootedNetwork` includes the standard phylogenetics binary network degree conditions when `|V| > 1` (`outDegree root = 2` and `inDegree leaf = 1`), needed for `|V| = 2n + 2r - 1`, `|E| = 2n + 3r - 2`, and the Section 3 tree coding `tauMap`.

## Module Map & Paper Correspondence

All modules lie under `Papers/arxiv_2508_21749/` in `namespace Papers.arxiv_2508_21749`:

| Module | Paper Section & Statements | Key Lean Declarations |
| --- | --- | --- |
| `Bounds.lean` | §2 (Observations 1–2, Lemmas 3–5) | `obs_double_fac_eq`, `obs_binom_bound`, `lem_not_quite_e`, `lem_fac_bound`, `lem_double_fac_bound` |
| `RootedDefs.lean` | §2 rooted networks, subdivisions, displays | `RawRootedNetwork`, `RootedNetwork`, `RootedTree`, `RootedNetwork.Displays`, `card_vertices_eq`, `arcCount_eq` |
| `RootedAugment.lean` | §1 (Figure 1), §3 (Theorem 9 upper bound) | `subdivideRoot`, `RootedNetwork.exists_le_retic_displays`, `mergeWithTree`, `trivialRootedNetwork_exists` |
| `RootedTreeEquiv.lean` | §2–3 `T_n ≃ PhylogeneticTree (n-1)` & `\|T_n\| = (2n-3)!!` | `rootedTreeEquivPhylogeneticTree`, `card_rootedTree` |
| `RootedNetworks.lean` | §3 (Claim 1, Proposition 6) | `canonCut`, `cl_phi_injective`, `RetLabNet`, `tauMap`, `tauMap_injective`, `prop_num_networks` |
| `RootedSwitching.lean` | §3 (Corollary 7) | `card_trees_displayed_le_two_pow`, `cor_num_net_tree_pairs` |
| `RootedLowerBound.lean` | §3 (Observation 8, Theorem 9, Corollaries 10–12) | `obs_num_trees`, `minRootedRetic`, `minRootedRetic_isLeast`, `exists_treeSet_ge_minRootedRetic`, `thm_r_bound`, `thm_r_bound_exists`, `thm_r_bound_isBigO`, `thm_r_bound_lower_isBigO`, `cor_t_const`, `cor_t_below_log`, `cor_t_log` |
| `UnrootedDefs.lean` | §2 & §4 unrooted/leaf-connecting networks, displays | `RawUnrootedNetwork`, `UnrootedNetwork`, `LeafConnectingNetwork`, `UnrootedTree`, `UnrootedNetwork.Displays`, `exists_le_retic_displays` |
| `UnrootedTreeEquiv.lean` | §1 & §4 `U_n ≃ T_{n-1}`, `\|U_n\| = (2n-5)!!`, trivial network | `unrootedTreeEquivRootedTree`, `card_unrootedTree`, `trivialUnrootedNetwork_exists` |
| `UnrootedReduction.lean` | §4 leaf-connecting reduction | `exists_leafConnecting_displays_of_unrootedNetwork` |
| `UnrootedNetworks.lean` | §4 (Proposition 14) | `canonTremaux`, `uRetLabIso_eq`, `URetLabNet`, `uTauMap`, `uTauMap_injective`, `prop_u_num_networks`, `prop_u_num_networks_one` |
| `UnrootedSpanningTrees.lean` | §4 (Proposition 15) | `prop_u_num_trees_per_net` |
| `UnrootedLowerBound.lean` | §4 (Observation 13, Corollary 16, Theorem 17, Corollaries 18–20) | `obs_u_num_trees`, `cor_u_num_net_tree_pairs`, `cor_u_num_net_tree_pairs_one`, `minUnrootedRetic`, `minUnrootedRetic_isLeast`, `exists_treeSet_ge_minUnrootedRetic`, `thm_u_r_bound`, `thm_u_r_bound_exists`, `thm_u_r_bound_isBigO`, `thm_u_r_bound_lower_isBigO`, `cor_sub_root_log_trees_unrooted`, `cor_sublog_trees_unrooted`, `cor_log_trees_unrooted` |
| `ErrataCounterexamples.lean` | Counterexamples & non-vacuity witnesses | `erratum_obs_num_trees_counterexample`, `erratum_obs_u_num_trees_counterexample`, `erratum_prop_u_num_networks_arbitrary_spanning_tree`, `erratum_prop_u_num_trees_per_net_two_leaves`, `thm_r_bound_nonvacuous`, `thm_u_r_bound_nonvacuous`, `rooted_corollaries_nonvacuous`, `unrooted_corollaries_nonvacuous` |

## Upstream Reusable Foundations

This formalization imports reusable universe-polymorphic carriers and lemmas from `Mathlib` and `PaperLib`:
- `PaperLib.Data.Nat.DoubleFactorial` (`Nat.factorial_two_mul`, double-factorial cast identities)
- `PaperLib.Combinatorics.PhylogeneticTree.{Shape,Enumeration}` (`PhylogeneticTree`, `card_eq_doubleFactorial`)
- `PaperLib.Combinatorics.Digraph.{Basic,Acyclic}` (`Digraph`, `IsAcyclic`, topological ordering, `inDegree`/`outDegree`)
- `PaperLib.Combinatorics.SimpleGraph.{RootedTree,StarPartition,BurningBound}` (`SimpleGraph.IsTremauxTree`, `IsTree.IsAncestor`, `IsTree.sector`, `IsTree.treeParent`, spanning-tree bounds)
