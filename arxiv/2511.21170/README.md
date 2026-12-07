# Secure Coalitions in Graphs (`arXiv:2511.21170`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Secure coalitions in graphs* by Swathi Shetty, Sayinath Udupa N. V., and B. R. Rakshith (`arXiv:2511.21170`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing *Secure coalitions in graphs* by Swathi Shetty, Sayinath Udupa N. V., and B. R. Rakshith (`arXiv:2511.21170`, `securecoalitioningraphsupdated.tex`), together with compiling Lean counterexamples on finite nonempty simple graphs and the corresponding amended statements proved in `namespace Papers.arxiv_2511_21170`.

Note on source numbering: in `securecoalitioningraphsupdated.tex`, `\newtheorem{definition}{Definition}` uses an independent counter while `\newtheorem{theorem}{Theorem}[section]` shares its section-reset counter with `remark`, `corollary`, `proposition`, and `lemma`. Item numbers below match the compiled LaTeX counters.

---

### 1. Section 2, Remark 2.1 (`securecoalitioningraphsupdated.tex`, lines 147–152, `arXiv:2511.21170`)

- **Source statement**: After observing that a coalition partition need not be a secure coalition partition (`sec`-partition), that every `sec`-partition with no dominating part is a coalition partition, and that $\pi_2 = \{\{v_2, v_5\}, \{v_1, v_6\}, \{v_4\}, \{v_3\}\}$ on $P_6$ is a `sec`-partition failing to be a coalition partition because $\{v_2, v_5\}$ dominates $P_6$, Remark 2.1 concludes (lines 150–151): *"Thus, for any graph $G$, $SEC(G) \le C(G)$, where $SEC(G)$ and $C(G)$ denote the secure coalition number and coalition number of $G$, respectively."*
- **Note**: Because a `sec`-partition allows non-singleton parts that are dominating sets (provided they are not secure dominating sets), whereas an ordinary coalition partition requires every dominating part to be a singleton, $\mathrm{SEC}(G)$ can exceed $C(G)$ even on finite connected simple graphs. Consider the connected six-vertex graph $G$ on $\{0, 1, 2, 3, 4, 5\}$ in which vertex $0$ is adjacent to all five other vertices and the remaining edges are $\{1, 4\}$ and $\{2, 3\}$ (leaving $5$ as a pendant vertex). In any coalition partition of $G$, the universal vertex $0$ must form the singleton part $\{0\}$ and cannot partner with any non-dominating part, while any subset of $\{1, 2, 3, 4, 5\}$ dominating $G$ must contain $5$, at least one of $\{1, 4\}$, and at least one of $\{2, 3\}$, forcing $C(G) = 4$. By contrast, $\pi = \{\{0, 5\}, \{1\}, \{2\}, \{3\}, \{4\}\}$ is a `sec`-partition of $G$ of cardinality $5$ (each singleton $\{i\}$ for $i \in \{1, 2, 3, 4\}$ forms a secure coalition with $\{0, 5\}$), so $\mathrm{SEC}(G) = 5 > 4 = C(G)$.
- **Lean counterexample (`ExistenceBounds.lean`)**:
  - `remark21Counterexample`, `remark21Counterexample_connected`
  - `secCoalitionNumber_remark21Counterexample : secCoalitionNumber remark21Counterexample = 5`
  - `coalitionNumber_remark21Counterexample : remark21Counterexample.coalitionNumber = 4`
  - `not_forall_secCoalitionNumber_le_coalitionNumber`
- **Amended statements (`ExistenceBounds.lean`)**:
  - `isCoalitionPartition_of_isSecPartition` and `card_parts_le_coalitionNumber_of_isSecPartition` (any `sec`-partition in which no part is a dominating set is a coalition partition and has cardinality at most $C(G)$).
  - `secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating` ($\mathrm{SEC}(G) \le C(G)$ holds whenever $G$ is complete or admits a maximum `sec`-partition with no dominating part).
  - Both $P_6$ separating examples from Remark 2.1 are also verified in `isCoalitionPartition_p6Pi1_and_not_isSecPartition` and `isSecPartition_p6Pi2_and_not_isCoalitionPartition`.

---

### 2. Section 3, Theorem 3.1 (`\label{nsecnumber}`, `securecoalitioningraphsupdated.tex`, lines 269–352, `arXiv:2511.21170`)

- **Source statement**: For a vertex $v$ of minimum degree $\delta(G)$ with $P = N(v)$ and $Q = V(G) \setminus N[v]$ inducing a complete subgraph $G[Q]$, lines 280–288 define four families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4$, and Theorem 3.1 states: *"For any connected graph $G$, $SEC(G) = n$ if and only if $G \in \{\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_4\}$."*
- **Note**:
  1. **Forward direction ($\mathrm{SEC}(G) = n \implies G \in \mathcal{F}_1 \cup \dots \cup \mathcal{F}_4$)**: First, complete graphs $K_n$ satisfy $\mathrm{SEC}(K_n) = n$ (noted at line 267) while having $Q = \varnothing$, which satisfies neither "$G[P]$ is not complete" ($\mathcal{F}_1$–$\mathcal{F}_3$) nor "at least one vertex of $P$ is adjacent to at least one vertex of $Q$" ($\mathcal{F}_4$). Second, among non-complete connected graphs, in Subcase 3.1 (lines 323–332) the proof shows that if $v_1, v_2 \in P$ are nonadjacent and $v_1 \not\sim q \in Q$, then $v_2 \sim q$ (so $Q \subseteq N(v_1) \cup N(v_2)$), and then concludes stronger full adjacency $Q \subseteq N(v_2)$. On the six-vertex wheel $W_6 = K_1 + C_5$, $\mathrm{SEC}(W_6) = 6$ because every rim vertex $\{i\}$ forms a secure coalition with the hub $\{0\}$, yet at every minimum-degree vertex ($\delta(W_6) = 3$), $P = N(v)$ has two nonadjacent rim neighbors each missing one vertex of $Q$, so $W_6 \notin \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3 \cup \mathcal{F}_4$.
  2. **Reverse direction ($G \in \mathcal{F}_1 \cup \dots \cup \mathcal{F}_4 \implies \mathrm{SEC}(G) = n$)**: Families $\mathcal{F}_2$ and $\mathcal{F}_3$ (lines 282–285) omit the bound $\alpha(G[P]) \le 2$ ("no vertex of $P$ is nonadjacent to two mutually nonadjacent vertices of $P$") included in $\mathcal{F}_1$. On the connected seven-vertex graph with unique minimum-degree vertex $v = 3$, $P = \{4, 5, 6\} \cong \overline{K_3}$, $Q = \{0, 1, 2\} \cong K_3$, and all edges between $P$ and $Q$, both $\mathcal{F}_2$ and $\mathcal{F}_3$ hold at the unique minimum-degree vertex while $\mathrm{SEC}(G) < 7$ because no two-vertex set securely dominates an independent set of size $3$ in $P$. In addition, in $\mathcal{F}_1$ (line 348), $\{v, y\}$ for $y \in P$ adjacent to all of $Q$ need not be a secure dominating set when $P_{\mathrm{full}} = \{y \in P \mid Q \subseteq N(y)\}$ is not a clique, as witnessed on a connected 13-vertex graph (`f1Counterexample`).
  - Note: Corollary 4.1 (`\label{nsecnumber1}`, Section 4) is unaffected and holds unconditionally; its formalization in `Trees.lean` proves $\mathrm{SEC}(T) < n$ for trees of order $n \ge 5$ directly from acyclicity.
- **Lean counterexamples (`FullOrder.lean`)**:
  - Forward direction: `wheelSix`, `wheelSix_connected`, `wheelSix_ne_top`, `secCoalitionNumber_wheelSix`, `not_inFamilies_wheelSix`.
  - Reverse direction ($\mathcal{F}_2 \cap \mathcal{F}_3$): `f3Counterexample`, `f3Counterexample_connected`, `isFamily2At_and_isFamily3At_f3Counterexample_of_minDegree`, `inFamily2_f3Counterexample`, `inFamily3_f3Counterexample`, `secCoalitionNumber_f3Counterexample_lt_card`.
  - Reverse direction ($\mathcal{F}_1$): `f1Counterexample`, `f1Counterexample_connected`, `isFamily1At_f1Counterexample_of_minDegree`, `inFamily1_f1Counterexample`, `secCoalitionNumber_f1Counterexample_lt_card`.
- **Amended statements (`FullOrder.lean`)**:
  - Exact general characterization: `secCoalitionNumber_eq_card_iff` ($\mathrm{SEC}(G) = |V|$ iff $G = \top$ or every vertex $x$ admits $y \ne x$ such that $\{x, y\}$ is a secure dominating set).
  - Structural necessity on $(P, Q)$ for $G \ne \top$ with $\mathrm{SEC}(G) = |V|$: `structural_of_secCoalitionNumber_eq_card` ($G[Q]$ is a clique, $\alpha(G[P]) \le 2$, and every nonadjacent pair in $P$ together dominates $Q$).
  - Unconditional $\mathcal{F}_4$ sufficiency and repaired $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ sufficiency theorems: `secCoalitionNumber_eq_card_of_inFamily4`, `secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo`, `secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo`, and `secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full` (with connected non-complete witnesses `f4Witness`, `f23Witness`, `f1Witness`).

---

### 3. Section 5, Illustrative Examples on $C_5$ and Proof Boundary Note for $K_2$ (`securecoalitioningraphsupdated.tex`, lines 536 and 551–569, `arXiv:2511.21170`)

- **Source text**: Line 536 states that for the five-cycle $C_5 = (v_1, v_2, v_3, v_4, v_5, v_1)$, the singleton partition $\pi_1$ gives $\mathrm{SCG}(C_5, \pi_1) \cong 2 P_3$, and the `sec`-partition $\pi_2 = \{\{v_1, v_5\}, \{v_3\}, \{v_2\}, \{v_4\}\}$ gives $\mathrm{SCG}(C_5, \pi_2) \cong S_4 + e$. In addition, in the proof of Theorem 5.1 (`\label{spi}`, lines 551–569), the specific graph $H$ of order $2n + \overline{m}$ with parts $V_i = \{v_i, u_i\}$ (plus non-edge vertices $y_{jk}$) is applied to all graphs $G$ without isolated vertices.
- **Note**:
  1. For $C_5$, the secure domination number is $\gamma_s(C_5) = 3$ (whereas $\gamma(C_5) = 2$), so no union of two singletons is a secure dominating set. Consequently, the singleton partition $\bot$ is not a `sec`-partition of $C_5$ and $\mathrm{SCG}(C_5, \bot)$ is edgeless on $5$ vertices (note also $2 P_3$ has $6$ vertices), while $\pi_2$ is a `sec`-partition of $C_5$ whose secure coalition graph is isomorphic to the four-vertex star $S_4$ ($3$ edges, rather than $S_4 + e$ with $4$ edges, since no two of $\{v_3\}, \{v_2\}, \{v_4\}$ have union of cardinality $\ge 3$).
  2. Theorem 5.1 itself holds unconditionally as stated for every finite graph $G$ without isolated vertices (`exists_secCoalitionGraph_iso`). In the specific $2n + \overline{m}$ construction (`paperRealizerGraph`), when $G = K_2$ ($n = 2$, $\overline{m} = 0$) there are no non-edge vertices $y_{jk}$ and $H \cong P_4$, where each two-vertex part $V_i = \{v_i, u_i\}$ is already a secure dominating set of $H$; using two extra guard vertices per base vertex resolves both $K_2$ and universal-vertex placement uniformly, while `paperRealizerGraph` itself satisfies the exact order and size formulas $2n + \overline{m}$ and $\binom{n}{2} + n(n - 1) + 2\overline{m}(n - 2)$ recorded at line 570.
- **Lean verifications (`CoalitionGraphs.lean`)**:
  - $C_5$ evaluation: `secureDominationNumber_cycleGraph_five`, `not_isSecPartition_cycleGraph_five_bot`, `secCoalitionGraph_cycleGraph_five_bot_eq_bot`, `isSecPartition_cycleGraph_five_c5Pi2`, `secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph`, `card_edgeFinset_secCoalitionGraph_cycleGraph_five_c5Pi2`.
  - Unconditional Theorem 5.1 realization and explicit $2n + \overline{m}$ counts: `exists_secCoalitionGraph_iso`, `exists_secCoalitionGraph_iso_iff`, `card_paperRealizerVert`, `card_edgeFinset_paperRealizerGraph`, `not_isSecPartition_paperRealizerGraph_top_fin_two`.

## Source & Attribution

- **Title**: *Secure coalitions in graphs*
- **Author(s)**: Swathi Shetty, Sayinath Udupa N. V., B. R. Rakshith
- **Copyright**: Copyright © 2026 Swathi Shetty, Sayinath Udupa N. V., B. R. Rakshith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21170 (`arXiv:2511.21170v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, and corollaries of `arXiv:2511.21170` are formalized on Mathlib `SimpleGraph` and `Finpartition` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture hypotheses.

In three places where a compiled claim in `arXiv:2511.21170` does not hold in full generality as stated — the concluding inequality $\mathrm{SEC}(G) \le C(G)$ in Remark 2.1, the equivalence between $\mathrm{SEC}(G) = n$ and membership in $\mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3 \cup \mathcal{F}_4$ for connected graphs in Theorem 3.1, and the illustrative $C_5$ secure coalition graph descriptions in Section 5 — the formalization provides compiling counterexamples on finite connected graphs together with sharp amended theorems; see `## Formalization Notes` for details.

## Module Structure and Source Mapping

All declarations specific to this paper live in `namespace Papers.arxiv_2511_21170` and are re-exported by the umbrella [`Papers/arxiv_2511_21170.lean`](Papers/arxiv_2511_21170/):

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2511_21170/Defs.lean) | Section 2 (Defs. 1–2), Section 5 (Def. 3) | `IsSecureDominatingSet`, `secureDominationNumber` ($\gamma_s(G)$), `IsSecureCoalition`, `IsSecPartition`, `secCoalitionNumber` ($\mathrm{SEC}(G)$), `secCoalitionGraph` ($\mathrm{SCG}(G, \pi)$), decidability instances, and graph-isomorphism invariance (`secureDominationNumber_eq_of_iso`, `secCoalitionNumber_eq_of_iso`, `secCoalitionGraphIso`). |
| [`ExistenceBounds.lean`](Papers/arxiv_2511_21170/ExistenceBounds.lean) | Section 2 (Remark 2.1, Thms. 2.2, 2.4, 2.6–2.8, Cor. 2.3, Prop. 2.5) | Relationship between `sec`-partitions and coalition partitions (`isCoalitionPartition_of_isSecPartition`, $P_6$ separating examples `p6Pi1` and `p6Pi2`, connected six-vertex counterexample `remark21Counterexample` with $\mathrm{SEC}(G) = 5 > 4 = C(G)$, and adjusted formulation `secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating`); existence of `sec`-partitions for every finite graph (`exists_isSecPartition`); bounds $1 \le \mathrm{SEC}(G) \le n$ (`secCoalitionNumber_bounds`); minimum-degree lower bounds $\mathrm{SEC}(G) \ge \delta(G) + 2$ (`minDegree_add_two_le_secCoalitionNumber`) and $\mathrm{SEC}(G) \ge \delta(G[V \setminus I]) + 2$ (`induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber`); $\mathrm{SEC}(G) \ge 3$ for $G \notin \{K_n, \overline{K_n}\}$ (`three_le_secCoalitionNumber`); characterizations of $\mathrm{SEC}(G) = 1$ (`secCoalitionNumber_eq_one_iff`) and $\mathrm{SEC}(G) = 2$ (`secCoalitionNumber_eq_two_iff`); partner-multiplicity bound $\max\{\Delta(G) + 1, n - \gamma(G)\}$ (`card_secCoalitionPartners_le_max`); and sharp upper bound $\mathrm{SEC}(G) \le n - \gamma_s(G) + 2$ (`secCoalitionNumber_le_card_sub_secureDominationNumber_add_two`) attained on $P_3$ (`secCoalitionNumber_pathGraph_three_sharp`). |
| [`FullOrder.lean`](Papers/arxiv_2511_21170/FullOrder.lean) | Section 3 (Families $\mathcal{F}_1$–$\mathcal{F}_4$, Thms. 3.1–3.2, Cor. 3.3) | Pairwise characterization of $\mathrm{SEC}(G) = n$ (`secCoalitionNumber_eq_card_iff`); definitions of $\mathcal{F}_1$–$\mathcal{F}_4$ (`IsFamily1At`–`IsFamily4At`, `InFamily1`–`InFamily4`); connected counterexamples (`wheelSix`, `f3Counterexample`, `f1Counterexample`), structural necessity (`structural_of_secCoalitionNumber_eq_card`), and repaired family sufficiency theorems (`secCoalitionNumber_eq_card_of_inFamily4`, `secCoalitionNumber_eq_card_of_inFamily2_of_indepLeTwo`, `secCoalitionNumber_eq_card_of_inFamily3_of_indepLeTwo`, `secCoalitionNumber_eq_card_of_inFamily1_of_isClique_full`) with connected non-complete witnesses (`f4Witness`, `f23Witness`, `f1Witness`); disconnected characterization $\mathrm{SEC}(G) = n \iff G \cong K_p \sqcup K_q$ (`secCoalitionNumber_eq_card_iff_of_not_connected`); and $\delta(G) = 0$ characterization $\mathrm{SEC}(G) = n \iff G \cong K_1 \sqcup K_{n-1}$ (`secCoalitionNumber_eq_card_iff_of_minDegree_eq_zero`). |
| [`Trees.lean`](Papers/arxiv_2511_21170/Trees.lean) | Section 4 (Cors. 4.1 & 4.3, Thm. 4.2) | Exact values on path graphs $P_1$–$P_6$ and star graphs $S_n$ (`secCoalitionNumber_starGraph`); characterization of trees achieving $\mathrm{SEC}(T) = n$ as $T \cong P_n$ with $n \le 4$ (`secCoalitionNumber_eq_card_iff_of_isTree`); sharp bound $\mathrm{SEC}(T) \le n - 2$ for trees $T \not\cong P_5$ of order $n \ge 5$ (`secCoalitionNumber_le_card_sub_two_of_isTree`); and characterization of trees achieving $\mathrm{SEC}(T) = n - 1$ as $T \cong S_4$ or $T \cong P_5$ (`secCoalitionNumber_eq_card_sub_one_iff_of_isTree`). |
| [`CoalitionGraphs.lean`](Papers/arxiv_2511_21170/CoalitionGraphs.lean) | Section 5 (Thms. 5.1–5.2 and examples) | Uniqueness of the `sec`-partition of $K_n$ (`isSecPartition_top_unique_and_secCoalitionGraph_eq_bot`) and evaluation on $C_5$ (`secureDominationNumber_cycleGraph_five`, `not_isSecPartition_cycleGraph_five_bot`, `secCoalitionGraph_cycleGraph_five_c5Pi2_iso_starGraph`); realization of every finite graph without isolated vertices as a secure coalition graph (`exists_secCoalitionGraph_iso`); the explicit $2n + \overline{m}$ graph construction and its vertex/edge counts (`PaperRealizerVert`, `paperRealizerGraph`, `card_paperRealizerVert`, `card_edgeFinset_paperRealizerGraph`); non-realizability of graphs with $\delta(G) = 0$ and at least one edge (`not_exists_secCoalitionGraph_iso_of_minDegree_eq_zero`); and the complete realizability characterization (`exists_secCoalitionGraph_iso_iff`). |

## Verification

To build and check the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2511_21170'
```
