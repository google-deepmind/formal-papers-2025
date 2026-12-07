# Formalization of Bencs & Regts — *Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs* (`arXiv:2505.04366v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two local statement discrepancies encountered while formalizing Ferenc Bencs and Guus Regts, *"Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs"* (`arXiv:2505.04366v2`, https://arxiv.org/abs/2505.04366), together with their explicit counterexamples and the sharp repairs used to establish all downstream propositions and theorems (`\label{prop:main general}`, and `\label{thm:main CF}`) without modification to their statements.

---

### 1. Lemma 4.4 (`\label{lem:bound log(1+x)}`, `SubmissionCTrervision.tex:730-732`) — Strict Inequality at $x = 0$

#### Preprint statement

Lemma 4.4 (`SubmissionCTrervision.tex:730-732`) states:

> Let $x\in [0,1/2]$. Then $1-x> \exp(-x-x^2).$

#### Counterexample at $x = 0$ and sharp repair

At the left endpoint $x = 0 \in [0, 1/2]$, both sides equal $1$, so the strict inequality $1 - 0 > \exp(-0 - 0^2)$ does not hold (`Papers.arxiv_2505_04366.lem_bound_log_one_add_counterexample` in `Papers/arxiv_2505_04366/GeneralBounds.lean`).

The sharp non-strict bound $\exp(-x - x^2) \le 1 - x$ holds on the entire closed interval $[0, 1/2]$ (formulated under $y = -x \in [-1/2, 0]$ as `Papers.arxiv_2505_04366.exp_sub_sq_le_one_add`), and the strict inequality holds on the half-open interval $(0, 1/2]$ (`Papers.arxiv_2505_04366.exp_sub_sq_lt_one_add` for $y \in [-1/2, 0)$). Because Proposition 4.5 (`\label{prop:main general}`, `SubmissionCTrervision.tex:744-751`) only applies Lemma 4.4 to strictly positive quantities $\alpha_i > 0$, all downstream results (`forestPolynomial_aeval_ne_zero_of_exp_le`, `forestPolynomial_aeval_ne_zero_of_exp_le_lt`, and Theorem 1.1) hold unmodified.

---

### 2. Lemma 5.1 (`\label{lem:structure bad}`, `SubmissionCTrervision.tex:937-943`) — Merged Single-Component Case

#### Preprint statement

In Section 5 (`SubmissionCTrervision.tex:904-906`), for a graph $G = (V, E)$ equipped with vertex and edge linear orders and a vertex subset $U \subseteq V$, $\mathcal{F}^\star_{G, U}$ is defined as the set of $\star$-forests $F \in \mathcal{F}^\star_G$ such that every non-trivial connected component of $(V, F)$ contains *at least one* vertex of $U$.

Lemma 5.1 (`SubmissionCTrervision.tex:937-943`) then states:

> Let $G=(V,E)$ be a graph and let $v\in V$. Let $U=\{u_1,u_2\}\subseteq N(v)$ be an independent set. Assume $G$ is equipped with an ordering of its vertices and edges in which $v$ is the smallest vertex, such that inside $G-v$, $u_1<u_2$ are the smallest vertices in the order and the edges are ordered lexicographically based on their vertices. Let $F\in \mathcal{F}^\star_{G-v,U}$. If $vU\cup F\notin \mathcal{F}^\star_{G,v}$, then $|F|\geq 1$ and if additionally $F$ consists of one non-trivial component, then this component contains $u_2$, **but not $u_1$**.

#### Counterexample on $C_4$

Because $\mathcal{F}^\star_{G - v, U}$ permits a single connected component of $(V \setminus \{v\}, F)$ to intersect $U = \{u_1, u_2\}$ in *both* vertices simultaneously, the clause *"but not $u_1$"* does not hold in general when $u_1$ and $u_2$ are connected in $F$ (Case (1) of the proof of Lemma 5.1, where $vU \cup F$ contains a cycle through $v, u_1, u_2$).

Concretely, let $G = C_4$ (`cycleGraph 4` on `Fin 4`, with edges $\{0, 1\}, \{1, 2\}, \{2, 3\}, \{3, 0\}$ — a claw-free graph of maximum degree $2$), $v = 0$, vertex linear order
$$0 < 1 < 3 < 2$$
(so $v = 0$ is smallest, the neighbors $N(0) = \{1, 3\}$ precede the non-neighbor $2$, and inside $G - 0 = \{1, 2, 3\}$, $u_1 = 1 < 3 = u_2$ are the smallest vertices in the order), and lexicographic edge order `ord`. Let $U = \{1, 3\} \subseteq N(0)$ ($u_1 = 1 < 3 = u_2$, independent in $C_4$), with the induced vertex order $1 < 3 < 2$ on $G - 0$ and the same edge ordering, and let
$$F = \{\{1, 2\}, \{2, 3\}\}.$$
Then:
1. $F$ is the spanning stable path $1 - 2 - 3$ of $G - 0$, equal to $\phi(\omega)$ for the unique-source acyclic orientation $1 \to 2 \to 3$ rooted at $\min(G - 0) = 1$, so $F \in \mathcal{F}^\star_{G - 0, U}$.
2. $vU \cup F = E(C_4)$ contains a $4$-cycle and is therefore not in $\mathcal{F}^\star_{G, 0}$.
3. $(V(G - 0), F)$ consists of **one** non-trivial component $\{1, 2, 3\}$, which contains **both** $u_2 = 3$ and $u_1 = 1$.

This counterexample is formalized under standard Lean axioms as `Papers.arxiv_2505_04366.lem_structure_bad_counterexample_cycleGraph_four` in `Papers/arxiv_2505_04366/StarTreeLifting.lean`.

#### Sharp invariant and downstream proof of Theorems 5.2 and 1.3

What the proof of Lemma 5.1 establishes — and what the generating-function estimate in Eq. (`\label{eq:bound R part 1}`, `SubmissionCTrervision.tex:1032`) actually requires — is that whenever $F \in \mathcal{F}^\star_{G - v, \{u_1, u_2\}}$ satisfies $vU \cup F \notin \mathcal{F}^\star_{G, v}$, the vertex $u_2$ **cannot be isolated** in $(V \setminus \{v\}, F)$:
- Contrapositively, if $u_2$ has no incident edges in $F$, then every edge of $F$ lies in the connected component $C_1$ of $u_1$ (disjoint from $\{u_2\}$), and $vU \cup F$ is a spanning stable tree of $G[\{v, u_2\} \cup C_1]$ whose distance-1 layer is the independent set $\{u_1, u_2\}$ and whose parent edges into layer $2$ use $u_1 < u_2$ (which is lexicographically smaller than any competing edge from $u_2$), forcing $vU \cup F \in \mathcal{F}^\star_{G, v}$.
- Hence $u_2$ has at least one incident edge in $F$ (`∃ w, (SimpleGraph.fromEdgeSet F).Adj u₂ w`), $|F| \ge 1$, and any single non-trivial component of $F$ contains $u_2$ (and omits $u_1$ whenever it intersects $U$ in a single vertex). This is proved in `Papers.arxiv_2505_04366.bad_starForestOn_pair_structure` (`Papers/arxiv_2505_04366/StarTreeLifting.lean`).
- Furthermore, summing $y^{|F|}$ ($y \ge 0$) over all $F \in \mathcal{F}^\star_{G', \{u_1, u_2\}}$ in which $u_2$'s component is non-trivial is still bounded by $S_{G', u_1}(y) \cdot (S_{G', u_2}(y) - 1)$ (`Papers.arxiv_2505_04366.finsum_isStarForestOn_pair_nontrivial_right_le` in `Papers/arxiv_2505_04366/StarForestBounds.lean`): partitions $\pi$ where $u_1$ and $u_2$ lie in distinct components $B_1, B_2$ ($|B_2| \ge 2$) inject into pairs $(T_1, T_2) \in \mathcal{S}_{G', u_1} \times (\mathcal{S}_{G', u_2} \setminus \{\emptyset\})$ with disjoint vertex sets $B_1 \cap B_2 = \emptyset$, while partitions $\pi$ where $u_1$ and $u_2$ lie in a single merged component $B \supseteq \{u_1, u_2\}$ ($|B| \ge 2$) have $\mathrm{ao}(G'[B], \min(B)) = \mathrm{ao}(G'[B], u_2)$ by Greene–Zaslavsky source invariance and inject into pairs $(\emptyset, T_2)$ with $V(T_2) = B \ni u_1$ ($|T_2| = |B| - 1 = |F|$), disjoint from all separated pairs.

Consequently, **Theorem 5.2** (`\label{thm:main claw-free}`, `forestPolynomial_aeval_ne_zero_of_isClawFree`) and **Theorem 1.3** (`\label{thm:main CF}`, `norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero`) hold in full generality without any extra hypotheses.

## Source & Attribution

- **Title**: *Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
- **Author(s)**: Ferenc Bencs, Guus Regts
- **Copyright**: Copyright © 2026 Ferenc Bencs, Guus Regts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04366 (`arXiv:2505.04366v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes `arXiv:2505.04366v2` in Lean 4 on Mathlib's `SimpleGraph V` and `SimpleGraph.chromaticPolynomial`. Every definition, lemma, proposition, theorem, and numerical table in Sections 1–5 of the preprint is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or auxiliary axiomatic assumptions:

1. **General bounded-degree graphs (Section 4 & Theorem 1.1)**:
   - Every complex zero $z \in \mathbb{C}$ of the chromatic polynomial $\chi_G(z)$ of a finite graph $G$ satisfies $|z| \le 4.25\,\Delta(G)$ (`norm_le_of_aeval_chromaticPolynomial_eq_zero`), implying $K_\Delta \le 4.25$ for all $\Delta \ge 3$ (`maxDegreeRootConstant_le`), derived via edge-contraction broken-circuit-free recurrences.
   - Certified rational bounds for Table 1: $K_3 \le 2.321$, $K_4 \le 2.816$, $K_5 \le 3.107$, $K_6 \le 3.298$, $K_{20} \le 3.965$, and $K_{100} \le 4.192$.
2. **Large-girth bounded-degree graphs (Section 4.2 & Theorem 1.2)**:
   - Asymptotic large-girth root constant $K_{\Delta, \infty} := \inf_{g \ge 3} K_{\Delta, g} \le 1 / W(e^{-1}) < 3.592$ for all $\Delta \ge 3$ (`largeGirthRootConstant_le_inv_lambertW`, `inv_lambertW_exp_neg_one_bounds`), derived via $k$-large rooted tree generating function bounds.
   - Certified rational bounds for Table 2: $K_{3, \infty} \le 1.944$, $K_{4, \infty} \le 2.364$, $K_{5, \infty} \le 2.612$, $K_{6, \infty} \le 2.776$, $K_{20, \infty} \le 3.348$, and $K_{100, \infty} \le 3.547$.
3. **Claw-free graphs (Sections 2 & 5 & Theorem 1.3)**:
   - Every complex zero $z \in \mathbb{C}$ of $\chi_G(z)$ of a finite claw-free graph $G$ satisfies $|z| \le 3.81\,\Delta(G)$ (`norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero`), derived from the Greene–Zaslavsky unique-source acyclic-orientation and $\star$-forest expansion, stable-tree generating function bounds, and the vertex-deletion inductive zero-free disk (`\label{thm:main claw-free}`, `forestPolynomial_aeval_ne_zero_of_isClawFree`).

See `## Formalization Notes` for notes on local statement discrepancies in Lemma 4.4 (`\label{lem:bound log(1+x)}`, `SubmissionCTrervision.tex:730-732`) and the single-component clause of Lemma 5.1 (`\label{lem:structure bad}`, `SubmissionCTrervision.tex:937-943`), formalized via explicit counterexamples (`lem_bound_log_one_add_counterexample` and `lem_structure_bad_counterexample_cycleGraph_four`) alongside sharp invariants establishing all downstream results in full generality.

---

## Module Map

| Module | Source sections / labels | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_04366.lean` | Umbrella | Re-exports all paper modules |
| `Papers/arxiv_2505_04366/RootedForest.lean` | Section 3 | `IsRootedForestOn`, `IsRootedTreeAt`, `IsStableRootedTreeAt`, `IsLargeRootedTreeAt`, `rootedTreeGenFun`, `stableRootedTreeGenFun`, `largeRootedTreeGenFun`, `isClawFree_induce`, `card_le_quarter_sq_of_forall_indepSet_two_neighborSet` |
| `Papers/arxiv_2505_04366/TreeGenerating.lean` | `\label{lem:tree}`, `\label{lem:large_rooted_tree}` | `treeGenArg`, `rootedTreeGenFun_le`, `stableRootedTreeGenFun_le`, `largeRootedTreeGenFun_le` |
| `Papers/arxiv_2505_04366/BCFContraction.lean` | `\label{lem:expand G/e}` | `IsBCFRootedTreeAt`, `forestPolynomial_eq_finsum_bcfRootedTree`, `forestPolynomial_contractEdge_eq_finsum_bcfRootedTree`, `forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree` |
| `Papers/arxiv_2505_04366/TreeSupremum.lean` | Section 4, Eq. `(4.2)` | `maxLargeRootedTreeGenFun`, `forestPolynomial_aeval_ne_zero_of_maxDegree_le_two` |
| `Papers/arxiv_2505_04366/GeneralRecurrence.lean` | `\label{thm:main general}`, `\label{prop:bound general}` | `forestPolynomial_aeval_ne_zero_of_girth`, `forestPolynomial_aeval_ne_zero_of_prod_le`, `forestPolynomial_aeval_ne_zero_of_prod_le_Ioc` |
| `Papers/arxiv_2505_04366/GeneralBounds.lean` | `\label{lem:bound log(1+x)}`, `\label{tab:main general}` | `maxDegreeRootConstant`, `exp_sub_sq_lt_one_add`, `exp_sub_sq_le_one_add`, `lem_bound_log_one_add_counterexample`, `forestPolynomial_aeval_ne_zero_of_exp_le`, `norm_le_of_aeval_chromaticPolynomial_eq_zero`, `maxDegreeRootConstant_le`, `maxDegreeRootConstant_three_le` .. `maxDegreeRootConstant_hundred_le` |
| `Papers/arxiv_2505_04366/LargeGirthBounds.lean` | `\label{prop:main general large girth}`, `\label{tab:main large girth}` | `girthRootConstant`, `largeGirthRootConstant`, `inv_lambertW_exp_neg_one_bounds`, `exists_girth_forestPolynomial_aeval_ne_zero_of_pow_le`, `largeGirthRootConstant_le_inv_lambertW`, `largeGirthRootConstant_three_le` .. `largeGirthRootConstant_hundred_le` |
| `Papers/arxiv_2505_04366/StarForests.lean` | `\label{thm:whitney}`, `\label{lem:star forests}` | `whitney_chromaticPolynomial_eq`, `greene_zaslavsky_chromaticPolynomial_eq`, `aoPeelLayer`, `aoToStableTree`, `aoToStableTree_injective`, `IsStarForest`, `starForestPolynomial`, `starForestPolynomial_eq_forestPolynomial` |
| `Papers/arxiv_2505_04366/StarForestRecurrence.lean` | `\label{eq:expand U}`, `\label{eq:fundamental recurrence}` | `IsStarForestOn`, `IsStarTreeAt`, `isStarTreeAt_iff_of_le`, `forestPolynomial_eq_finsum_isStarForestOn`, `forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt` |
| `Papers/arxiv_2505_04366/StarForestBounds.lean` | `\label{eq:Forest-to-tree}`, `SubmissionCTrervision.tex:1032` | `finsum_isStarForestOn_le_prod_stableRootedTreeGenFun`, `finsum_isStarForestOn_pair_nontrivial_right_le` |
| `Papers/arxiv_2505_04366/StarTreeLifting.lean` | `\label{lem:structure bad}`, `\label{eq:U expansion}` | `liftStarTree`, `liftStarTree_singleton_iff`, `isStarForestOn_of_liftStarTree_pair`, `bad_starForestOn_pair_structure`, `lem_structure_bad_counterexample_cycleGraph_four` |
| `Papers/arxiv_2505_04366/ClawFreeBounds.lean` | `\label{thm:main claw-free}`, `\label{thm:main CF}` | `clawFreeBoundH`, `clawFreeBoundF`, `forestPolynomial_aeval_ne_zero_of_isClawFree`, `norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero` |

Reusable general results on reversed forest polynomials (`SimpleGraph.forestPolynomial`), broken-circuit-free expansions (`SimpleGraph.IsBrokenCircuitFree`, `SimpleGraph.bcfPolynomial`), and unique-source acyclic-orientation expansions (`SimpleGraph.AcyclicOrientation.HasUniqueSource`, `SimpleGraph.uniqueSourceAOCount`, `SimpleGraph.acyclicExpansionPoly`) live in `PaperLib/Combinatorics/SimpleGraph/SpanningExpansions/{ForestPolynomial,BrokenCircuit,AcyclicExpansion}.lean`.
