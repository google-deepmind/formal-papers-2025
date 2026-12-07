# Formalization of `arXiv:2510.23670`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Audace A. V. Dossou-Olory and Eric O. Andriantiana, *On the average size
of $1$-nearly independent vertex sets in graphs* (`arXiv:2510.23670`, 2025).

## Formalization Notes

Comparison against `nearly_vertex.tex` (`arXiv:2510.23670`,
*On the average size of $1$-nearly independent vertex sets in graphs*, Audace A. V. Dossou-Olory
and Eric O. Andriantiana, 2025).

### 1. Repeated edge index in Lemma 7 (`nearly_vertex.tex:327`)

- **Compiled statement**: Lemma 7 (`nearly_vertex.tex:325--328`) asserts that
  for any non-edgeless graph $G$, there exist edges $u_1 v_1, u_2 v_2$ of $G$ such that
  $$2 + av_0\bigl(G - (N(v_1) \cup N(u_1))\bigr) \le av_1(G) \le 2 + av_0\bigl(G - (N(v_1) \cup N(u_1))\bigr)\,.$$
- **Mathematical issue**: Both sides repeat $(v_1, u_1)$, which forces $av_1(G)$ to equal
  $2 + av_0(G - (N(v_1) \cup N(u_1)))$ for a single edge $e_1 = u_1 v_1$. As explained in the
  proof (`nearly_vertex.tex:340`) and used in Proposition 9 (`nearly_vertex.tex:404`),
  the intended upper bound evaluates at the second edge $e_2 = u_2 v_2$.
- **Counterexample**: For $G = P_4$ (`SimpleGraph.pathGraph 4`), $av_1(P_4) = 12/5$, whereas
  $2 + av_0(P_4 - (N(v) \cup N(u)))$ takes values $5/2$ (on the two pendant edges) and $2$ (on
  the middle edge), so no single edge $e_1$ gives equality. Verified in
  `counterexample_av1Instance_repeated_edge` (`ErrataCounterexamples.lean`).
- **Amended formalization**: `exists_edge_avgSize_zero_le_avgSize_one_le` (`Decompositions.lean`)
  proves the intended two-edge inequality with $e_1$ on the lower bound and $e_2$ on the upper
  bound.

### 2. Equality case $T = P_4$ in Corollary 13 (`nearly_vertex.tex:921--927`)

- **Compiled statement**: Corollary 13 (`nearly_vertex.tex:921--927`) states that for
  any $n$-vertex tree $T$,
  $$av_1(T) \le 2 + \frac{\max\{n - 3, 0\}}{2}$$
  "with equality holding for $T \in \{P_2, P_3, P_4\}$" (and similarly line 920 mentions $T = P_i$
  with $2 \le i \le 4$).
- **Mathematical issue**: For $n = 4$, the upper bound evaluates to $2 + \max(4 - 3, 0)/2 = 5/2$.
  However, $P_4$ has $\sigma_1(P_4) = 5$ $1$-nearly independent vertex sets (three edges of size $2$
  and two sets of size $3$ consisting of an edge plus the opposite leaf), giving $S_1(P_4) = 12$
  and $av_1(P_4) = 12/5 < 5/2$. In fact, every tree on $n \ge 4$ vertices has strictly smaller
  $av_1(T) < (n + 1)/2$ because any internal edge adjacent to an internal vertex has neighborhood
  union of size at least $4$, making its $av_0$ contribution at most $(n - 4)/2 < (n - 3)/2$.
- **Counterexample**: $P_4$ (`SimpleGraph.pathGraph 4`) is a $4$-vertex tree with
  $av_1(P_4) = 12/5 < 5/2$, verified in `avgSize_one_pathGraph_four` (`ExtremalTrees.lean`) and
  `counterexample_tree_corollary_pathGraph_four` (`ErrataCounterexamples.lean`).
- **Amended formalization**: `avgSize_one_lt_half_add_one_of_four_le` proves strict inequality
  $av_1(T) < (n + 1)/2$ for all trees with $n \ge 4$, and
  `avgSize_one_eq_two_add_max_sub_three_iff` (`ExtremalTrees.lean`) proves that equality holds if
  and only if $T \simeq P_2$ or $T \simeq P_3$.

### 3. Intermediate vertex-deletion step in the proof of Lemma 15 (`nearly_vertex.tex:1114--1115`)

- **Compiled statement**: In the proof of Lemma 15 (`nearly_vertex.tex:1113--1116`),
  $\sigma_0(G - N[v])$ is rewritten as $\sigma_0((G - N[v]) - u) + \sigma_0((G - N[v]) - N[u])$,
  where $uv \in E$.
- **Mathematical issue**: Because $u$ is adjacent to $v$, we have $u \in N[v]$, so $u$ is already
  absent from $G - N[v]$. Applying $\sigma_0(H) = \sigma_0(H - u) + \sigma_0(H - N_H[u])$ requires
  $u \in V(H)$; treating $(G - N[v]) - u$ and $(G - N[v]) - N[u]$ as deleting vertices from $G$
  yields $\sigma_0(G - N[v]) + \sigma_0(G - (N[v] \cup N[u]))$ rather than $\sigma_0(G - N[v])$.
  The lemma statement itself (Lemma 15, lines 1072--1081) remains true because the exact
  three-term expansion is $\sigma_0(G) = \sigma_0(G - \{u, v\}) + \sigma_0(G - N[u]) +
  \sigma_0(G - N[v])$, and the four-term bound stated in line 1072 follows a fortiori from this
  three-term identity (dropping the unnecessary $+ 1$ factor).
- **Counterexample**: For $G = P_2 \simeq K_2$ (`SimpleGraph.pathGraph 2`) and its edge $0 \sim 1$,
  $G - N[1]$ is the empty graph ($\sigma_0 = 1$), whereas
  $\sigma_0(G - N[1]) + \sigma_0(G - (N[1] \cup N[0])) = 1 + 1 = 2 \ne 1$. Verified in
  `counterexample_lem_help_substep_pathGraph_two` (`ErrataCounterexamples.lean`).
- **Amended proof**: `sigma_zero_eq_three_terms` (`FurtherBounds.lean`) establishes the exact
  three-term identity $\sigma_0(G) = \sigma_0(G - \{u, v\}) + \sigma_0(G - N[u]) +
  \sigma_0(G - N[v])$, from which `sigma_zero_edge_ratio_bounds` and
  `sigma_zero_edge_ratio_lower_simple` derive the full stated inequalities of Lemma 15.

## Source & Attribution

- **Title**: *On the average size of $1$-nearly independent vertex sets in graphs*
- **Author(s)**: Audace A. V. Dossou-Olory, Eric O. Andriantiana
- **Copyright**: Copyright © 2025 Audace A. V. Dossou-Olory, Eric O. Andriantiana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23670 (`arXiv:2510.23670v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved theorems, lemmas, propositions, and corollaries in `Papers/arxiv-2510.23670/` verify
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external `megatheorem` axioms.

- All 16 proved theorems, lemmas, propositions, and corollaries in the compiled manuscript
  (`nearly_vertex.tex`, Sections 2–5) are formally proved on canonical `SimpleGraph`, `Polynomial`,
  `Finset`, `ℚ`, and `ℝ` carriers (`SimpleGraph.closedNeighborFinset` reused from
  `PaperLib.Combinatorics.Domination.Basic`).
- Conjecture 1 (`R_n` maximizes $av_1$ over $n$-vertex trees for $n \ge 4$) is
  formalized as the named proposition `subdividedStarMaxTreeConjecture : Prop` (alongside its
  universe-polymorphic equivalence `subdividedStarMaxTreeConjecture_iff_forall_fintype`) without
  axiomatizing it.
- Three minor typographical/formalization notes discovered during formalization (the repeated edge
  index in Lemma 7, the inclusion of $P_4$ in the equality case of Corollary 13, and an algebraic
  sub-step in the proof of Lemma 15) are documented with amended statements and compiling
  counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Inventory

- [`Papers/arxiv-2510.23670.lean`](Papers/arxiv_2510_23670/): top-level module importing the
  complete formalization.
- [`Basic.lean`](Papers/arxiv_2510_23670/Basic.lean): definitions of $\mathcal{S}_l(G)$, $\sigma_l(G)$, $\sigma_l(G, k)$,
  $S_l(G)$, $av_l(G)$, $I_l(G; x)$, graph isomorphism invariance, and disjoint-union formulas for
  $\sigma_0, av_0, \sigma_1, I_1, S_1$ (Lemmas 1, 2, and 6).
- [`DeleteVerts.lean`](Papers/arxiv_2510_23670/DeleteVerts.lean): induced vertex-deletion subgraphs $G - A$, edge
  neighborhoods $N(v) \cup N(u)$, and $0$-nearly vertex-deletion recurrences using
  `SimpleGraph.closedNeighborFinset`.
- [`Decompositions.lean`](Papers/arxiv_2510_23670/Decompositions.lean): edge-partition identities (Lemma 5),
  vertex-deletion recurrences for $I_1, \sigma_1, S_1$ (Lemma 3), and weighted-average
  edge bounds (Lemma 7, $av_1(G, e)$).
- [`SpecialGraphs.lean`](Papers/arxiv_2510_23670/SpecialGraphs.lean): exact invariants for $E_n$, $S_n$, and $K_n$
  (Proposition 4) and sharp bounds on $av_0$ (Proposition 10).
- [`ExtremalGraphs.lean`](Papers/arxiv_2510_23670/ExtremalGraphs.lean): good graphs $\mathcal{H}$ and minimum $av_1$
  (Theorem 8), $\delta_1(G)$ and $\delta_2(G)$ bounds (Proposition 9), and
  maximum $av_1$ achieved uniquely by $G_n = K_2 \cup (n - 2) K_1$ (Theorem 11).
- [`ExtremalTrees.lean`](Papers/arxiv_2510_23670/ExtremalTrees.lean): inline $\sigma_1(P_n)$ formula, internal-degree
  tree upper bound (Proposition 12), repaired sharp bound $2 + \max(n - 3, 0)/2$ (Corollary 13),
  subdivided star $R_n$, asymptotic bounds for $n > 8$ (Theorem 14), and
  `subdividedStarMaxTreeConjecture` (Conjecture 1).
- [`FurtherBounds.lean`](Papers/arxiv_2510_23670/FurtherBounds.lean): edge-neighborhood ratio bounds (Lemma 15),
  additivity of $\sigma_1 / \sigma_0$, values on $P_2, P_3, C_3, P_4, C_4, P_5$, and the sharp
  bound $\sigma_1 / \sigma_0 \ge 1/3$ (Proposition 16).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2510_23670/ErrataCounterexamples.lean): compiling counterexamples for the
  formalization notes recorded in `## Formalization Notes` and joint non-vacuity checks for the main theorem families.
- `## Formalization Notes`: detailed comparison of source statements against repaired Lean
  formalizations and counterexamples.
