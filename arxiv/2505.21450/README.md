# Pushing Cops and Robber on Graphs of Maximum Degree 4 (`arXiv:2505.21450`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Pushing Cops and Robber on Graphs of Maximum Degree 4*
- **Author(s)**: Harmender Gahlawat
- **Copyright**: Copyright © 2025 Harmender Gahlawat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21450v2 (`arXiv:2505.21450v2`); arXiv math.CO (2025, updated 2025-12-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory provides a complete, unconditional formalization of all compiled definitions,
propositions, lemmas, claims, corollaries, and theorems in `arXiv:2505.21450v2`
(`main.tex`, lines 1–736; uncompiled `%`-commented draft lines
639–714 and post-`\end{document}` scratch text are excluded). Every result is proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero external
axioms.

## Mathematical Summary

On an oriented graph $\overrightarrow{G}$ whose underlying simple graph $G$ is finite and connected,
the *push* operation at a vertex $v$ reverses the orientation of all arcs incident to $v$. In the
pushing variant of Cops and Robber (with a push-free robber), each cop in its turn either moves to a
vertex in $N^+[c] = N^+(c) \cup \{c\}$ or pushes a vertex ($c$ itself under *weak push*, or any
vertex of $\overrightarrow{G}$ under *strong push*). Denoting the strong-push, weak-push, and
classical oriented cop numbers by $\mathsf{c_{sp}}(\overrightarrow{G})$,
$\mathsf{c_{wp}}(\overrightarrow{G})$, and $c(\overrightarrow{G})$, this formalization establishes:

1. **Hierarchy and structural properties** (`PushGame.lean`):
   $\mathsf{c_{sp}}(\overrightarrow{G}) \le \mathsf{c_{wp}}(\overrightarrow{G}) \le
   c(\overrightarrow{G})$, invariance of $\mathsf{c_{sp}}$ under vertex pushes, $\mathsf{c_{sp}} > 1$
   on disconnected underlying graphs, capture of any trapped robber ($N^+(v) = \emptyset$) by a
   single weak- or strong-push cop via shortest-path induction (Proposition 2.1), and one-round
   trapping whenever $|N^+(v)| \le 1$ on the cop's turn (Lemma 4.1 and Remark 4.2).
2. **Orientations pushable to DAGs** (`PushableDAG.lean`):
   Pushing the nonempty set $Y$ of vertices unreachable from a source $u$ in a connected DAG
   preserves acyclicity and $u$ being a source while strictly enlarging the set of vertices
   reachable from $u$ (Lemma 3.1). Iterating this step transforms any finite connected DAG into a
   single-source DAG (Lemma 3.2), which is 1-cop-win even without push ability; hence every
   orientation pushable to a DAG satisfies $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ (Theorem 1.1).
3. **Degree-$\le 3$ deletion and $3$-degenerate graphs** (`Degenerate.lean`):
   Lifting 1-cop strong-push winning strategies across a vertex $v$ with $|N^+(v)| + |N^-(v)| \le 3$
   (both when $G - v$ is connected, Proposition 1.2, and component-wise across the connected
   components of $G - v$) yields $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ for every orientation of
   a finite connected $3$-degenerate graph (Corollary 1.3), with explicit specializations to
   subcubic graphs, outerplanar graphs, triangle-free planar graphs, and $3$-dimensional grid
   graphs, as well as every finite connected non-$4$-regular graph with $\Delta(G) \le 4$.
4. **$4$-regular graphs and graphs of maximum degree $4$** (`FourRegularClaims.lean`,
   `MaxDegreeFour.lean`):
   On an orientation of a finite connected $4$-regular graph, a single strong-push cop either
   maintains the invariant that every visited robber vertex has out-degree at most $1$ or forces
   capture in finitely many rounds across all adjacent and non-adjacent out-neighborhood
   configurations (Claims 4.4, 4.5, and 4.6; Lemma 4.3). By finiteness of $V(G)$, every orientation
   of a finite connected $4$-regular graph satisfies $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$
   (Lemma 1.4), and combining this with the non-regular $3$-degeneracy reduction gives
   $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ whenever $\Delta(G) \le 4$ (Theorem 1.5).

## Section-to-Module Mapping

| Paper section / result (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2505_21450`) |
|:--- |:--- |:--- |
| §1–§2 Game definitions, push calculus, cop-number hierarchy, disconnectedness | `PushGame.lean` | `pushVertex`, `pushList`, `pushSet`, `IsPushReachable`, `StrongPushCapturesFrom`, `WeakPushCapturesFrom`, `ClassicalCapturesFrom`, `strongPushCopNumber`, `strongPushCopNumber_le_weakPushCopNumber`, `weakPushCopNumber_le_copNumber`, `one_lt_strongPushCopNumber_of_not_preconnected` |
| §2 Proposition 2.1, §4 Lemma 4.1 & Remark 4.2 | `PushGame.lean` | `oneCopWeakCaptures_of_isTrapped`, `oneCopStrongCaptures_of_isTrapped`, `exists_strongLegal_isTrapped_of_outDegree_le_one`, `oneCopStrongCaptures_of_outDegree_le_one`, `oneCopStrongCaptures_of_push_outNeighbor_pair` |
| §1 Theorem 1.1, §3 Lemma 3.1 & Lemma 3.2 | `PushableDAG.lean` | `IsPushableToDAG`, `pushSet_compl_reflTransGen_step`, `exists_pushList_compl_reflTransGen_step`, `exists_isPushReachable_isAcyclic_unique_source`, `classicalCapturesFrom_of_isAcyclic_reflTransGen`, `strongPushCopNumber_eq_one_of_isPushableToDAG`, `cyclicDiamondDigraph_benchmark` |
| §1 Proposition 1.2 & Corollary 1.3 | `Degenerate.lean` | `oneCopStrongCaptures_of_induce_degree_le_three`, `isStrongPushCopWin_one_of_degree_le_three_of_components`, `strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`, `strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three`, `strongPushCopNumber_eq_one_of_isDegenerate_three`, `strongPushCopNumber_eq_one_of_maxDegree_le_three`, `strongPushCopNumber_eq_one_of_isOuterplanar`, `strongPushCopNumber_eq_one_of_isTopologicallyPlanar_of_cliqueFree`, `strongPushCopNumber_eq_one_of_gridGraph_three`, `wheelFiveGraph_nonvacuity` |
| §4 Claims 4.4, 4.5, & 4.6 (part 1) | `FourRegularClaims.lean` | `PurePushTrapsWithin`, `purePushTrapsWithin_three_of_outNeighborSet_pair_adj`, `purePushTrapsWithin_two_of_outDegree_ne_two`, `purePushTrapsWithin_four_of_nonEdge_case_one`, `oneCopStrongCaptures_of_nonEdge_case_one` |
| §4 Claim 4.6 (part 2), Lemma 4.3, §1 & §4 Lemma 1.4 & Theorem 1.5 | `MaxDegreeFour.lean` | `oneCopStrongCaptures_of_nonEdge_case_two`, `exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`, `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`, `strongPushCopNumber_eq_one_of_isRegularOfDegree_four`, `strongPushCopNumber_eq_one_of_maxDegree_le_four`, `cyclicOctahedronDigraph_benchmark`, `nonPushableDAGFiveDigraph_benchmark` |

## Formalization Notes

- **Manuscript revision (`arXiv:2505.21450v2`):** This formalization targets `arXiv:2505.21450v2`
  (`main.tex`, lines 1–736, updated 2025-12-25), which incorporates Section 3 (*Graphs Pushable to
  be DAGs*: Lemmas 3.1–3.2 and Theorem 1.1) and states Corollary 1.3 for all $3$-degenerate graphs
  (with the earlier draft 5-class corollary commented out at `main.tex:246–258` and replaced by
  prose noting triangle-free planar graphs, outerplanar graphs, and $3$-dimensional grids). In
  addition to the general $3$-degenerate theorem (`strongPushCopNumber_eq_one_of_isDegenerate_three`)
  and subcubic graphs (`strongPushCopNumber_eq_one_of_maxDegree_le_three`), `Degenerate.lean` also
  instantiates outerplanar graphs (`strongPushCopNumber_eq_one_of_isOuterplanar`), triangle-free
  topologically planar graphs (`strongPushCopNumber_eq_one_of_isTopologicallyPlanar_of_cliqueFree`),
  and $3$-dimensional grid graphs (`strongPushCopNumber_eq_one_of_gridGraph_three`).
- **Lemma 4.3 and Claim 4.6 — capture in disjunct (2):** In Lemma 4.3 (`lemmaRegular_base`,
  `lemmaRegular_step`, `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`)
  and Claim 4.6 (`exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`,
  `oneCopStrongCaptures_of_nonEdge_case_two`), disjunct (2) is formalized as finite-round strong-push
  capture (`OneCopStrongCaptures D c u`) rather than literal sink-trapping (`IsTrapped`). In the
  paper's proof of Claim 4.6 (`main.tex:599–606`, when $yx_2 \notin E(G)$), the cop walks to the
  local neighborhood $U$ and captures the robber directly upon contact (e.g., at $v, v', x', y', w_5,
  w_1, w_8, w_2, w_6$) without necessarily creating a sink vertex. Since sink-trapping implies
  capture by Proposition 2.1 (`oneCopStrongCaptures_of_isTrapped`), this adjustment preserves the
  exact conclusion needed for Lemma 1.4 and Theorem 1.5.
- **Lemma 4.3 — explicit game-trajectory precondition:** `lemmaRegular_step` and
  `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four` make explicit the
  trajectory precondition `S = ∅ ∨ ∃ v ∈ S, u = v ∨ D.Adj v u` (recording that either the game
  just started or the robber stepped to $u$ from a previously visited vertex $v \in S$), which is
  used implicitly in `main.tex:379` when $|N^+(u)| = 3$ to deduce that pushing $u$ leaves
  $N^+(v) = \emptyset$.
- **Proposition 1.2 and Corollary 1.3 across cut vertices:** In `main.tex:239`, the minimal
  counterexample argument deletes a vertex $v$ of degree $\le 3$ and applies Proposition 1.2,
  implicitly assuming $G - v$ remains connected. `Degenerate.lean` proves both literal
  single-vertex deletion (`strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`) and the
  component-wise lifting theorem (`isStrongPushCopWin_one_of_degree_le_three_of_components`) that
  handles disconnected $G - v$ across cut vertices unconditionally.
