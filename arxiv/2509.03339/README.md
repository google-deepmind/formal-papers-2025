# Line Graphs of Non-Word-Representable Graphs are Not Always Non-Word-Representable (`arXiv:2509.03339`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Line Graphs of Non-Word-Representable Graphs are Not Always
Non-Word-Representable"* (`arXiv:2509.03339v1`, 2025-09-03) by Khyodeno Mozhui, Tithi Dwary, and
K. V. Krishna.

All definitions, lemmas, propositions, remarks, claims, and theorems in the paper—together with
every cited external prerequisite—are proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero conditional hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing
Khyodeno Mozhui, Tithi Dwary, and K. V. Krishna, *"Line Graphs of Non-Word-Representable Graphs
are Not Always Non-Word-Representable"*, `arXiv:2509.03339v1` (2025-09-03,
`Line_Graphs_arxiv.tex`). None of the paper's main theorems
(Theorem 2, Theorem 3) or main structural lemmas (Lemma 1,
Lemma 3, Lemma 4) are affected.

### 1. Proposition 1 (`Line_Graphs_arxiv.tex`, lines 260–266, `arXiv:2509.03339v1`)

- **Compiled statement**: Proposition 1 states:
  > *"Let $w$ represents a graph $G = (V,E)$, and $a,b,c \in V$ and $\overline{ab}, \overline{ac} \in E$. Then
  > - if $\overline{bc} \not \in E$ then both the statements $\exists (abca)$ and $\exists (acba)$ are true for $w$, while
  > - if $\overline{bc} \in E$ then exactly one of the statement $\forall (abca)$ and $\forall (acba)$ is true for $w$."*

- **Observation**: In Section 1 (`Line_Graphs_arxiv.tex`, lines 48–52), word-representability is
  defined via arbitrary words over $V$ (noting separately that every word-representable graph also
  admits a $k$-uniform representing word). Without assuming that $w$ is $k$-uniform (a hypothesis
  present in the cited source `[kitaev_line2,kitaev_linegraphs]` and explicitly assumed in the
  proof of Theorem 2 at line 282), **both** bullets admit small counterexamples:
  1. On the $3$-vertex path $P_3$ with edges $\overline{01}$ and $\overline{02}$ (so
     $\overline{12} \notin E$), the non-uniform word $w = 10120$ represents $P_3$, yet its only
     cyclic intervals between consecutive $0$'s are $12$ and $1$, so $\exists (0210)$ fails
     (`counterexample_prop_1_not_adj`).
  2. Even for a $1$-uniform word, bullet 1 does not exclude $b = c$: on $K_2$ represented by
     $w = 01$ with $a = 0$ and $b = c = 1$, we have $\overline{01} \in E$ and
     $\overline{11} \notin E$, yet $\exists (0110)$ fails (`counterexample_prop_1_not_adj_self`).
  3. On the triangle $K_3$, the non-uniform word $w = 01201$ represents $K_3$, yet the cyclic
     interval $1$ between consecutive $0$'s omits $2$, so neither $\forall (0120)$ nor
     $\forall (0210)$ holds (`counterexample_prop_1_triangle`).

- **Resolution in Lean**: In `Papers/arxiv_2509_03339/SmallGraphs.lean`, we formalize the three
  counterexample theorems above alongside the amended statements assuming $w$ is $k$-uniform (and
  $b \ne c$ in bullet 1): `cyclicExistsOrder_and_symm_of_not_adj_repaired` and
  `xor_cyclicForallOrder_of_triangle_repaired`. All applications of Proposition 1 in
  Theorem 2 use a $k$-uniform word on distinct vertices.

### 2. Remark 4(iv) and Remark 6 (`Line_Graphs_arxiv.tex`, lines 809 and 818–820, `arXiv:2509.03339v1`)

- **Compiled statement**: Remark 4(iv) states:
  > *"For all $1 \le i \le 2n$, there is no directed path from a vertex of $L_i'$ to any vertex
  > of $L_{i+1}'$ in $L(B_{2n+1})$."*

  Remark 6 subsequently notes that Remark 4 carries over to the full
  orientation $D$ on $L(\mu(C_{2n+1}))$.

- **Observation**: By Remark 3 (lines 797–799), for every $1 \le j \le 2n+1$ the
  column clique $L_j'$ contains the apex-shadow edge $a_{0j'}$ (specifically,
  $L_1' = \{a_{01'}, a_{21'}, a_{(2n+1)1'}\}$, $L_j' = \{a_{0j'}, a_{(j-1)j'}, a_{(j+1)j'}\}$ for
  $2 \le j \le 2n$, and $L_{2n+1}' = \{a_{0(2n+1)'}, a_{1(2n+1)'}, a_{(2n)(2n+1)'}\}$). By Step I(i)
  (line 485: for $0 \le r \le 2n+1$, $\overrightarrow{a_{rj_1'} a_{rj_2'}}$ whenever $j_1 < j_2$),
  at $r = 0$ and $j_1 = i < i + 1 = j_2$ there is a directed edge
  $$
    \overrightarrow{a_{0i'} a_{0(i+1)'}}
  $$
  in $L(B_{2n+1})$ from $a_{0i'} \in L_i'$ to $a_{0(i+1)'} \in L_{i+1}'$ for every $n \ge 2$ and
  every $1 \le i \le 2n$ (depicted explicitly along the bottom row $L_0$ of Fig. 10 and
  Fig. 12). Even starting outside $L_0$, the two-step path
  $a_{21'} \to a_{01'} \to a_{02'}$ goes from $a_{21'} \in L_1' \setminus L_0$ to
  $a_{02'} \in L_2' \cap L_0$.

- **Resolution in Lean**: Along every directed walk in $L(B_{2n+1})$ (and in $D$), the row index
  $r$ is non-increasing while the column index $j$ is non-decreasing, and $L_0$ has no outgoing
  edges leaving $L_0$ in $D$ (`levelL_zero_closed`). Consequently, for all $n \ge 2$ and
  $1 \le i \le 2n$, **there is no directed path in $L(B_{2n+1})$ (or in $D$) from any vertex of
  $L_i'$ to any vertex of $L_{i+1}' \setminus L_0$** (because any such path would remain in rows
  $r \ge 1$ and require a horizontal step $a_{ri'} \to a_{r(i+1)'}$ with $r \ge 1$, impossible
  since the two cycle neighbors of $r$ in $C_{2n+1}$ do not differ by $1$ when $2n + 1 \ge 5$). In
  `Papers/arxiv_2509_03339/MycielskiCycleSemiTransitive.lean`, we formalize both the explicit
  compiling counterexamples (`counterexample_rem_step1_iv` and
  `counterexample_rem_step1_iv_from_non_apex`) and the repaired non-reachability theorems into
  $L_{i+1}' \setminus L_0$ (`rem_step1_iv_repaired` and `rem_step3_iv_repaired`). Every application
  in Lemma 4 targets edges $a_{rj'}$ with $r \ge 1$ (since no edge in $L_0$ is adjacent
  to any cycle edge $c_{uv}$), so Lemma 4 and Theorem 3 hold unconditionally
  as stated.

## Source & Attribution

- **Title**: *Line Graphs of Non-Word-Representable Graphs are Not Always Non-Word-Representable*
- **Author(s)**: Khyodeno Mozhui, Tithi Dwary, K. V. Krishna
- **Copyright**: Copyright © 2025 Khyodeno Mozhui, Tithi Dwary, K. V. Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03339 (`arXiv:2509.03339`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Highlights

A simple graph $G = (V, E)$ is *word-representable* (`SimpleGraph.IsWordRepresentable`) if there
exists a finite word $w$ over $V$ in which two distinct vertices alternate (`List.AlternatesIn`) if
and only if they are adjacent in $G$. By the Halldórsson–Kitaev–Pyatkin theorem
(`SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable`), a finite simple graph is
word-representable if and only if it admits an acyclic, shortcut-free (*semi-transitive*)
orientation (`SimpleGraph.SemiTransitivelyOrientable`).

This formalization establishes:

1. **Non-word-representable small line graphs and open-problem remarks (`SmallGraphs.lean`)**:
   - Word-representability of $L(K_4)$, non-word-representability of $L(K_4')$ (Lemma 1),
     and deduced non-word-representability of $L(K_n)$ for $n \ge 5$, of $L(G)$ for any connected
     graph $G$ on at least $5$ vertices containing $K_4$ (Remark 1), and of iterated
     line graphs $L^k(G)$ ($k \ge 2$) for connected $6$-vertex graphs with maximum degree at least $4$.
   - Cyclic interval triple orderings $\exists(abca)$ and $\forall(abca)$ (Notation 1),
     Proposition 1 (with counterexamples for non-uniform words and $b = c$ plus the
     repaired $k$-uniform statement; see `## Formalization Notes`), Lemma 2, and the complete
     orientation-forcing proof of Theorem 2 showing that $L(W_5')$—and consequently
     $L(A)$ for the graph $A$ of Fig. 3—is non-word-representable.
2. **Mycielski graphs of odd cycles and semi-transitive line-graph orientations
   (`MycielskiCycleDefs.lean`, `MycielskiCycleSemiTransitive.lean`)**:
   - Complete proof that $\mu(C_{2n+1})$ is non-word-representable for every $n \ge 1$
     (`not_isWordRepresentable_mycielski_odd_cycle`), together with $W_5' \subseteq \mu(C_3)$,
     $A \cong \mu(C_3)$, non-word-representability of $L(\mu(C_3))$, and Remark 2.
   - Edge partition of $\mu(C_{2n+1})$ into $C_{2n+1}$ and $B_{2n+1}$, level cliques $L_r$ and
     $L_j'$ (Remark 3), explicit construction of the three-part orientation $D$ of
     $L(\mu(C_{2n+1}))$ (Steps I–III), semi-transitivity of $D$ on $L(B_{2n+1})$ and $L(C_{2n+1})$,
     and directed non-reachability lemmas (Remark 4, Remark 5,
     Remark 6; see `## Formalization Notes` for the apex-row boundary note on Remark 4(iv)).
   - Proofs that $D$ is acyclic (Lemma 3) and shortcut-free (Lemma 4),
     establishing Theorem 3: for all $n \ge 2$, the line graph $L(\mu(C_{2n+1}))$ is
     word-representable, settling Problem 1 in the negative.

## File Layout

- `Papers/arxiv_2509_03339.lean`: Top-level umbrella module exporting all paper declarations inside
  `namespace Papers.arxiv_2509_03339`.
- `Papers/arxiv_2509_03339/SmallGraphs.lean`: Section 2 constructions and proofs ($K_4'$, $A$,
  $W_5'$, Lemma 1, Remark 1, Proposition 1 counterexamples
  and $k$-uniform repair, Lemma 2, Theorem 2).
- `Papers/arxiv_2509_03339/MycielskiCycleDefs.lean`: Non-word-representability of $\mu(C_{2n+1})$
  ($n \ge 1$), edge decomposition $B_{2n+1} \sqcup C_{2n+1}$, level cliques (Remark 3),
  and Steps I–III of the orientation $D$.
- `Papers/arxiv_2509_03339/MycielskiCycleSemiTransitive.lean`: $\mu(C_3)$ and Remark 2,
  reachability remarks, Lemma 3, Lemma 4, Theorem 3, and the
  unconditional negative resolution of Problem 1.
- `## Formalization Notes`: Formalization notes, counterexamples, and amended statements
  for Proposition 1 ($k$-uniformity and $b \ne c$) and Remark 4(iv)
  (the $L_0$ boundary case).
