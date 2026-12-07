# Diameter Constraints in 2-distance Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Oleksiy Al-saadi and Joseph Natal
- **Source**: `arXiv:2501.01575v2` (`main.tex`)

## Formalization Notes

Statement discrepancies and formalization notes recorded against the compiled LaTeX source
`main.tex` (`arXiv:2501.01575v2`, Oleksiy Al-saadi and Joseph Natal,
*Diameter Constraints in 2-distance Graphs*).

### Note

#### 1. Endpoint index parity in Definition 1 (`def:D2PHalved`, `main.tex:198–201`, `arXiv:2501.01575v2`)

- **Source statement**: For a $k$-vertex walk $P = \langle v_1 v_2 \cdots v_{k-1} v_k \rangle$ in
  $G$ whose odd-positioned $2$-step subwalks $P[v_i, v_{i+2}]$ ($i \in [1, k-2]$ odd) are induced,
  Definition 1 sets $p = k - (k \bmod 2)$ and defines $D_2(P) = \langle v_1 v_3 \cdots v_{p-2} v_p
  \rangle$ as a walk in $G_2$.
- **Note**: The expression $p = k - (k \bmod 2)$ rounds $k$ down to an *even* integer
  ($p = k$ when $k$ is even and $p = k - 1$ when $k$ is odd), whereas the vertices of $D_2(P)$
  listed in the sequence $v_1, v_3, \dots$ have *odd* $1$-based indices. As shown in Figure 2
  (`fig:halved`, `main.tex:203–244`, where $k = 8$ and $D_2(P) = \langle v_1, v_3, v_5, v_7
  \rangle$ ends at $v_7$, not $v_8$), the intended greatest odd index $\le k$ is
  $p = 2\lfloor (k - 1) / 2 \rfloor + 1 = k - ((k + 1) \bmod 2)$. When $k$ is even (for example
  $k = 4$ along $P_4$), $v_{k-1}$ and $v_k$ are adjacent in $G$, so $\{v_{k-1}, v_k\}$ is not an
  edge of $G_2$.
- **Counterexample**: `Papers.arxiv_2501_01575.exists_hasInducedEvenSteps_not_adj_penultimate_last`
  (`Papers/arxiv_2501_01575/TwoDistanceWalks.lean`) exhibits the $4$-vertex path walk of length $3$
  on `pathGraph 4`, satisfying `Walk.HasInducedEvenSteps`, while `p.getVert 2` ($v_3$) and
  `p.getVert 3` ($v_4$) are non-adjacent in `(pathGraph 4).distGraph 2`.
- **Amended formalization**: `Papers.arxiv_2501_01575.Walk.halvedWalk` (`TwoDistanceWalks.lean`) maps any walk
  `p : G.Walk u v` satisfying `Walk.HasInducedEvenSteps p` to a walk in `G.distGraph 2` of length
  `p.length / 2` ending at `p.getVert (2 * (p.length / 2))` (corresponding to $1$-based index
  $2\lfloor (k - 1) / 2 \rfloor + 1$).

#### 2. Vertex-count threshold for the complement of a path (`main.tex:950`, `arXiv:2501.01575v2`)

- **Source statement**: Section 4 (`main.tex:950`) states that graphs with $\mathrm{diam}(G) = 2$
  and $\mathrm{diam}(G_2) = |V| - 1$ exist, and notes: *"For example, this property holds if $G$ is
  the complement of a path that has $|V| \ge 4$."*
- **Note**: On $|V| = 4$ vertices, the complement $\overline{P_4}$ of the $4$-vertex path
  $P_4$ is itself isomorphic to $P_4$; consequently $\mathrm{diam}(\overline{P_4}) = 3 \ne 2$, and
  its $2$-distance graph $(\overline{P_4})_2$ consists of two disjoint edges and is disconnected
  ($\mathrm{ediam}((\overline{P_4})_2) = \top$). Both stated properties hold for all $|V| \ge 5$.
- **Counterexample**: `Papers.arxiv_2501_01575.ediam_compl_pathGraph_four`,
  `Papers.arxiv_2501_01575.not_connected_distGraph_two_compl_pathGraph_four`, and
  `Papers.arxiv_2501_01575.ediam_distGraph_two_compl_pathGraph_four` (`Papers/arxiv_2501_01575/Sharpness.lean`)
  prove on `(pathGraph 4)ᶜ` (`Fin 4`) that `(pathGraph 4)ᶜ.ediam = 3` and
  `((pathGraph 4)ᶜ.distGraph 2).ediam = ⊤`.
- **Amended formalization**: `Papers.arxiv_2501_01575.ediam_compl_pathGraph`,
  `Papers.arxiv_2501_01575.distGraph_two_compl_pathGraph`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_compl_pathGraph`,
  and `Papers.arxiv_2501_01575.diam_distGraph_two_compl_pathGraph` (`Sharpness.lean`) prove for every $n \ge 5$
  that `(pathGraph n)ᶜ.ediam = 2`, `(pathGraph n)ᶜ.distGraph 2 = pathGraph n`, and
  `((pathGraph n)ᶜ.distGraph 2).diam = n - 1`.

### Formalization Notes (No Theorem Discrepancy)

- **Containment notation in Lemma 6 (`lem:compPathLowDiam`, `main.tex:700`, `arXiv:2501.01575v2`)**:
  Line 700 writes $N_G(u) \cap A = \{a_i, a_j\}$ with $|i - j| > 2$, whereas Case 1 of its proof
  (`main.tex:709`) constructs a third neighbor of $u$ in $A$ and Theorem 7 (`main.tex:841, 843`)
  cites Lemma 6 in the containment form $N_G(u_1) \cap A \supseteq \{a_b, a_d\}$ and
  $N_G(u_2) \cap A \supseteq \{a_p, a_q\}$. (Because Theorem 7 subsequently shows that the
  hypotheses of Lemma 6 are jointly inconsistent for $k \ge 3$, the literal equality is vacuously
  true as a standalone implication; to preserve the non-vacuous proof chain, Lemma 6 is formalized
  directly in its containment form `exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two`
  prior to proving Theorem 7.)
- **Boolean encoding conventions in Section 4 (`main.tex:954, 962`, `arXiv:2501.01575v2`)**:
  In the informal SAT overview, $b_{i,k} = \bigvee_j (a_{i,j} \land a_{j,k} \land \lnot a_{i,k})$
  applies to off-diagonal entries $i \ne k$ (`distGraph_two_adj_iff_exists_two_step`), and the
  condition $\mathrm{diam}(G) > 2$ corresponds to the existence of distinct non-adjacent vertices
  with no common neighbor (`two_lt_ediam_iff`).

## Source & Attribution

- **Title**: *Diameter Constraints in 2-distance Graphs*
- **Author(s)**: Oleksiy Al-saadi, Joseph Natal
- **Copyright**: Copyright © 2025 Oleksiy Al-saadi, Joseph Natal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01575 (`arXiv:2501.01575`); DOI: https://doi.org/10.1016/j.procs.2025.10.276
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

For a simple graph $G = (V, E)$, its $2$-distance graph $G_2$ (`G.distGraph 2`) is the simple graph
on the same vertex set $V$ in which two vertices are adjacent if and only if their geodesic
distance in $G$ equals $2$. Al-saadi and Natal resolve the conjecture of Jafari and Musawi by
proving that whenever $\mathrm{diam}(G) = k \ge 3$, either $G_2$ is disconnected
($\mathrm{ediam}(G_2) = \top$) or $\lceil k / 2 \rceil \le \mathrm{diam}(G_2) \le k + 2$, and
establish that the upper bound $k + 2$ is sharp for $k = 3$ and for every even $k > 3$.

This directory formalizes the mathematical definitions, lemmas, propositions, theorems,
corollaries, and structural graph families of `arXiv:2501.01575v2` in Lean 4 using Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms:

- **Sections 1--2 (Preliminaries, lower bound, and cycle examples)**: modeled directly on
  `SimpleGraph V`, `G.distGraph 2`, `G.edist`, `G.ediam`, `G.diam`, and `SimpleGraph.Walk`,
  including a self-contained proof of the cited lower bound $\lceil k / 2 \rceil \le
  \mathrm{diam}(G_2)$ (`ceil_half_le_diam_distGraph_two`, `ceil_half_le_ediam_distGraph_two`),
  disconnectedness of $(C_{2m})_2$ (`not_connected_distGraph_two_cycleGraph_even`), and the
  self-$2$-distance isomorphism $C_{2m + 1} \simeq_g (C_{2m + 1})_2$
  (`nonempty_iso_distGraph_two_cycleGraph_odd`).
- **Section 3 (Main diameter bounds and sharpness)**: every intermediate result leading to the
  contradiction in Theorem `lem:k+2Upper` (`def:D2PHalved`, `lem:upperBound2Dist`,
  `prop:centerTriangle`, `lem:nextForcedEdges`, `lem:AInducedComp`, `lem:compPathLowDiam`) is
  proved directly by its combinatorial argument prior to deducing `lem:k+2Upper` and `thm:k+2Full`,
  followed by explicit constructions proving Corollary `cor:keven` for $k = 3$ (`sharpGraphThree`
  on `Fin 7`) and all even $k = 2m \ge 4$ (`cycleWithTriangle m` on `Option (Fin (4 * m))`).
- **Section 4 (Higher-order $2$-distance graphs and adjacency encodings)**: formalizes the
  path-complement family `(pathGraph n)ᶜ` ($\mathrm{diam}(\overline{P_n}) = 2$ and
  $(\overline{P_n})_2 = P_n$ of diameter $n - 1$ for $n \ge 5$, together with the $n = 4$ boundary
  case) and the propositional characterizations of off-diagonal adjacency in $G_2$ and
  $\mathrm{diam}(G) > 2$ (`distGraph_two_adj_iff_exists_two_step`, `two_lt_ediam_iff`). Empirical
  SAT solver timings and exhaustive small-graph census plots (`fig:reduced`, $|V| \le 13$) are not
  theorem statements; the $(d, d_2) = (6, 8)$ witness on $13$ vertices highlighted in `fig:reduced`
  is covered rigorously by `cycleWithTriangle 3`.

## Module Architecture and Source Correspondence

| Module | Main Lean Declarations | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_01575.TwoDistanceWalks` | `distGraph_two_adj_iff`, `ediam_le_two_mul_distGraph_two_ediam`, `ceil_half_le_diam_distGraph_two`, `ceil_half_le_ediam_distGraph_two`, `Walk.HasInducedEvenSteps`, `Walk.halvedWalk`, `Walk.halvedWalk_length`, `Walk.halvedWalk_getVert`, `distGraph_two_edist_getVert_le_of_shortest`, `exists_hasInducedEvenSteps_not_adj_penultimate_last`, `distGraph_two_adj_iff_exists_two_step`, `two_lt_ediam_iff` | Abstract & Section 1 (lines 133, 145); Section 3, Definition 1 (`def:D2PHalved`, lines 198--201); Section 4 (lines 952--964) |
| `Papers.arxiv_2501_01575.DiameterBounds` | `adj_endpoints_center_of_shortest_walk_distGraph_two`, `adj_endpoints_of_adj_interior_of_shortest_walk_distGraph_two`, `isClique_endpoints_interior_of_shortest_walk_distGraph_two`, `adj_endpoints_pred_of_shortest_walk_distGraph_two`, `shortestWalkInduceComplPathIso`, `induced_compl_pathGraph_of_shortest_walk_distGraph_two`, `exists_far_neighbors_of_adj_support_shortest_walk_distGraph_two`, `not_exists_shortest_walk_distGraph_two_length_add_three`, `ediam_distGraph_two_eq_top_or_le_add_two`, `not_connected_or_diam_distGraph_two_le_add_two`, `ediam_distGraph_two_eq_top_or_mem_Icc`, `ediam_distGraph_two_eq_top_or_diam_mem_Icc`, `not_connected_or_diam_distGraph_two_mem_Icc` | Section 3: Lemma 2 (`lem:upperBound2Dist`, lines 248--593), Proposition 3 (`prop:centerTriangle`, lines 597--604), Lemma 4 (`lem:nextForcedEdges`, lines 608--617), Theorem 5 (`lem:AInducedComp`, lines 621--695), Lemma 6 (`lem:compPathLowDiam`, lines 699--712), Theorem 7 (`lem:k+2Upper`, lines 829--850), Theorem 8 (`thm:k+2Full`, lines 855--858) |
| `Papers.arxiv_2501_01575.Sharpness` | `cycleWithTriangle`, `ediam_cycleWithTriangle`, `ediam_distGraph_two_cycleWithTriangle`, `sharpGraphThree`, `ediam_sharpGraphThree`, `ediam_distGraph_two_sharpGraphThree`, `exists_sharp_distGraph_two_ediam`, `exists_sharp_distGraph_two_diam`, `ediam_compl_pathGraph`, `distGraph_two_compl_pathGraph`, `ediam_distGraph_two_compl_pathGraph`, `ediam_compl_pathGraph_four`, `not_connected_distGraph_two_compl_pathGraph_four`, `not_connected_distGraph_two_cycleGraph_even`, `nonempty_iso_distGraph_two_cycleGraph_odd` | Section 1 (`fig:evenDisc`, line 147); Section 3, Corollary 9 (`cor:keven` & `ref:StarCutset`, lines 861--941); Section 4 (line 950) |
