# Lower Bounds on Intersection Families for Certain Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Paul Hamrick and Gary Hu**, *"Lower Bounds on Intersection Families for Certain Graphs"*, `arXiv:2510.18064v2` (2025).

## Formalization Notes

Source: Paul Hamrick and Gary Hu, *"Lower Bounds on Intersection Families for Certain Graphs"*, `arXiv:2510.18064v2` (`main3.tex`).

All theorems, propositions, and corollaries of `arXiv:2510.18064v2` hold and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One minor off-by-one numerical entry in Table 1 (`main3.tex:177, 191`) was noted during formalization of Section 3:

### 1. Crossover Point for `S = 5` in Table 1 (`main3.tex:177, 191`)

- **Compiled statement (`main3.tex:177, 191`, `arXiv:2510.18064v2`)**:
  > *"All crossover points are computed by solving $f_{BL}(t) > f_{\text{new}}(t)$ for the smallest integer $t$."*
  >
  > Table 1 (`S = 5` row, `main3.tex:191`): `5 & $t \ge 32$ & $t \ge 1014$ & $[32, 1013]$ & $t = 2404$ \\`
- **Note**: For $S = 5$, $f_{\mathrm{new}}(t) = \frac{(t + 2)(2^5 - 1) + 1}{2^{10}}$ and $f_{BL}(t) = \frac{(t + 11)^5}{2^{50}}$. At $t = 2402$, $(2413)^5 < 74525 \cdot 2^{40}$, so $f_{BL}(2402) < f_{\mathrm{new}}(2402)$; at $t = 2403$, $(2414)^5 - 74556 \cdot 2^{40} = 736{,}635{,}462{,}368 > 0$, so $f_{BL}(2403) > f_{\mathrm{new}}(2403)$ already holds. Thus the exact smallest integer satisfying $f_{BL}(t) > f_{\mathrm{new}}(t)$ for $S = 5$ is $t = 2403$ (off by $1$ from the printed $t = 2404$, which also satisfies $f_{BL}(2404) > f_{\mathrm{new}}(2404)$). All other rows of Table 1 ($S = 2, 3, 4$, with $t_{\mathrm{cross}} = 41, 160, 621$) and all validity intervals and gap lengths match verbatim.
- **Formalization (`Papers/arxiv-2510.18064/BaloghLinz.lean`)**:
  - `Papers.arxiv_2510_18064.table_one_five_crossover_exact` proves `baloghLinzFactor 5 2402 < multipartiteFactor 5 2402 ∧ multipartiteFactor 5 2403 < baloghLinzFactor 5 2403`.
  - `Papers.arxiv_2510_18064.crossover_two`, `crossover_three`, `crossover_four`, and `crossover_five` characterize `multipartiteFactor S t < baloghLinzFactor S t ↔ c ≤ t` with `c = 41, 160, 621, 2403`, respectively.

## Source & Attribution

- **Title**: *Lower Bounds on Intersection Families for Certain Graphs*
- **Author(s)**: Paul Hamrick, Gary Hu
- **Copyright**: Copyright © 2025 Paul Hamrick, Gary Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18064 (`arXiv:2510.18064v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.PathFourIntersectingOptimalityConjecture` (`PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily`), passed as an explicit hypothesis to `Papers.arxiv_2510_18064.card_le_christofides_of_pathFourOptimality`, `card_le_christofides_of_pathFourOptimality_fintype`, `card_lt_of_pathFourOptimality_of_not_isStarForest`, and `alonSpencerIntersectingConjecture_of_pathFourOptimality`. Both `SimpleGraph.PathFourIntersectingOptimalityConjecture` and `SimpleGraph.AlonSpencerIntersectingConjecture` are open conjectures defined as `Prop` predicates (never kernel axioms); `SimpleGraph.SimonovitsSosPathFourConjecture` is disproved unconditionally.

## Scope & Summary

All definitions, theorems, propositions, corollaries, constructions, and comparison bounds in `main3.tex` (`arXiv:2510.18064v2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms:

- **Section 1 (Introduction & Christofides's Theorem, `main3.tex:47–86`)**: Formalizes $H$-intersecting families of spanning subgraphs of $K_n$ (`SimpleGraph.IsSubgraphIntersecting`, Definition 1.1), proves equivalence with subgraph isomorphism inside pairwise edge intersections, establishes the baseline supergraph lower bound $2^{\binom{n}{2} - |E(H)|}$, constructs the 17-subgraph $P_4$-intersecting family on the 7-edge host graph of Figure 1, proves Christofides's lower bound $\frac{17}{128} \cdot 2^{\binom{n}{2}}$ for all $n \ge 6$ (Theorem 1.2), proves the general host-density lifting principle (with explicit non-vacuity witness on `christofidesHostGraph`), and proves the negation of the Simonovits–Sós $P_4$ conjecture (Conjecture 1.1, `¬ SimpleGraph.SimonovitsSosPathFourConjecture`).
- **Section 2 (A Construction via Multipartite Graphs, `main3.tex:88–146`)**:
  - **Theorem 2.1**: Gives $H$-intersecting families for $H = K_{s_1, \dots, s_{k-1}, t}$ of size at least $\frac{(t + 2)(2^{s_1 + \cdots + s_{k-1}} - 1) + 1}{2^{|E(K_{s_1, \dots, s_{k-1}, t+2})|}} 2^{\binom{n}{2}} > \frac{1}{2^{|E(H)|}} 2^{\binom{n}{2}}$ whenever $k \ge 2$, $s_i > 0$, $t \ge 2^{\sum s_i}$, and $n \ge \sum s_i + t + 2$.
  - **Corollary 2.2**: Specializes Theorem 2.1 to the complete bipartite case $H = K_{s, t}$.
  - **Proposition 2.3**: Proves the general host-graph supergraph construction from subgraphs whose edge complements are pairwise disjoint.
- **Section 3 (Comparison to the Balogh–Linz Bound, `main3.tex:148–207`)**: Proves the ordered-pair edge-sum formula for `completeMultipartiteGraphFin`, constructs the Balogh–Linz host family on $K_{s_1, \dots, s_r, t + 2S}$ and proves Theorem 3.1 (`exists_baloghLinz_completeMultipartite_intersecting`, giving an $H$-intersecting family of exact size $(t + 2S + 1)^S \cdot 2^{\binom{n}{2} - |E(H)| - 2S^2} > 2^{\binom{n}{2} - \sum_{i<j} s_i s_j - \sum_i s_i t}$ for $r \ge 1$, $s_i \ge 1$, $t > 2^{2S} - 2S - 1$, and $n \ge 3S + t$), characterizes the validity ranges of $f_{\mathrm{new}}(t)$ and $f_{BL}(t)$ (`one_lt_multipartiteFactor_iff`, `one_lt_baloghLinzFactor_iff`), proves nonemptiness and exact sizes of the validity gaps `[2^S, 2^(2S) - 2S - 1]` for $S = 2, 3, 4, 5$ (`8, 50, 232, 982`), proves asymptotic superiority of $f_{BL}(t)$ for $S \ge 2$, and proves all exact crossover thresholds for Table 1 (`41, 160, 621, 2403`; see `## Formalization Notes`) as well as the $S = 5, t = 1014$ comparison.
- **Section 4 (Applications and New Bounds, `main3.tex:209–249`)**: Proves all four complete-bipartite bounds in Corollary 4.1 ($K_{2,4}$, $K_{3,8}$, $K_{4,16}$, $K_{5,32}$) and all four complete-multipartite bounds in Corollary 4.2 ($K_{1,1,4}$ with $\frac{19}{2^{13}}$ vs. $\frac{16}{2^{13}}$, $K_{1,2,8}$, $K_{2,2,16}$, and $K_{1,1,1,8}$).
- **Section 5 (On the Optimality of the $P_4$ Bound, `main3.tex:251–283`)**:
  - The open conjectures discussed in Section 5 — `SimpleGraph.PathFourIntersectingOptimalityConjecture` (Conjecture 5.1) and `SimpleGraph.AlonSpencerIntersectingConjecture` (Conjecture 5.2) — are defined as `Prop` predicates in `PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily`. We prove unconditionally under standard Lean axioms that `PathFourIntersectingOptimalityConjecture` implies `AlonSpencerIntersectingConjecture`, combining the forbidden-subgraph characterization of finite star-forests (`¬ H.IsStarForest ↔ K_3 ⊑ H ∨ P_4 ⊑ H`) with the Chung–Graham–Frankl–Shearer $K_3$-intersecting bound $\frac{1}{4} \cdot 2^{\binom{t}{2}}$.
  - Theorem 5.3 (optimality of the $\frac{17}{128}$ Christofides density across all $P_4$-intersecting families generated from connected 6-vertex host graphs with 7 or 8 edges) is proved mathematically in Lean under standard Lean axioms (without invoking external Python scripts or `native_decide`): Catalan breadth-first spanning-tree canonicalization reduces arbitrary connected 6-vertex host graphs with 7 or 8 edges to the 19 seven-edge and 22 eight-edge isomorphism classes, where verified branch-and-coloring certificates on the auxiliary $P_4$-intersection compatibility graph bound every clique by $17$ and $34$, respectively, yielding the $\frac{17}{128} \cdot 2^{\binom{n}{2}}$ upper bound for both exact host extensions (`hostSupergraphFamily`) and unrestricted supergraph closures (`hostSupergraphClosure`), alongside explicit 7-edge and 8-edge attainment witnesses.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/ExtremalGraphTheory/IntersectingFamily.lean` | Reusable `SimpleGraph.IsSubgraphIntersecting` API, `hostSupergraphFamily`, `SimpleGraph.IsStarForest` and its $(K_3, P_4)$-free characterization, the Chung–Graham–Frankl–Shearer triangle-intersecting bound, `christofidesHostGraph`, `christofidesHostFamily`, and canonical conjecture `Prop` definitions |
| `Papers/arxiv-2510.18064/Christofides.lean` | Section 1: subgraph-isomorphism equivalence, baseline supergraph lower bound, Figure 1 `P_4`-intersection proof, Theorem 1.2 (`17 / 128` for `n ≥ 6`), disproof of Conjecture 1.1 (`SimonovitsSosPathFourConjecture`), and host-density lifting principle with witness |
| `Papers/arxiv-2510.18064/Multipartite.lean` | Sections 2 and 4: Proposition 2.3 (`exists_isSubgraphIntersecting_of_disjoint_compl`), complete multipartite edge counts, Theorem 2.1 (`exists_completeMultipartite_intersecting_lower_bound`), Corollary 2.2 (`exists_completeBipartite_intersecting_lower_bound`), and Corollaries 4.1–4.2 |
| `Papers/arxiv-2510.18064/BaloghLinz.lean` | Section 3: exact ordered-pair multipartite edge-sum formula, proof of Theorem 3.1 (`exists_baloghLinz_completeMultipartite_intersecting`), improvement factors `baloghLinzFactor` and `multipartiteFactor`, validity gaps, asymptotic dominance, and exact Table 1 crossover characterizations |
| `Papers/arxiv-2510.18064/CatalanBfs.lean` | Section 5 helper: 15-bit edge-mask representation on `Fin 6` and Catalan BFS spanning-tree canonicalization into the 19 seven-edge and 22 eight-edge canonical host graphs |
| `Papers/arxiv-2510.18064/HostCertificatesCore.lean` | Section 5 helper: fast 15-bit `P_4`-containment test and branch-and-color certificate verifier with soundness proofs (`#𝒢 ≤ K`) |
| `Papers/arxiv-2510.18064/HostCertificatesEightA.lean` | Section 5 helper: verified `34`-clique certificates for canonical 8-edge hosts `canonMasks8[0..10]` |
| `Papers/arxiv-2510.18064/HostCertificatesEightB.lean` | Section 5 helper: verified `34`-clique certificates for canonical 8-edge hosts `canonMasks8[11..21]` |
| `Papers/arxiv-2510.18064/HostCertificates.lean` | Section 5 helper: verified `17`-clique certificates for canonical 7-edge hosts and combined isomorphism-invariant bounds (`#𝒢 ≤ 17` and `#𝒢 ≤ 34`) for all connected 6-vertex host graphs with 7 or 8 edges |
| `Papers/arxiv-2510.18064/Optimality.lean` | Section 5: conditional deduction Conjecture 5.1 → Conjecture 5.2 (`alonSpencerIntersectingConjecture_of_pathFourOptimality`), 8-edge attainment witness, and Theorem 5.3 (`host_density_le_christofides_of_connected_six`, `card_kn_hostSupergraphFamily_le_christofides_of_connected_six`, `card_kn_hostSupergraphClosure_le_christofides_of_connected_six`, `christofides_density_optimal_connected_six_seven_or_eight`) |
| `Papers/arxiv-2510.18064.lean` | Top-level umbrella module exporting `Papers.arxiv_2510_18064` |
