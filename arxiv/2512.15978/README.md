# Formalization of `arXiv:2512.15978`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on the rainbow Turán number of brooms with length 2 handles*
- **Author(s)**: Anastasia Halfpap
- **Copyright**: Copyright © 2025 Anastasia Halfpap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15978 (`arXiv:2512.15978v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## What Is Formalized

- **Rainbow Turán framework** (`PaperLib.Combinatorics.ExtremalGraphTheory.RainbowTuran`): rainbow edge-colorings, rainbow subgraph copies, rainbow-$F$-free proper edge-colorings, and the rainbow Turán number $\mathrm{ex}^*(n, F)$ (`SimpleGraph.rainbowExtremalNumber`), together with the Keevash–Mubayi–Sudakov–Verstraëte lower bound $\mathrm{ex}(n, F) \le \mathrm{ex}^*(n, F)$, connected-component and disjoint-copy transfer, and strict separation on $C_4$ ($n = 4$).
- **Plantholt's edge-coloring theorem** (`PaperLib.Combinatorics.EdgeColoring.Plantholt`): necessity direction, maximum-degree pigeonhole, unconditional base cases ($k = 2$ and an infinite extremal family for all even $k > 0$), single-edge and parity sharpness counterexamples ($K_5 - e$ at $k = 4$, $K_4$ at $k = 3$), Plantholt's published theorem (`SimpleGraph.colorable_lineGraph_of_plantholt`), and its biconditional and $\Delta$-free corollaries.
- **Brooms and rainbow $B_{k,2}$ characterization** (`Papers.arxiv_2512_15978.Defs`): the broom $B_{k,\ell}$ (`broomGraph`), tree and edge-count properties, $B_{2,2} \cong P_2$, $k$-edge-colorings and $k$-edge-colorability, good/bad subgraphs of $K_{k+1}$, and bidirectional handle-and-bristles characterization of rainbow $B_{k,2}$ copies.
- **Degenerate $B_{2,2}$, general upper bound, and odd-$k$ extremal theory** (`Papers.arxiv_2512_15978.Structural`): exact values $\mathrm{ex}^*(n, B_{2,2}) = \mathrm{ex}(n, B_{2,2}) = \lfloor n / 2 \rfloor$, the star vs. order-$(k + 1)$ connected-component dichotomy for $k \ge 3$, the upper bound $2\,\mathrm{ex}^*(n, B_{k,2}) \le k n$, universal rainbow-$B_{k,2}$-freeness of any proper $k$-edge-coloring of $K_{k+1}$ (`isRainbowFree_top_of_odd_of_isProperEdgeColoring`), odd-$k$ tightness via $1$-factorization of $K_{k+1}$, and the unique extremal characterization (disjoint copies of $K_{k+1}$) when $(k + 1) \mid n$.
- **Even-$k$ component structure, Claims 1 & 2, and Construction 2.1** (`Papers.arxiv_2512_15978.EvenClaims`): the $(k - 1)$-regular lower bound, densest-component structure ($|V(H)| = k + 1$, $|E(H)| = k^2 / 2$, exact $k$-edge-coloring), the global upper bound $2(k + 1)|E(G)| \le k^2 n$, the maximum-degree observation $\Delta(H) = k$ for $k^2/2$-edge subgraphs of $K_{k+1}$, Claim 1, the non-existence of good subgraphs in $K_3$ and $K_5$ (Claim 2), and Construction 2.1 together with its refutation for all even $k \ge 2$ (both per-component and for the full $n$-vertex disjoint-copy construction when $n \ge k + 1$) and the explicit Figure 3 witness for $k = 4$.
- **Plantholt necessity and explicit $k$-edge-coloring of good cycle subgraphs** (`Papers.arxiv_2512_15978.GoodSubgraphColoring`): necessity direction of Plantholt's theorem (`|E(G)| ≤ k^2 / 2` for $k$-edge-colorable graphs on $k + 1$ vertices with even $k$), and an explicit proper $k$-edge-coloring of the canonical good subgraph $K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$ (`goodCycleSubgraph k`) for every even $k \ge 6$, establishing Claim 2's constructive half and proving Theorem 1.2 strictly under standard Lean axioms.
- **Theorem 1.2, Theorem 2.2, refutation of Theorem 1.1, and extremal characterizations** (`Papers.arxiv_2512_15978.MainTheorem`):
  - **Theorem 2.2** (`plantholt_theorem`): full biconditional Plantholt's theorem (`main.tex:320–322`) together with `isKEdgeColorable_of_card_edges_eq_sq_div_two` (`main.tex:340`), `hasRainbowFreeProperColoring_of_isGoodSubgraph`, and `corrected_theorem_even_iff_exists_isGoodSubgraph` (`main.tex:354`).
  - **Theorem 1.2**: both explicit non-asymptotic bounds and the `Asymptotics.IsBigO` statement `corrected_theorem` for every $k \ge 2$ (odd $k$, $k \in \{2, 4\}$, and even $k \ge 6$), proved strictly under standard Lean axioms.
  - Refutation of Johnston–Rombach's **Theorem 1.1** for $k = 2$ and $k = 4$ (`not_jr_theorem_two`, `not_jr_theorem_four`).
  - Full divisible-case extremal characterizations (`main.tex:369`): every $(k - 1)$-regular $(k - 1)$-edge-colorable graph is extremal for $k \in \{2, 4\}$ (`isExtremal_two_or_four_of_regular_colorable`), and for even $k \ge 6$ with $(k + 1) \mid n$, a graph $G$ is rainbow-$B_{k,2}$-free and attains $|E(G)| = \mathrm{ex}^*(n, B_{k,2})$ if and only if every connected component of $G$ is a good subgraph of $K_{k+1}$ (`isExtremal_even_ge_six_iff_components_isGoodSubgraph`).

## Formalization Notes

- **Divisibility hypothesis in the odd-$k$ exact construction (`main.tex:330`, `arXiv:2512.15978`)**: The sentence *"If $n$ is divisible by $k$, we can thus construct an $n$-vertex, rainbow-$B_{k,2}$-free graph with $\frac{k}{2}n$ edges by taking $\frac{n}{k+1}$ disjoint, $k$-edge-colored copies of $K_{k+1}$"* writes "$n$ is divisible by $k$" where divisibility by $k + 1$ is intended (matching "$\frac{n}{k+1}$ disjoint ... copies of $K_{k+1}$" in the same sentence and `main.tex:369`). Under the literal hypothesis $k \mid n$, taking $k = 3$ and $n = 6$ gives $\mathrm{ex}^*(6, B_{3,2}) < \frac{3 \cdot 6}{2} = 9$ (formalized under standard Lean axioms in `Papers.arxiv_2512_15978.odd_divisible_by_k_not_tight_counterexample`), since achieving $9$ edges forces every connected component to be isomorphic to $K_4$, contradicting $4 \nmid 6$. The repaired exact statement assuming $(k + 1) \mid n$ is proved in `Papers.arxiv_2512_15978.rainbowExtremalNumber_broomGraph_two_of_odd_of_dvd`.

## Structure

- [`Papers/arxiv_2512_15978.lean`](Papers/arxiv_2512_15978/): top-level export module.
- [`Papers/arxiv_2512_15978/Defs.lean`](Papers/arxiv_2512_15978/Defs.lean): broom graphs, edge-coloring predicates, good/bad subgraphs, and rainbow $B_{k,2}$ characterization.
- [`Papers/arxiv_2512_15978/Structural.lean`](Papers/arxiv_2512_15978/Structural.lean): $B_{2,2}$ exact result, $k \ge 3$ component dichotomy, general upper bound, and odd-$k$ tightness and uniqueness.
- [`Papers/arxiv_2512_15978/EvenClaims.lean`](Papers/arxiv_2512_15978/EvenClaims.lean): even-$k$ density analysis, Claim 1, Claim 2 non-existence ($K_3, K_5$), Construction 2.1 refutation, and Figure 3 witness.
- [`Papers/arxiv_2512_15978/GoodSubgraphColoring.lean`](Papers/arxiv_2512_15978/GoodSubgraphColoring.lean): Plantholt necessity and explicit $k$-edge-coloring of $K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$ for even $k \ge 6$.
- [`Papers/arxiv_2512_15978/MainTheorem.lean`](Papers/arxiv_2512_15978/MainTheorem.lean): Theorem 1.2, Theorem 2.2, refutation of Theorem 1.1, extremal characterizations, and the `main.tex:330` counterexample.
