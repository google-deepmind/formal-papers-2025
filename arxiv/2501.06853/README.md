# Relative Turán Densities of Ordered Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Christian Reiher, Vojtěch Rödl, Marcelo Sales, and Mathias Schacht**,
*"Relative Turán densities of ordered graphs"*, `arXiv:2501.06853v1` (2025).

## Source & Attribution

- **Title**: *Relative Tur\'an densities of ordered graphs*
- **Author(s)**: Christian Reiher, Vojtěch Rödl, Marcelo Sales, Mathias Schacht
- **Copyright**: Copyright © 2025 Christian Reiher, Vojtěch Rödl, Marcelo Sales, Mathias Schacht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06853 (`arXiv:2501.06853v1`, `arXiv:2501.06853v1`, submitted 2025-01-12); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, theorems, and proved remarks of
`arXiv:2501.06853v1` are formalized in `namespace Papers.arxiv_2501_06853` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
unproved conjecture hypotheses:

- **Relative Turán density and general bounds (Section 1)**:
  - Unordered permutation-averaging relative Turán property (`\eqref{eq:1654}`) and sharpness on
    complete graphs.
  - Definition of the relative Turán density $\rho(F)$ (`orderedRelativeTuranDensity`) and attainment of the maximum on $[0, 1]$ for every ordered graph with at
    least one edge (`isGreatest_orderedRelativeTuranDensity`).
  - Upper bound $\rho(F) \le \vec{\pi}(F)$ (`\eqref{eq:ub}`) and equality $\rho(K_r) =
    \vec{\pi}(K_r) = \frac{r - 2}{r - 1}$ on ordered cliques ($r \ge 2$), building on the
    Pach–Tardos interval-chromatic formula (`PaperLib.Combinatorics.OrderedGraph.TuranDensity`).
  - Monotone-path lower bound $\rho(F) \ge \frac{\ell(F) - 1}{2\ell(F)}$ (`\eqref{eq:lb}`) proved
    by averaging ordered layer subgraphs $G_\varphi$ over maps $\varphi : V(G) \to [\ell(F)]$.
- **Invariance under ordered blow-ups (Section 2)**:
  - Ordered blow-up $F(t)$ (`orderedBlowup`) on lexicographic products $W \times_{\mathrm{lex}}
    \mathrm{Fin}\,t$.
  - Full proof of $\rho(F(t)) = \rho(F)$ for all finite ordered graphs $F$ and integers $t \ge 1$
    (`orderedRelativeTuranDensity_orderedBlowup`) via transversal edge
    double-counting, crossing-copy counting, and Erdős's complete multipartite uniform hypergraph
    extremal bound.
- **Exact relative Turán density of ascending paths (Section 3)**:
  - Standard simplex potential $h_d(\alpha) = (d + 2)(1 - \|\alpha\|^2) + k \sum_{r=1}^d \frac{1}{r}$
    and the midpoint quadratic recursion inequality (`pathPotential_midpoint_ineq`).
  - Probabilistic existence (via finite Hoeffding concentration and edge-count adjustment) of the
    quasirandom bipartite graphs $B_\varepsilon(n, d)$, recursive construction of the
    Arman–Rödl–Sales host graphs $G_\varepsilon(n, d)$ with exact edge count
    $e(G_\varepsilon(n, d)) = \frac{d n^2}{2^{d+1}}$ (`\eqref{eq:2345}`), and the partition
    forward-edge bound (`arsGraph_forwardPartitionEdgeCount_le`).
  - Existence of $\varepsilon$-extremal $P_k$-free hosts (`exists_arsGraph_orderedFree_pathGraph_le`)
    and the main theorem $\rho(P_k) = \frac{k - 1}{2k}$ for all $k \ge 2$
    (`orderedRelativeTuranDensity_pathGraph`).
- **Concluding remarks (Section 4)**:
  - Ordered cycle lower bound $\rho(C_\ell) \ge \frac{\ell - 2}{2\ell - 2}$ ($\ell \ge 3$), path
    ratio $\rho(P_k) = \frac{1}{2}\vec{\pi}(P_k)$, ordered uniform hypergraph relative Turán
    density, and the Erdős–Hajnal–Szemerédi ($r \ge 2$) and Arman–Rödl–Sales ($\rho(P_2^{(4)}) \ge
    \frac{3}{8}$) lower bounds on the ascending $r$-uniform path $P_2^{(r)}$ of length $2$.
    (Problems 4.1–4.4 in Section 4 are open research problems posed by the authors.)

## Module Map

- [`Papers/arxiv_2501_06853.lean`](Papers/arxiv_2501_06853/) — top-level umbrella module
- [`Papers/arxiv_2501_06853/Defs.lean`](Papers/arxiv_2501_06853/Defs.lean) — Section 1 definitions, unordered averaging
  bound, upper/lower bounds for $\rho(F)$, ordered clique equality, and ordered blow-up $F(t)$
- [`Papers/arxiv_2501_06853/Blowups.lean`](Papers/arxiv_2501_06853/Blowups.lean) — Section 2 proof of blow-up invariance
  $\rho(F(t)) = \rho(F)$
- [`Papers/arxiv_2501_06853/SimplexInequality.lean`](Papers/arxiv_2501_06853/SimplexInequality.lean) — Section 3 simplex
  potential $h_d(\alpha)$, midpoint recursion inequality, and harmonic-sum bounds
- [`Papers/arxiv_2501_06853/QuasirandomBipartite.lean`](Papers/arxiv_2501_06853/QuasirandomBipartite.lean) — quasirandom
  bipartite graphs $B_\varepsilon(n, d)$ and probabilistic existence
- [`Papers/arxiv_2501_06853/QuasirandomHost.lean`](Papers/arxiv_2501_06853/QuasirandomHost.lean) — recursive host graphs
  $G_\varepsilon(n, d)$, edge count, and partition forward-edge bound
- [`Papers/arxiv_2501_06853/Main.lean`](Papers/arxiv_2501_06853/Main.lean) — $\varepsilon$-extremal $P_k$-free host lemma,
  main theorem $\rho(P_k) = \frac{k - 1}{2k}$, Section 4 bounds, and non-vacuity checks
- `## Formalization Notes` — formalization notes log (`None.`)
