# Vulnerability Measures and Zagreb Indices of Graphs (`arXiv:2505.24707v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanju Vaidya and Cheng Chang (Jeff Chang), *"Vulnerability Measures and
Zagreb Indices of Graphs"* (`arXiv:2505.24707v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Source**: Sanju Vaidya and Cheng Chang, *"Vulnerability Measures and Zagreb Indices of Graphs"*, `arXiv:2505.24707v1` (`VulnerabilityMeasures.tex`).

### Note

#### 1. Monotonicity Interval in Theorem 2.5 (Gutman's Tree Distance-Invariant Bound)

- **Compiled location**: `VulnerabilityMeasures.tex`, lines 159–163 (Section 2, Theorem 2.5, citing Gutman, *Indian J. Chem. Sect. A* **36**(2) (1997), 128–132).
- **Source statement**: For a connected acyclic graph $G$ on $n$ vertices with diameter $d$ and $\phi(G) = \sum_{u < v} f(d(u, v))$, Theorem 2.5 states that if $f(x)$ monotonically decreases for $x \in [1, d]$, then $\phi(G) \ge \phi(P_n)$, where $P_n$ is the path on $n$ vertices.
- **Note**: In $P_n$, pairwise vertex distances range from $1$ up to $\mathrm{diam}(P_n) = n - 1$, whereas $d = \mathrm{diam}(G)$ can be strictly smaller than $n - 1$ (for instance, $d = 2$ on stars $S_n$ with $n \ge 4$). When $d < n - 1$, assuming $f$ is monotonically decreasing only on $[1, d]$ leaves $f(k)$ unconstrained for $d < k \le n - 1$, allowing $\phi(P_n)$ to exceed $\phi(G)$.
- **Counterexample**: Let $n = 4$, let $G = S_4$ (`SimpleGraph.starGraph (0 : Fin 4)`), which is connected and acyclic with diameter $d = 2$, and let $f(x) = (x - 2)^2$, which strictly decreases on $[1, d] = [1, 2]$ ($f(1) = 1 > 0 = f(2)$, while $f(3) = 1$). Then
  \[
    \phi(S_4) = 3 f(1) + 3 f(2) = 3 < 4 = 3 f(1) + 2 f(2) + f(3) = \phi(P_4).
  \]
  This counterexample is formalized in `Papers.arxiv_2505_24707.gutman_interval_diam_counterexample` (`Papers/arxiv_2505_24707/ClosenessBounds.lean`).
- **Formalization**: Replacing the monotonicity domain $[1, d]$ with $[1, n - 1]$ (or $1 \le a \le b \le n - 1$ on integer distances, matching the diameter of $P_n$ in Gutman's 1997 theorem) makes $\phi(G) \ge \phi(P_n)$ hold for every connected acyclic graph $G$ on $n$ vertices. This amended theorem is proved under standard Lean axioms in `SimpleGraph.IsTree.distInvariant_ge_pathGraph` (`PaperLib/Combinatorics/TopologicalIndex/Closeness.lean`) and `Papers.arxiv_2505_24707.gutman_tree_distInvariant_ge_pathGraph` (`Papers/arxiv_2505_24707/ClosenessBounds.lean`). Downstream results in `arXiv:2505.24707v1` are unaffected because Theorem 3.1 applies Theorem 2.5 solely to $f(x) = \alpha^x$ with $0 < \alpha < 1$, which strictly decreases on all of $\mathbb{R}$.

## Source & Attribution

- **Title**: *Vulnerability Measures and Zagreb Indices of Graphs*
- **Author(s)**: Sanju Vaidya, Cheng Chang
- **Copyright**: Copyright © 2025 Sanju Vaidya, Cheng Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24707 (`arXiv:2505.24707v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, theorems, corollaries, examples, and equality characterizations in
`VulnerabilityMeasures.tex` (`arXiv:2505.24707v1`) are formalized on
`Mathlib`'s `SimpleGraph` carrier under standard Lean axioms:

- **Shared `PaperLib` prerequisites** (proved under standard Lean axioms):
  - `PaperLib.Combinatorics.TopologicalIndex.Closeness`: Dangalchev's closeness $C(G)$ and
    generalized closeness $GC_\alpha(G)$ (`SimpleGraph.closeness`, `SimpleGraph.genCloseness`,
    `SimpleGraph.vertexCloseness`, `SimpleGraph.vertexGenCloseness`), pairwise distance invariants
    $\phi_f(G)$ (`SimpleGraph.distInvariant`), closed forms on complete graphs and `pathGraph n`,
    and Gutman's tree distance-invariant lower bound (`SimpleGraph.IsTree.distInvariant_ge_pathGraph`
    for $f$ non-increasing on $[1, n - 1]$; see `## Formalization Notes` for the $[1, d]$ interval repair).
  - `PaperLib.Combinatorics.TopologicalIndex.WienerPolarity`: distance-$k$ vertex-pair counts
    $d(G, k)$ (`SimpleGraph.distPairCount`), Wiener polarity index $W_P(G) = d(G, 3)$
    (`SimpleGraph.wienerPolarityIndex`), the Gutman–Das identity $d(G, 2) = \tfrac{1}{2} M_1(G) - m$
    for triangle- and quadrangle-free graphs, and the Liu–Liu bound
    $W_P(G) \le M_2(G) - M_1(G) + m$ with equality for connected graphs if and only if $G$ is a
    tree or has girth $g(G) \ge 7$.
  - `PaperLib.Combinatorics.SimpleGraph.MooreDiamTwo`: Moore graphs of diameter $2$
    (`SimpleGraph.IsMooreGraphDiamTwo`, with `cycleGraph 5` and `petersenGraph` witnesses) and
    Yamaguchi's bound $M_1(G) \le n(n + 1 - r)$ for connected triangle- and quadrangle-free graphs
    with equality if and only if $G$ is a Moore graph of diameter $2$ or isomorphic to $C_6$.
- **Paper modules (`namespace Papers.arxiv_2505_24707`, exported by `Papers/arxiv_2505_24707.lean`)**:
  - `Papers/arxiv_2505_24707/ClosenessBounds.lean`: counterexample and `[1, n - 1]` repair for
    Section 2's statement of Gutman's tree theorem (`gutman_interval_diam_counterexample`,
    `gutman_tree_distInvariant_ge_pathGraph`); sharp path and complete-graph bounds on $GC(G)$ and
    $C(G)$ (`genCloseness_bounds`, `closeness_bounds`); and sharp $(n, m, d)$ bounds attained by all
    connected graphs of diameter $d \le 2$ (`genCloseness_diam_bounds`, `closeness_diam_bounds`,
    `genCloseness_eq_of_diam_le_two`, `closeness_eq_of_diam_le_two`).
  - `Papers/arxiv_2505_24707/ZagrebBounds.lean`: first-Zagreb bounds on $GC(G)$ and $C(G)$ for
    connected triangle- and quadrangle-free graphs attained when $d \le 3$
    (`genCloseness_bounds_of_triangle_quadrangle_free`,
    `closeness_bounds_of_triangle_quadrangle_free`); the radius upper bound
    $C(G) \le \frac{n(2n - r) + 4m}{8}$ attained by Moore graphs of diameter $2$ and $C_6$
    (`closeness_le_of_triangle_quadrangle_free_radius`, `closeness_eq_radius_bound_iff`); and first-
    and second-Zagreb bounds for trees and connected graphs of girth $g(G) \ge 7$ attained when
    $d \le 4$ (`genCloseness_bounds_of_isTree_or_girth_ge_seven`,
    `closeness_bounds_of_isTree_or_girth_ge_seven`).
  - `Papers/arxiv_2505_24707/BranchedStarTrees.lean`: construction of the Furtula–Gutman–Ediz
    branched-star trees $T(r_1, \dots, r_D)$ and family $T(n, D)$ (`branchedStarTree`,
    `InBranchedStarFamily`, `branchedStarFamily`), isomorphism to `starGraph` at $r = 0$, and exact
    tree, degree, diameter ($3$ and $4$), and reduced second Zagreb index
    $RM_2(G) = (D - 1)(n - D - 1)$ formulas.
  - `Papers/arxiv_2505_24707/TreeCloseness.lean`: closed-form formulas for $GC(G)$ and $C(G)$ on
    trees $G \in T(n, D)$ with $n > D + 1$ in both the bistar regime $r_2 = \dots = r_D = 0$ and the
    diameter-$4$ regime $r_1, r_2 > 0$, together with explicit verification of the two 10-vertex
    example trees in Figures 1 and 2 ($C = 93/4 = 23.25$ and $C = 87/4 = 21.75$).
