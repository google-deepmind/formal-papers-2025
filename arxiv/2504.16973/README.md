# On the Turán number of the $G_{3\times 3}$ in linear hypergraphs (`arXiv:2504.16973v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
- **Author(s)**: József Solymosi
- **Copyright**: Copyright © 2025 József Solymosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16973 (`arXiv:2504.16973v3`, dated 2025-07-27); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint (`main.tex`). No endorsement by or affiliation with the original author or copyright holders is implied.

## Overview

This directory formalizes the compiled mathematical content of József Solymosi's preprint `main.tex` (lines 1–406 up to `\end{document}`; uncompiled trailing material after `\end{document}` is excluded).

- **Open conjectures**:
  - Solymosi's nine-vertex `2`-core conjecture (Conjecture 3.1 in Section 3) is represented as the explicit `Prop` predicate `SteinerTriple.NineVertexTwoCoreConjecture` imported from `PaperLib.Combinatorics.BlockDesign.TwoCoreConjecture` and passed explicitly as a hypothesis binder in conditional implications.
  - The Füredi–Ruszinkó grid-free Steiner triple system conjecture (`SteinerTriple.FurediRuszinkoGridFreeSTSConjectureAt`, `SteinerTriple.FurediRuszinkoGridFreeSTSConjecture`) and the Solymosi–Solymosi dense linear small-core conjectures (`SteinerTriple.DenseLinearAtMostNineVertexTwoCoreConjecture`, `SteinerTriple.DenseLinearNineVertexTwoCoreConjecture`) are imported as explicit `Prop` predicates from `PaperLib.Combinatorics.Design.SteinerTripleGrid`.
  - The `(6, 3)` Brown–Erdős–Sós conjecture (`TauCeti.UniformHypergraph.BrownErdosSosConjectureAt 6`, `LinearBrownErdosSosConjectureAt 6`) is imported from `PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity`.
- **Reused upstream carriers**:
  - `TauCeti.UniformHypergraph`, `PaperLib.Combinatorics.Hypergraph.Grid` (`gridHypergraph`, `prismHypergraph`, `sevenEdgeLinearTwoCore`, and the `6`-edge nine-vertex `2`-core classification), and `PaperLib.Combinatorics.Hypergraph.LinearTuran` (`linearExtremalNumber`),
  - `PaperLib.Combinatorics.BlockDesign.TwoCoreConjecture` (`SteinerTriple.HasNineVertexTwoCore`, `SteinerTriple.NineVertexTwoCoreConjecture`, `boseBlocks`, `fanoBlocks`),
  - `PaperLib.Combinatorics.Design.SteinerTripleGrid` (`IsThreeUniformGrid`, `EmbedsThreeUniformGrid`, Füredi–Ruszinkó and Solymosi–Solymosi small-core conjecture predicates),
  - `PaperLib.Combinatorics.BlockDesign.AffineLines` (`Finset.affineLines`),
  - `PaperLib.Geometry.Euclidean.ProjectiveConic` (`EuclideanGeometry.IsOnConic`, `EuclideanGeometry.pascal_theorem`),
  - `PaperLib.NumberTheory.LegendreSymbol.QuadraticDiffSum` (finite-field quadratic and quartic character sums).

## Formalization Notes

Four mathematical calculation/statement discrepancies and two minor typographic slips were observed while formalizing the compiled preprint `main.tex` (`arXiv:2504.16973v3`, lines 1–406 up to `\end{document}`). All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 2: Covering-Lemma Divisibility and Error Bound (`main.tex:141-187`, `arXiv:2504.16973v3`)

- **Source text**: Line 142 assumes a family $H \subset \binom{[N]}{2}$ with $|H| = \tfrac{1}{2}\binom{N}{2}$ and $k = \lfloor N/2 \rfloor$; lines 180–187 write
  $c(S) = |G(S)| / (N + k)^2 \ge \lceil (2kN - k^2 - k)/4 \rceil / (N + k)^2 = 1/12 - \delta_N$,
  with $\delta_N = (\lceil (2kN - k^2 - k)/4 \rceil - (2kN - k^2 - k)/4)/(N + k)^2 \le 4/(9N^2)$.
- **Diagnosis & repair**:
  1. Existence of $H$ with $2|H| = \binom{N}{2}$ requires $4 \mid N(N - 1)$ (`Papers.arxiv_2504_16973.two_mul_card_eq_choose_two_iff_four_dvd`).
  2. Writing $E_N = (2kN - k^2 - k)/4$, $\lceil E_N \rceil / (N + k)^2 = E_N / (N + k)^2 + \delta_N$ rather than $1/12 - \delta_N$, and the exact unrounded expectation ratio has a $\Theta(1/N)$ deficit below $1/12$: $1/12 - 1/(18N)$ for even $N \ge 2$ (`coveringExpectation_div_sq_even`) and $1/12 - 1/(6(3N - 1))$ for odd $N \ge 3$ (`coveringExpectation_div_sq_odd`).
  3. Minor typographic slips: line 137 writes "half of the points of $V_1$" where the probabilistic calculation in lines 131–137 selects $S \subseteq V_2$; line 144 writes "$S \subset H$" in place of "$S \subset [N]$" (line 150).
- **Witnesses & repaired bounds**:
  - Disproof witnesses (`CoveringErrata.lean`, `SubsetCovering.lean`): `Papers.arxiv_2504_16973.covering_error_counterexample_nine` (at $N = 9$, $4 \mid 9 \cdot 8$, $1/12 - 1/13 = 1/156 > 4/(9 \cdot 9^2)$), `Papers.arxiv_2504_16973.covering_lemma_error_nine_gt`, and `Papers.arxiv_2504_16973.covering_error_counterexample_hundred` (at $N = 100$, $1/12 - 207/2500 = 1/1875 > 4/(9 \cdot 100^2)$).
  - Repaired uniform bound (`SubsetCovering.lean`, `CoveringErrata.lean`): `Papers.arxiv_2504_16973.covering_lemma`, `Papers.arxiv_2504_16973.covering_lemma_exact`, `Papers.arxiv_2504_16973.sharp_coveringLowerBound`, and `Papers.arxiv_2504_16973.exists_subset_coveringCount_sharp` establish $c(S) \ge \frac{1}{12} - \frac{1}{12N}$ for all $N \ge 2$, which suffices for Theorem 1 (`Papers.arxiv_2504_16973.solymosi_main_theorem`).

### 2. Section 3: Nine-Vertex `2`-Core Containment (`main.tex:210`, `arXiv:2504.16973v3`)

- **Source text**: Line 210 states that the grid and the prism (double triangle) are subgraphs of any other `2`-core on nine vertices.
- **Diagnosis & repair**: Every `3`-uniform `2`-core on $9$ vertices has $\ge 6$ hyperedges, and every *linear* `6`-edge `3`-uniform `2`-core on $9$ vertices is isomorphic to (and hence embeds) either `gridHypergraph 3` or `prismHypergraph`. However, a linear `3`-uniform `2`-core on $9$ vertices with $7$ hyperedges need not embed either `gridHypergraph 3` or `prismHypergraph`.
- **Counterexample & repaired classification**:
  - `Papers.arxiv_2504_16973.sevenEdgeLinearTwoCore_counterexample` and `Papers.arxiv_2504_16973.exists_nine_vertex_linear_two_core_not_embeds_grid_or_prism` (`CoveringErrata.lean`, `FurtherProblems.lean`): `TauCeti.UniformHypergraph.sevenEdgeLinearTwoCore` is a `7`-edge linear `3`-uniform `2`-core on `Fin 9` into which neither `gridHypergraph 3` nor `prismHypergraph` embeds.
  - `Papers.arxiv_2504_16973.two_core_nine_vertices_repaired`, `Papers.arxiv_2504_16973.gridHypergraph_three_or_prism_embeds_of_card_edges_eq_six`, and `Papers.arxiv_2504_16973.gridHypergraph_three_or_prism_embeds_or_seven_le_card_edges`: repaired classification at $6$ edges and trichotomy (`gridHypergraph 3`, `prismHypergraph`, or $\ge 7$ edges).

### 3. Section 5 (Appendix): Evaluations of $N_{\mathrm{two}}(p)$ and $N_{\mathrm{one}}(p)$ (`main.tex:342-383`, `arXiv:2504.16973v3`)

- **Source text**: Line 344 writes $N_{\mathrm{two}}(p) = \tfrac{1}{2} \#\{(a, b) : a \neq b,\, \chi(\Delta_{a,b}) = +1\}$ and lines 359–360 evaluate $N_{\mathrm{two}}(p) = \tfrac{1}{2}\cdot\frac{(p-1)-(p-1)}{2} = 0$; lines 376–383 evaluate $N_{\mathrm{one}}(p) = [\chi(2) = +1] + [\chi(-2) = +1] \in \{0, 2\}$.
- **Diagnosis & repair**:
  1. $P = (a^2, a^4)$ and $Q = (b^2, b^4)$ depend only on $a^2$ and $b^2$, so an unordered pair $\{x_1, x_2\}$ of distinct nonzero squares yields $8$ ordered pairs $(a, b) \in \{(\pm\sqrt{x_1}, \pm\sqrt{x_2}), (\pm\sqrt{x_2}, \pm\sqrt{x_1})\}$ ($4$ when $0 \in \{x_1, x_2\}$) rather than $2$, and $a \neq b$ also includes the $p - 1$ degenerate diagonal pairs $(a, -a)$ ($a \neq 0$, where $P = Q$ and $\chi(\Delta_{a,-a}) = \chi(-4) = +1$ for $p \equiv 1 \pmod 4$). Moreover, line 360 replaces $\#\{(a, b) : a \neq b\} = p(p - 1)$ with $p - 1$, omitting a factor of $p$. Consequently $N_{\mathrm{two}}(p) = \frac{(p+1)(p-3)}{16}$ when $p \equiv 3 \pmod 4$, which is positive for $p \ge 7$.
  2. Solving $uv = \pm 2$ with $u = a - b$, $v = a + b$ determines $\{a^2, b^2\} = \{(u + v)^2 / 4, (u - v)^2 / 4\}$, which is invariant under $(u, v) \mapsto (-u, -v)$, $(u, v) \mapsto (v, u)$, and $(u, v) \mapsto (u, -v)$ (exchanging $uv = +2$ with $uv = -2$ and swapping $a^2 \leftrightarrow b^2$). Each generic orbit $\{\pm(u, v), \pm(v, u), \pm(u, -v), \pm(-v, u)\}$ of size $8$ across $uv = \pm 2$ (size $4$ when $u = \pm v$, i.e., $0 \in \{a^2, b^2\}$) yields a distinct unordered pair $\{a^2, b^2\}$ and hence a distinct tangent line, so $N_{\mathrm{one}}(p)$ grows linearly as $(p + 1 + \chi(2) + \chi(-2))/4$.
- **Counterexamples & repaired identities** (`AppendixCounterexamples.lean`, `AppendixIdentities.lean`):
  - `Papers.arxiv_2504_16973.twoPointSecantCount_zmod_seven_ne_zero` ($N_{\mathrm{two}}(7) = 2 \neq 0$, and $2 N_{\mathrm{two}}(7) = 4 \neq 12$; note $N_{\mathrm{two}}(3) = N_{\mathrm{two}}(5) = 0$ via `twoPointSecantCount_zmod_three_and_five`),
  - `Papers.arxiv_2504_16973.tangentSecantCount_zmod_three_ne_zero` ($N_{\mathrm{one}}(3) = 1 \neq 0$), `Papers.arxiv_2504_16973.tangentSecantCount_zmod_seven_ne_zero` ($N_{\mathrm{one}}(7) = 2 \neq 0$), `Papers.arxiv_2504_16973.tangentSecantCount_zmod_five_ne_two` ($N_{\mathrm{one}}(5) = 1 \neq 2$), `Papers.arxiv_2504_16973.tangentSecantCount_zmod_thirteen_ne_two` ($N_{\mathrm{one}}(13) = 3 \neq 2$).
  - Repaired identities: `Papers.arxiv_2504_16973.four_mul_tangentSecantCount` ($4 N_{\mathrm{one}}(F) = |F| + 1 + \chi(2) + \chi(-2)$), `Papers.arxiv_2504_16973.sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_three` ($16 N_{\mathrm{two}}(F) = (|F| + 1)(|F| - 3)$), and `Papers.arxiv_2504_16973.sixteen_mul_twoPointSecantCount_of_card_mod_four_eq_one`.

### 4. Section 5 (Appendix): Total Intersecting Secants $N(p)$ for $p \equiv 1 \pmod 4$ (`main.tex:385-398`, `arXiv:2504.16973v3`)

- **Source text**: Lines 393–397 assert $N(p) = (p + 1)^2/16$ for $p \equiv 3 \pmod 4$ and $N(p) = (p - 1)^2/16 + 2$ for $p \equiv 1 \pmod 4$.
- **Diagnosis & repair**: For $|F| \equiv 3 \pmod 4$, the involution $x \mapsto 2/x$ gives $\sum_{x \in F} \chi(x^4 - 4) = -1$ and $16 N(F) = (|F| + 1)^2$ holds identically (`sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_three`, confirmed at $p = 3, 7$ in `intersectingSecantCount_zmod_three_and_seven`). For $|F| \equiv 1 \pmod 4$, $16 N(F)$ involves the nontrivial character sum $2 \sum_{x \in F} \chi(x^4 - 4) + 4 \chi(2)$ (`sixteen_mul_intersectingSecantCount_of_card_mod_four_eq_one`), while the asymptotic bound $N(p) = p^2/16 + O(p)$ (`sixteen_mul_intersectingSecantCount_bounds`) required for the deterministic construction on line 193 still holds.
- **Counterexamples** (`AppendixCounterexamples.lean`):
  - `Papers.arxiv_2504_16973.intersectingSecantCount_zmod_five_ne` ($N(5) = 1 \neq 3 = (5 - 1)^2/16 + 2$),
  - `Papers.arxiv_2504_16973.intersectingSecantCount_zmod_thirtyseven_ne` ($N(37) = 85 \neq 83 = (37 - 1)^2/16 + 2$).

## Module Structure

All public declarations reside in `namespace Papers.arxiv_2504_16973` and are re-exported by `Papers/arxiv_2504_16973.lean`:

| Module | Contents & Correspondence |
| :--- | :--- |
| `ParabolaConics.lean` | Two parabolas $V_1, V_2 \subset AG(2, F)$, projective conic matrices, determinant collinearity characterization, and secant incidence (Section 2). |
| `ParabolaHypergraphs.lean` | Pascal's theorem exclusion of $G_{3\times 3}$, collinear `(2, 1)`-split linearity criterion, `secantRoots`, `parabolaHypergraph`, `parabolaTwoPointHypergraph`, and `secantPairsOnV2` (Section 2). |
| `GishbolinerShapira.lean` | Exact finite-field secant edge counts $4|E(\mathcal{H})| = q(q - \chi(-1))$, $4|H| = q(q - 4 - \chi(-1))$, the Gishboliner–Shapira `(1/16 - o(1)) n^2` lower bound (`gishboliner_shapira_tendsto`, `gishboliner_shapira_exists`, `gishboliner_shapira_linearExtremalNumber`), and witnesses on `ZMod 5` and `ZMod 7` (Sections 1 & 2). |
| `SubsetCovering.lean` | Probabilistic density ratio optimization at $p = 1/2$, double-counting over `Finset`, uniform expectation `expected_coveringCount_eq`, Johnson-graph sandwich bound (`exists_subset_coveringCount_between`), exact even/odd covering densities, and the Section 2 covering lemma (`covering_lemma`, `covering_lemma_exact`). |
| `MainBound.lean` | Selected-subset hypergraph `selectedParabolaHypergraph` on $V_1 \sqcup S$, Theorem 1 (`solymosi_main_theorem_tendsto`, `solymosi_main_theorem`, `solymosi_main_theorem_linearExtremalNumber`) giving `(1/12 - o(1)) n^2` edges, and a `10`-vertex witness on `ZMod 7`. |
| `FurtherProblems.lean` | Nine-vertex `2`-core structural trichotomy, bridges to `SteinerTriple.NineVertexTwoCoreConjecture`, `FurediRuszinkoGridFreeSTSConjecture`, `DenseLinearNineVertexTwoCoreConjecture`, `BrownErdosSosConjectureAt 6`, and Bose/Fano finite witnesses (Sections 1 & 3). |
| `CoveringErrata.lean` | Divisibility condition `4 ∣ N(N - 1)`, covering error counterexamples at `N = 9` and `N = 100`, sharp `1/12 - 1/(12 N)` covering bounds, and the `7`-edge nine-vertex `2`-core counterexample (`sevenEdgeLinearTwoCore_counterexample`). |
| `AppendixSecants.lean` | Affine line equivalence with `Finset.affineLines F (F × F)`, square-abscissa parabola `S = {(a^2, a^4)}`, and bijections for `N_two`, `N_one`, and `N` (Section 5, Appendix). |
| `AppendixIdentities.lean` | Square-abscissa count `2 * |S| = |F| + 1`, off-diagonal character sum `-(|F| - 1)`, repaired tangent formula `4 N_one = |F| + 1 + χ(2) + χ(-2)`, and repaired exact and asymptotic identities for `16 N` and `16 N_two` (Section 2 line 193 & Section 5, Appendix). |
| `AppendixCounterexamples.lean` | Concrete finite-field counterexamples and verifications on `ZMod p` for `p ∈ {3, 5, 7, 13, 37}` (Section 5, Appendix). |
