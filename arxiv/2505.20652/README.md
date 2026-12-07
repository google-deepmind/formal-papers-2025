# On the Set-Coloring Ramsey Numbers of Graphs (`arXiv:2505.20652v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mengya He and Yaping Mao, *On the set-coloring Ramsey numbers of graphs* (`arXiv:2505.20652v1`).

## Formalization Notes

All citations below refer to compiled statements in `main.tex` (`arXiv:2505.20652v1`).

### 1. Upper Bound for Path Set-Coloring Ramsey Numbers (Section 2.1, lines 272–277, proof lines 278–289)

- **Source statement (`arXiv:2505.20652v1`, lines 272–277)**: For positive integers $r > s$ and $n_1, \ldots, n_r \ge 2$,
  $$\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le \sum_{i=1}^r \frac{n_i - 2}{2s} + \frac{1}{2}.$$
- **Note**: In the proof (lines 278–289), substituting $\mathrm{ex}(N, P_{n_i}) = \frac{1}{2}(n_i - 2)N - \frac{1}{2}p_i(n_i - 1 - p_i)$ into $\sum_{i=1}^r \mathrm{ex}(N, P_{n_i}) < s\binom{N}{2} = \frac{1}{2}s N(N-1)$ omits a factor of $2$ on the right-hand side, producing $s N^2 - (\sum_{i=1}^r (n_i - 2) + s)N + \sum_{i=1}^r p_i(n_i - 1 - p_i) > 0$ instead of $s N^2 - (2\sum_{i=1}^r (n_i - 2) + s)N + 2\sum_{i=1}^r p_i(n_i - 1 - p_i) > 0$. In addition, when $n_1 = \cdots = n_r = 2$, the right-hand side evaluates to $1/2$ whereas $\mathrm{R}_{r,s}(P_2, \ldots, P_2) = 2$.
- **Lean counterexample**: `Papers.arxiv_2505_20652.not_cor_ps_literal` in [`PathExtremal.lean`](Papers/arxiv_2505_20652/PathExtremal.lean) proves that for $(r, s) = (3, 2)$ and $(n_1, n_2, n_3) = (3, 4, 4)$, all standing hypotheses hold while $\mathrm{R}_{3,2}(P_3, P_4, P_4) = 4 > 7/4 = \sum_{i=1}^3 (n_i - 2)/(2s) + 1/2$.
- **Formalized statement**: `Papers.arxiv_2505_20652.setRamseyNumber_pathGraph_le_repaired` and `Papers.arxiv_2505_20652.setRamseyNumber_pathGraph_le_repaired_real` in [`PathExtremal.lean`](Papers/arxiv_2505_20652/PathExtremal.lean) prove the sharp bound
  $$\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le \left\lfloor \sum_{i=1}^r \frac{n_i - 2}{s} \right\rfloor + 2 \le \sum_{i=1}^r \frac{n_i - 2}{s} + 2,$$
  with tightness witnessed by `diagSetRamseyNumber_pathGraph_two` ($\mathrm{R}_{r,s}(P_2) = 2$) and `diagSetRamseyNumber_pathGraph_three_three_two` ($\mathrm{R}_{3,2}(P_3) = 3 = \lfloor 3/2 \rfloor + 2$).

### 2. Diagonal Path Set-Coloring Ramsey Number for Even $n$ (Section 2.1, lines 342–347, proof lines 348–350)

- **Source statement (`arXiv:2505.20652v1`, lines 342–347)**: If $s \mid r$ and $n \ge 2$ is even, then
  $$\mathrm{R}_{r,s}(P_n) = \frac{r(n - 2)}{2s}.$$
- **Note**: The proof (lines 348–350) combines the matching-decomposition lower bound $\mathrm{R}_{r,s}(P_n) \ge \lfloor (n - 1)/2 \rfloor (r / s) + 1 = r(n - 2)/(2s) + 1$ (where the $+1$ from `\label{th-PL}` was also dropped) with the upper bound from `\label{cor-PS}`.
- **Lean counterexample**: `Papers.arxiv_2505_20652.not_cor_pn_even_literal` in [`PathExtremal.lean`](Papers/arxiv_2505_20652/PathExtremal.lean) proves that at $(r, s, n) = (4, 2, 4)$, all standing hypotheses hold while $\mathrm{R}_{4,2}(P_4) \ge 3 \ne 2 = 4(4 - 2)/(2 \cdot 2)$.
- **Formalized statement**: `Papers.arxiv_2505_20652.diagSetRamseyNumber_pathGraph_even_bounds` in [`PathExtremal.lean`](Papers/arxiv_2505_20652/PathExtremal.lean) establishes the two-sided sandwich
  $$\frac{r(n - 2)}{2s} + 1 \le \mathrm{R}_{r,s}(P_n) \le \frac{r(n - 2)}{s} + 2.$$

### 3. Omitted Large-$N$ Threshold in the Local Lemma Lower Bound (Section 3, Theorem 3.5, lines 541–613)

- **Source statement (`arXiv:2505.20652v1`, lines 541–547)**: For any connected graph $G$ with $n \ge 4$ vertices and $m$ edges satisfying $\binom{n-1}{2} \le m \le \binom{n}{2}$, any integers $r > s \ge 1$, and any positive reals $c_1, c_2, c_3$ with $c_1 \le (r - s)/r$ and $c_3 - c_1 c_2 + 3n < 0$,
  $$\mathrm{R}_{r,s}(G) \ge \left(\frac{m - 1}{c_2 s r \ln((m - 1)/c_2)}\right)^{sr}.$$
- **Note**: The proof (line 602) invokes a threshold $N > N_1$ (sufficiently large so that $(N e n)^n \le N^{3n}$, $p \le 1 - s/r$, and $s N^{c_3 - c_1 c_2 + 3n} < c_3 \ln N$), which is omitted from the theorem statement. Without a lower bound on $N$, fixing $G, r, s$ and taking $c_2$ sufficiently close to $m - 1$ from below while keeping $c_3 - c_1 c_2 + 3n < 0$ makes the right-hand side arbitrarily large.
- **Lean counterexample**: `Papers.arxiv_2505_20652.exists_counterexample_lll_unconditional_bound` in [`LowerBounds.lean`](Papers/arxiv_2505_20652/LowerBounds.lean) exhibits explicit parameters on $G = K_{14}$ ($n = 14$, $m = 91$, $r = 2$, $s = 1$) satisfying all stated hypotheses of `\label{L1}` for which the right-hand side strictly exceeds $\mathrm{R}_{2,1}(K_{14}) \le \binom{26}{13}$.
- **Amended theorems**: `Papers.arxiv_2505_20652.lt_diagSetRamseyNumber_of_lll`, `Papers.arxiv_2505_20652.exists_threshold_lll`, `Papers.arxiv_2505_20652.diagSetRamseyNumber_ge_of_lll_threshold`, and the joint non-vacuity witness `Papers.arxiv_2505_20652.exists_witness_lll_threshold` (on $G = K_{200}$) in [`LowerBounds.lean`](Papers/arxiv_2505_20652/LowerBounds.lean) formalize the finite Local Lemma bound and the intended asymptotic threshold bound with all conditions explicit.

## Source & Attribution

- **Title**: *On the set-coloring Ramsey numbers of graphs*
- **Author(s)**: Mengya He, Yaping Mao
- **Copyright**: Copyright © 2025 Mengya He, Yaping Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20652 (`arXiv:2505.20652v1`, formalized from `arXiv:2505.20652v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2505_20652`.
- **Canonical carriers**: Built directly on `SimpleGraph`, `SimpleGraph.Copy`, `SimpleGraph.Free`, `SimpleGraph.extremalNumber`, `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsKFactorization`, and `ProbabilityTheory.IsEventDependencyDigraph`.
- **Formalization notes**: Three statements in `arXiv:2505.20652v1` (`\label{cor-PS}`, and `\label{L1}`) require slight corrections; for each, both a Lean counterexample to the literal statement and the sharp amended theorem are formalized and documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Main Contents |
| --- | --- | --- |
| [`Papers/arxiv_2505_20652.lean`](Papers/arxiv_2505_20652/) | All | Umbrella export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2505_20652/Defs.lean) | Sections 1 & 3 | `ColorPalette`, `SetEdgeColoring`, `colorGraph`, `setRamseyNumber`, `diagSetRamseyNumber`, `cliqueSetRamseyNumber`, `atMostColorsRamseyNumber`, `avoidingRamseyNumber`, and monotonicity inequalities |
| [`Factorization.lean`](Papers/arxiv_2505_20652/Factorization.lean) | Section 2 | Complete-graph decompositions into $2n-1$ perfect matchings ($K_{2n}$, `\label{KM}(i)`), $n$ Hamiltonian cycles ($K_{2n+1}$, `\label{KM}(ii)`), and $2n+1$ near-perfect matchings ($K_{2n+1}$) |
| [`Paths.lean`](Papers/arxiv_2505_20652/Paths.lean) | Section 2.1 | Path-splicing color-forcing lemma, exact identities $\mathrm{R}_{3,2}(P_3, P_n, P_n) = \mathrm{R}_{3,2}(K_3, P_n, P_n) = n$, and Turán extremal upper bound |
| [`PathTuranBase.lean`](Papers/arxiv_2505_20652/PathTuranBase.lean) | Section 2.1 | Construction lower bound, degree-peeling, longest-path crossover, and Chvátal Hamiltonicity criterion for $\mathrm{ex}(n, P_k)$ |
| [`PathTuranArith.lean`](Papers/arxiv_2505_20652/PathTuranArith.lean) | Section 2.1 | Quadratic degree-sum inequalities for the Chvátal and longest-cycle cases of $\mathrm{ex}(n, P_k)$ |
| [`PathTuranCycles.lean`](Papers/arxiv_2505_20652/PathTuranCycles.lean) | Section 2.1 | Opaque-vertex-type Chvátal Hamiltonicity, Hamiltonian paths, and longest-cycle independent successor helpers |
| [`PathTuranLongCycle.lean`](Papers/arxiv_2505_20652/PathTuranLongCycle.lean) | Section 2.1 | Longest-cycle path-endpoint disjointness and residual-core Turán bound for $\mathrm{ex}(n, P_k)$ |
| [`PathTuran.lean`](Papers/arxiv_2505_20652/PathTuran.lean) | Section 2.1 | Complete proof of the Faudree–Schelp / Kopylov path Turán formula $\mathrm{ex}(n, P_k) = \frac{1}{2}(k-2)n - \frac{1}{2}p(k-1-p)$ |
| [`PathExtremal.lean`](Papers/arxiv_2505_20652/PathExtremal.lean) | Section 2.1 | Disjoint $s$-color block palettes, matching-decomposition lower bound for paths, counterexamples and amended bounds for `\label{cor-PS}` and `\label{cor:A-Pn-Pn}`, and tightness witnesses |
| [`Stars.lean`](Papers/arxiv_2505_20652/Stars.lean) | Section 2.2 | Two-sided star bounds, equitable $s$-subset families, sharpness witness $\mathrm{R}_{3,2}(K_{1,3}, K_{1,3}, K_{1,3}) = 5$, and exact evaluation $\mathrm{R}_{3,2}(K_{1,2}, K_{1,n}, K_{1,n}) = n + 1$ |
| [`LowerBounds.lean`](Papers/arxiv_2505_20652/LowerBounds.lean) | Sections 1 & 3 | Clique first-moment lower bound (`\cite{Le22}`), Lovász Local Lemma, threshold counterexample and amended threshold theorem for `\label{L1}`, and multicolor lower bound |
