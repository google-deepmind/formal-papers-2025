# Closed Walks of Low Dimension and Twisted Moments on Self-Loop Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`, submitted `2025-09-21`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorem axioms or unproved hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies and standing-hypothesis conventions encountered when
formalizing `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`, submitted
`2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On Self-Loop Graphs* by Johnny Lim)
in Lean 4. Every discrepancy below is accompanied by a machine-checked counterexample witness in
`namespace Papers.arxiv_2509_17035` and an amended theorem proved under standard Lean axioms.

---

### 1. Wheel Graph Order Threshold $n \ge 5$ in Example 2.10

- **Source location**: `v9-FINAL_21Sept_.tex`, Example 2.10, lines 547–563 (`arXiv:2509.17035`).
- **Source statement**: For a wheel graph $W_n$ of order $n$ with center vertex $w_0$, Example 2.10
  states that $W_n$ has $n - 1$ triangles and
  $$w_3^{\mathrm{cl}}((W_n)_S) = \begin{cases} 10\sigma + 9(n - 2), & w_0 \in S, \\ 10\sigma + 6(n - 1), & w_0 \notin S, \end{cases}$$
  without stating $n \ge 5$ (whereas wheels exist for $n \ge 4$, with rim $C_{n-1}$).
- **Discrepancy at $n = 4$**: When $n = 4$, the rim is $C_3$, which itself forms an additional
  triangle not incident to the hub $w_0$; indeed $W_4 \cong K_4$ has $4 \ne 3$ triangles, so for
  $\sigma = 1$ (either $S = \{w_0\}$ or $S = \{w_1\}$) every vertex has degree $3$ and
  $w_3^{\mathrm{cl}}((W_4)_S) = 3 \cdot 3 + 6 \cdot 4 + 1 = 34$, whereas both stated formulas
  evaluate to $28$.
- **Lean counterexample & amended theorems** (`Papers/arxiv-2509.17035/ClosedThreeWalks.lean`):
  - Discrepancy witness at $n = 4$ (`wheelGraph 3` on `Option (Fin 3)`):
    `Papers.arxiv_2509_17035.wheelGraph_three_discrepancy_witness` and
    `Papers.arxiv_2509_17035.triangleCount_wheelGraph_three`.
  - Amended formulas for $n \ge 5$ (`wheelGraph m` with $4 \le m$, order $n = m + 1 \ge 5$):
    `Papers.arxiv_2509_17035.triangleCount_wheelGraph`,
    `Papers.arxiv_2509_17035.selfLoopClosedWalkCount_wheelGraph_three_of_mem`, and
    `Papers.arxiv_2509_17035.selfLoopClosedWalkCount_wheelGraph_three_of_notMem`.

---

### 2. Triangle Count Direction in Example 2.11

- **Source location**: `v9-FINAL_21Sept_.tex`, Example 2.11, lines 565–571 (`arXiv:2509.17035`).
- **Source statement**: For a graph $G$ of order $2n$ and size $m = n^2 + 1$, Example 2.11 cites
  Harary (1969, p. 19) to write that "such $G$ contains $n$ triangles" and concludes the upper bound
  $w_3^{\mathrm{cl}}(G_S) \le 6(n^2 + n + 1) + \sigma$.
- **Note**: Rademacher's theorem (the result cited in Harary, p. 19) guarantees *at least*
  $n$ triangles ($n_\triangle(G) \ge n$), which is a lower bound rather than an upper bound or
  exact equality. At $n = 3$ (order $2n = 6$, size $m = 10$), taking $K_5$ minus one edge on five
  vertices together with a pendant edge to the sixth vertex produces a connected simple graph with
  $n_\triangle(G) = 7 > 3$. With $S = V(G)$ ($\sigma = 6$),
  $w_3^{\mathrm{cl}}(G_S) = 3 \cdot 20 + 6 \cdot 7 + 6 = 108 > 84 = 6(3^2 + 3 + 1) + 6$.
- **Lean counterexample & amended theorems** (`Papers/arxiv-2509.17035/ClosedThreeWalks.lean`):
  - Connected `Fin 6` counterexample witness:
    `Papers.arxiv_2509_17035.exists_counterexample_ex2_11_fin_six`.
  - Unconditional Rademacher lower bound $w_3^{\mathrm{cl}}(G_S) \ge 3\sum_{v\in S} d_G(v) + 6n + \sigma$:
    `Papers.arxiv_2509_17035.selfLoopClosedWalkCount_three_ge_of_rademacher`.
  - Repaired upper bound $w_3^{\mathrm{cl}}(G_S) \le 6(n^2 + n + 1) + \sigma$ under the explicit
    hypothesis $n_\triangle(G) \le n$:
    `Papers.arxiv_2509_17035.selfLoopClosedWalkCount_three_le_of_triangleCount_le`.

---

### 3. Upper Eigenvalue Cutoff in Proposition 3.3 (Eq. (3.5))

- **Source location**: `v9-FINAL_21Sept_.tex`, Proposition 3.3 (Eq. (3.5)), lines 1223–1231 and
  proof line 1244 (`arXiv:2509.17035`).
- **Source statement**: Proposition 3.3 assumes only that $j \in \mathbb{N}$ satisfies
  $\lambda_1(G_S) \ge \lambda_2(G_S) \ge \cdots \ge \lambda_j(G_S) \ge \sigma / n$, whereas line
  1244 of the proof additionally uses $\sigma / n > \lambda_{j+1}(G_S) \ge \cdots \ge \lambda_n(G_S)$
  (and implicitly $j \le n$) when splitting $|\lambda_i - \sigma / n|$.
- **Note**: If $j$ is chosen strictly smaller than the number of eigenvalues exceeding
  $\sigma / n$, positive terms $\lambda_i - \sigma / n > 0$ with $i > j$ are flipped in sign. On the
  connected graph $G = C_6$ with $S = \emptyset$ ($\sigma = 0$), the ordered spectrum is
  $(2, 1, 1, -1, -1, -2)$, so $j = 1$ satisfies $\lambda_1 = 2 \ge 0 = \sigma / n$, yet
  $\mathcal{M}_3(C_6) = 20$ while the right-hand side of Eq. (3.5) at $j = 1$ equals
  $2 \cdot 2^3 = 16$.
- **Lean counterexample & amended theorems** (`Papers/arxiv-2509.17035/TwistedMoments.lean`):
  - Connected `cycleGraph 6` counterexample witness:
    `Papers.arxiv_2509_17035.exists_counterexample_M3eq_cycleGraph_six`.
  - Amended formula with explicit $j \le n$ and $\lambda_i \le \sigma / n$ for $i > j$ (`j ≤ i` in
    $0$-indexed `Fin n`), plus an unconditional canonical-cutoff specialization:
    `Papers.arxiv_2509_17035.selfLoopTwistedMoment_three` and
    `Papers.arxiv_2509_17035.selfLoopTwistedMoment_three_cutoff`.

---

### 4. Negative Exponent $p < 0$ When $\lambda_i = \sigma / n$ in Theorem 3.4

- **Source location**: `v9-FINAL_21Sept_.tex`, Theorem 3.4, lines 1282–1309 (`arXiv:2509.17035`).
- **Source statement**: For a connected self-loop graph $G_S$ with $|S| = \sigma \ge 1$ and real
  numbers $p \le q$, Theorem 3.4 states $\mathcal{M}_q(G_S)^2 \le \mathcal{M}_{2q-2p}(G_S)\mathcal{M}_{2p}(G_S)$.
- **Note**: When $p < 0$ and at least one eigenvalue satisfies $\lambda_i(G_S) = \sigma / n$,
  the factor $\mathcal{M}_{2p}(G_S) = \sum_{i=1}^n |\lambda_i - \sigma/n|^{2p}$ contains $0^{2p}$
  with negative exponent $2p < 0$, which is undefined in standard real analysis. Moreover, under the
  convention $0^r = 0$ for $r \ne 0$ and $0^0 = 1$ used in line 1308 of the proof, taking the
  connected graph $P_3$ with $S = V(P_3)$ ($\sigma = 3 \ge 1$, spectrum
  $(\sqrt{2}+1, 1, 1-\sqrt{2})$, so $\lambda_2 = 1 = \sigma / 3$) and $p = -1 \le 0 = q$ gives
  $\mathcal{M}_0(G_S)^2 = 3^2 = 9$ while $\mathcal{M}_2(G_S)\mathcal{M}_{-2}(G_S) = 4 \cdot 1 = 4 < 9$.
  Every downstream application of Theorem 3.4 in Section 3 uses $0 \le p \le q$.
- **Lean counterexample & amended theorems** (`Papers/arxiv-2509.17035/TwistedMomentInequalities.lean`):
  - Connected `pathGraph 3` counterexample witness:
    `Papers.arxiv_2509_17035.exists_counterexample_mainInq_pathGraph_three`.
  - Amended inequalities for $0 \le p \le q$ (holding for all finite self-loop graphs without
    needing $\sigma \ge 1$ or connectivity) and for arbitrary $p, q \in \mathbb{R}$ when
    $\lambda_i(G_S) \ne \sigma / n$ for all $i$:
    `Papers.arxiv_2509_17035.selfLoopTwistedMoment_sq_le_mul_of_nonneg` and
    `Papers.arxiv_2509_17035.selfLoopTwistedMoment_sq_le_mul_of_ne`.

## Source & Attribution

- **Title**: *Closed Walks Of Low Dimension And Twisted Moments On Self-Loop Graphs*
- **Author(s)**: Johnny Lim
- **Copyright**: Copyright © 2025 Johnny Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17035 (`arXiv:2509.17035v1`, `v9-FINAL_21Sept_.tex`, submitted `2025-09-21`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, proposition, corollary, definition, remark identity, and concrete graph-family
example in `v9-FINAL_21Sept_.tex` is formalized inside `namespace Papers.arxiv_2509_17035` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited background
results used in the paper — including walk counting via adjacency matrix powers, Mantel's bound for
triangle-free graphs, Rademacher's triangle inequality on graphs of order $2n$ and size $n^2 + 1$,
strict first Zagreb index comparisons between paths, trees, and stars, the complete bipartite graph
energy $E(K_{a,b}) = 2\sqrt{ab}$, and the linear self-loop energy bound
$\mathcal{E}(G_S) \ge 4m/n$ — are either reused from canonical shared libraries (`Mathlib`,
`TauCeti`, `PaperLib`) or proved directly from spectral decompositions.

Four minor statement discrepancies in the compiled source (boundary index $n = 4$ on wheel graphs in
Example 2.10, lower-vs-upper triangle inequality in Example 2.11, an omitted upper eigenvalue cutoff
in Proposition 3.3 Eq. (3.5), and negative exponents $p < 0$ when $\lambda_i = \sigma/n$ in
Theorem 3.4) are documented in `## Formalization Notes` alongside machine-checked counterexample
witnesses and amended theorems.

## Module Architecture

All modules are re-exported by the top-level umbrella `Papers/arxiv-2509.17035.lean`:

| Module | Contents | Source coverage (`v9-FINAL_21Sept_.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2509.17035/SelfLoopGraphs.lean` | Multi-digraph walk-counting (`multiAdjMatrix`, `natCard_arrowWalk_eq_multiAdjMatrix_pow`), self-loop graphs $G_S$, self-loop adjacency matrix $A(G_S)$, ordered spectrum $\lambda_i(G_S)$, closed $k$-walk counts $w_k^{\mathrm{cl}}(G_S)$, spectral moments $\mathsf{M}_k(G_S)$, and $k \in \{0,1,2\}$ formulas. | §1, §2 Theorem 2.1, §2.1 Proposition 2.2 (Eq. (2.1)) |
| `Papers/arxiv-2509.17035/SubgraphLoopCounts.lean` | Cross-loop and internal-loop degrees $n_1(v), n_2(v)$, degree partition $n_1(v)+n_2(v)=d_G(v)$, bipartite edge balance $\sum_{v\in S} n_1(v)=\sum_{w\notin S} n_1(w)$, triangle-loop stratification $n_\triangle^{(r)}$, $4$-clique count $n_{K_4}$, non-clique $4$-cycle count $n_{C_4}$ with $c_4(G)=n_{C_4}+3n_{K_4}$, and first Zagreb index $M_1(G)$ bridge. | §2.2 Eqs. (2.2)–(2.12) |
| `Papers/arxiv-2509.17035/ClosedThreeWalks.lean` | Closed $3$-walk formula $w_3^{\mathrm{cl}}(G_S) = 3\sum_{v\in S} d_G(v) + 6n_\triangle + \sigma$, casewise table sum, spectral moment $\mathsf{M}_3(G_S)$, and explicit formulas/bounds on $K_n$, $K_{a,b}$, odd Kneser graphs $K(2k+1,k)$ & Petersen graph, triangle-free graphs, $C_n$, wheel graphs $W_n$, and graphs of order $2n$ and size $n^2+1$. | §2.2 Theorem 2.3 (Eq. (2.11)), Remark 2.4, Examples 2.5–2.11 |
| `Papers/arxiv-2509.17035/ClosedFourWalks.lean` | Closed $4$-walk formula $w_4^{\mathrm{cl}}(G_S)$, loopless specialization $w_4^{\mathrm{cl}}(G) = 2(M_1(G)-m) + 8n_{C_4} + 24n_{K_4}$, Gutman degree-sum identity, fourth spectral moment $\mathsf{M}_4(G_S)$, and evaluations on $(K_4)_S$, $(K_{a,b})_S$, and $K_n$. | §2.3 Theorem 2.12 (Eq. (2.14)), Corollary 2.13 (Eq. (2.19)), Remark 2.14 (Eq. (2.20)), Examples 2.15, 2.16, 2.20 |
| `Papers/arxiv-2509.17035/PathTreeCycleClosedFourWalks.lean` | Loop path-component count $n_{P'_k}$ and isolated loop count $n_{\mathrm{isol}}$, closed $4$-walks on $(P_n)_S$ (non-adjacent loops, interior-only loops, and 8-vertex diagram configurations $Q_1, Q_2$), strict Zagreb-index and loopless $4$-walk inequalities between paths, trees, and stars ($n \ge 5$), and closed $4$-walks on $(C_n)_S$. | §2.3 Examples 2.17, 2.18, 2.19 |
| `Papers/arxiv-2509.17035/TwistedMoments.lean` | Matrix twisted moments $M_k(B)^q$, self-loop graph energy $\mathcal{E}(G_S)$ and twisted moments $\mathcal{M}_q(G_S)$, formulas for $q \in \{0,1,2\}$, and closed-walk expressions for $\mathcal{M}_3(G_S)$ and $\mathcal{M}_4(G_S)$. | §3 Definition 3.1, Remark 3.2 (Eq. (3.1)), Proposition 3.3 (Eqs. (3.5)–(3.6)) |
| `Papers/arxiv-2509.17035/TwistedMomentInequalities.lean` | Repaired Cauchy–Schwarz inequalities $\mathcal{M}_q^2 \le \mathcal{M}_{2q-2p}\mathcal{M}_{2p}$, McClelland-type bound on $\mathcal{E}(G_S)$, power bounds $\mathcal{M}_q^2/n \le \mathcal{M}_{2q}$ and $\mathcal{M}_q^4/n^3 \le \mathcal{M}_{4q}$, positivity $\mathcal{M}_i(G_S)>0$, and ratio monotonicity $\mathcal{M}_{i+1}/\mathcal{M}_i \le \mathcal{M}_{i+2}/\mathcal{M}_{i+1}$. | §3 Theorems 3.4, 3.5, 3.6 (Eq. (3.10)) |
| `Papers/arxiv-2509.17035/EnergyBounds.lean` | Full-loop invariance $\mathcal{M}_q(G_V)=\mathcal{M}_q(G)$, lower bound $\mathcal{E}(G_S) \ge \sqrt{\mathcal{M}_2^3/\mathcal{M}_4}$ with equality on $(K_{a,b})_\emptyset$ and $(K_{a,b})_V$, Rayleigh-quotient bound $\mathcal{E}(G_S) \ge 4m/n$, edge/order lower bounds on $\mathcal{M}_3, \mathcal{M}_4$, and general bound $\mathcal{E}(G_S) \ge \mathcal{M}_r^2/\sqrt{\mathcal{M}_s\mathcal{M}_t}$ ($4r=s+t+2$). | §3 Corollaries 3.7 (Eq. (3.11)), 3.8, 3.9 (Eq. (3.12)), Theorem 3.10 |

## Canonical Shared Carriers Reused

- **Simple graphs & standard families**: `SimpleGraph`, `completeBipartiteGraph`, `cycleGraph` (`Mathlib`), `pathGraph` (`TauCeti.Combinatorics.SimpleGraph.PathGraph`), `kneserGraph` (`PaperLib.Combinatorics.SimpleGraph.Kneser`), `petersenGraph` (`PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic`), `wheelGraph` (`PaperLib.Combinatorics.FailedZeroForcing.Products`), `completeMultipartiteGraphFin` (`PaperLib.Combinatorics.WeightedSpectrum.Multipartite`).
- **Multi-digraph walks**: `Digraph`, `TauCeti.ArrowWalk`, `Digraph.arrowWalkEquiv` (`TauCeti.Combinatorics.Digraph.ArrowWalk`).
- **Subgraph counts & topological indices**: `SimpleGraph.triangleCount`, `SimpleGraph.cycleCount` (`PaperLib.Combinatorics.SpectralGraph.{OddCycleMoments,FourCycleTrace}`), `SimpleGraph.firstZagrebIndex` (`PaperLib.Combinatorics.TopologicalIndex.Degree`), `SimpleGraph.mantel_card_edgeFinset_le`, `SimpleGraph.rademacher_triangle_count` (`PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability`).
- **Hermitian spectra & graph energy**: `Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.eigenvalues₀` (`Mathlib` / `TauCeti.Analysis.Matrix.Spectrum`), `SimpleGraph.adjEigenvalues`, `SimpleGraph.energy` (`PaperLib.Combinatorics.SimpleGraph.{Spectrum,Energy}`), `SimpleGraph.weightedEnergy_completeBipartiteFin` (`PaperLib.Combinatorics.WeightedSpectrum.Multipartite`).
