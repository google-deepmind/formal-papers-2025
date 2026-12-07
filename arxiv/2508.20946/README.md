# Localization: A Framework to Generalize Extremal Graph Problems (`arXiv:2508.20946v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize Extremal Graph Problems* (`arXiv:2508.20946v4`, 2025; revised 2026-03-10).

## Formalization Notes

The notes below record boundary-case and equality-characterization discrepancies identified during the formalization of Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize Extremal Graph Problems* (`arXiv:2508.20946v4`, compiled `main.tex`). Every numbered discrepancy item in Sections 1–4 is paired with a machine-checked counterexample in `Papers.arxiv_2508_20946`, followed in Section 5 by brief notation and nonzero-denominator conventions.

### 1. Localized Planar Girth Theorem (Theorem 7, Section 2 & Section 3.1)

#### 1.1 Vertex count $n = 1$ ($G = K_1$)
- **Source statement** (`main.tex:179–183`): For any planar connected graph $G$ on $n$ vertices, $\sum_{e \in E(G)} \frac{g(e) - 2}{g(e)} \le n - 2$.
- **Note**: For $n = 1$ ($G = K_1$), the edge set is empty so the left-hand side is $0$, whereas the right-hand side is $1 - 2 = -1$ (in Section 3.1, Equation (2) at `main.tex:317–319` divides by $d(f_1) = 0$).
- **Counterexample and formalization**: `completeGraph_fin1_girthlocal_counterexample` (`PlanarGirth.lean`) verifies $0 > -1$ on `completeGraph (Fin 1)`. Adding the hypothesis $2 \le n$ repairs the inequality (`girthlocal_ineq`, `girthlocal`).

#### 1.2 Equality condition for $k$-angulations with $k \ge 5$
- **Source statement** (`main.tex:182`): Equality in Theorem 7 holds if and only if $G$ is either $K_2$ or a $k$-angulation for some $k$.
- **Note**: The "if" direction fails for $k \ge 5$. A $2$-connected planar $k$-angulation can have every face bounded by a simple $k$-cycle while containing a shorter separating cycle of length $g < k$, so edges on that separating cycle satisfy $g(e) \le g < k$ and $\frac{g(e) - 2}{g(e)} < \frac{k - 2}{k}$. (In Section 3.1, `main.tex:328` asserts $g(e) = k$ for all $e \in E(G)$ whenever $G$ is a $k$-angulation.)
- **Counterexample and formalization**: `pentangulation8` (`PlanarGirth.lean`) constructs a $2$-connected planar $5$-angulation on `Fin 8` with $10$ edges and $4$ pentagonal faces (`pentangulation8_isKAngulation`), containing the separating $4$-cycle `0 - 1 - 2 - 5 - 0`. Thus `pentangulation8.girth = 4 < 5` and $\sum_{e} \frac{g(e) - 2}{g(e)} < 6 = n - 2$ (`pentangulation8_girthlocal_counterexample`). Equality holds if and only if $G \cong K_2$ or $G$ is a $k$-angulation with `G.girth = k` (`girthlocal_eq_iff`, `girthlocal`).

### 2. Vertex-Degree Localization and Wood's Vertex Bound (Lemma 1, Theorem 8, Theorem 3)

#### 2.1 Reduction Lemma 1 (`main.tex:347–351`, Section 3.2)
- **Source statement**: With $X = \{v \in V(G) \mid d(v) \ge t - 1\}$, Lemma 1 states that Theorem 8 holds for $G$ if and only if it holds for $G \setminus X$.
- **Note**:
  1. $G \setminus X$ is a typographical slip for the induced subgraph $G[X]$ (used in the proof on `main.tex:350`: $N(G, K_t) = N(G[X], K_t)$).
  2. Even for $G[X]$, the equivalence of *equality* fails when $G[X]$ is evaluated using its *induced* degrees $d_{G[X]}(v)$ rather than the ambient degrees $d_G(v)$, because deleting vertices in $V(G) \setminus X$ can decrease degrees of vertices in $X$ (even below $t - 1$).
- **Counterexample and formalization**: On `panGraph 3` at $t = 3$ (vertex degrees $1, 3, 2, 2$), $X$ is the triangle $\{0, 1, 2\}$, where $N(G, K_3) = 1$, $\frac{1}{3}\sum_{v \in V(G)} \binom{d_G(v)}{2} = \frac{5}{3}$ (strict inequality in $G$), whereas $G[X] \cong K_3$ attains equality $1 = \frac{1}{3}\sum_{v \in X} \binom{d_{G[X]}(v)}{2}$ (`panGraph_three_lem1_and_thm2_counterexample` in `VertexDegree.lean`). `lem1_reduction` and `lem1_ineq_iff` formalize the exact reduction between $G$ and $G[X]$.

#### 2.2 Equality characterizations in Theorem 8 (`main.tex:187`) and Theorem 3 (`main.tex:106`)
- **Source statements**:
  - Theorem 8: "If $t = 1$, equality always holds; otherwise, equality holds if and only if all the components of $G[X]$ are cliques."
  - Theorem 3: "If $t = 1$, we always get equality; otherwise, equality holds if and only if $G$ is a disjoint union of copies of $K_{d+1}$."
- **Discrepancies**:
  1. **The $t = 2$ regime**: When $t = 2$, $N(G, K_2) = |E(G)| = \frac{1}{2}\sum_{v \in V(G)} \binom{d(v)}{1}$, so equality in Theorem 8 holds for *every* finite simple graph (`thm2_eq_two`), and equality in Theorem 3 holds if and only if $G$ is $d$-regular (`wood1`, `wood1_of_maxDegree`). For instance, `pathGraph 3` at $t = 2$ attains equality in Theorem 8 without $G[X]$ being a disjoint union of cliques (`pathGraph_three_thm2_t_eq_two`), and `cycleGraph 4` at $d = 2, t = 2$ attains equality in Theorem 3 without being a disjoint union of copies of $K_3$ (`cycleGraph_four_wood1_counterexample`).
  2. **Components of $G[X]$ vs. neighborhoods in $G$ for $t \ge 3$ in Theorem 8**: On `panGraph 3` at $t = 3$, $G[X] \cong K_3$ is a single clique, yet $G$ fails equality ($1 < 5/3$) because the degree-$3$ vertex has a non-clique neighborhood in $G$ (`panGraph_three_lem1_and_thm2_counterexample`). For $t \ge 3$, equality in Theorem 8 holds if and only if every vertex $v$ with $d_G(v) \ge t - 1$ has a clique neighborhood in $G$ (equivalently, $G[X]$ is a disjoint union of cliques and no edge joins $X$ to $V(G) \setminus X$; `thm2_eq_iff`, `thm2_eq_iff_component_cliques`).
  3. **The $t > d + 1$ regime in Theorem 3**: When $t > d + 1$, both sides of Theorem 3 equal $0$ for every graph of maximum degree $d$, so equality holds vacuously without $G$ being a disjoint union of copies of $K_{d+1}$ (`pathGraph_three_wood1_large_t_counterexample` on `pathGraph 3` at $d = 2, t = 4$).

### 3. Edge-Degree Localization and Wood's Edge Bound (Lemma 2, Theorem 9, Theorem 4)

#### 3.1 Equality characterizations in Theorem 9 (`main.tex:207`) and Lemma 2 (`main.tex:414–416`, Section 3.3)
- **Source statements**:
  - Theorem 9: "Let $Y = \{e \in E(G) \mid w(e) < t - 2\}$. If $t = 2$, equality always holds; otherwise, equality holds if and only if $G \setminus Y$ is a diamond-free graph."
  - Lemma 2: "Theorem 9 holds for $G$ if and only if it holds for $G \setminus Y$."
- **Discrepancies**:
  1. **The $t = 3$ regime in Theorem 9**: When $t = 3$, $N(G, K_3) = \frac{1}{3}\sum_{e \in E(G)} \binom{w(e)}{1}$ holds with equality for *every* finite simple graph, regardless of whether $G \setminus Y$ is diamond-free. On `SimpleGraph.diamondGraph` at $t = 3$, $Y = \emptyset$ and $G \setminus Y = G$ is not diamond-free, yet equality $2 = 2$ holds (`diamondGraph_thm1_t_eq_three` in `EdgeDegree.lean`).
  2. **Ambient vs. intrinsic edge weights in Lemma 2 and Theorem 9 for $t \ge 4$**: On `diamondGraph` at $t = 4$, $Y$ consists of the four outer edges of weight $1$, so edge deletion leaves a single edge and two isolated vertices ($K_2 \sqcup 2 K_1$) on `Fin 4`. In $G$, $N(G, K_4) = 0 < 1/6 = \frac{1}{6}\sum_{e \in E(G)} \binom{w_G(e)}{2}$, whereas $G \setminus Y$ is diamond-free and satisfies equality $0 = 0$ with its own edge weight $w_{G \setminus Y}(e) = 0$ (`diamondGraph_lem2_t_eq_four` in `EdgeDegree.lean`). Thus Lemma 2 holds when edges in $G \setminus Y$ retain their ambient weights $w_G(e)$ (`lem2_reduction`, `lem2_ineq_iff`), and for $t \ge 4$, equality in Theorem 9 holds if and only if for every edge $e \in E(G)$ with $w_G(e) \ge t - 2$, the common neighborhood of the endpoints of $e$ in $G$ is a clique (`thm1`). (Diamond-freeness of $G$ is sufficient for equality for all $t \ge 2$, as proved in `thm1_eq_of_isDiamondFree`.)

#### 3.2 Equality regime $t > d + 1$ in Theorem 4 (`main.tex:114–117`)
- **Source statement**: For $t \ge 2$ and $G$ with $m$ edges and $\Delta(G) = d$, equality holds for $t \ne 2$ iff $G$ is a disjoint union of copies of $K_{d+1}$ and isolated vertices.
- **Note**: For $d \ge 1$ and $t > d + 1$, both sides of Theorem 4 vanish for every graph of maximum degree $d$, giving equality without $G$ being a disjoint union of copies of $K_{d+1}$ and isolated vertices (`cycleGraph_four_wood2_counterexample` on `cycleGraph 4` at $d = 2, t = 4$ in `EdgeDegree.lean`).

### 4. Path-Length Localization and Chakraborti–Chen Bound (Theorem 5, Section 1)

#### 4.1 Equality regime $r < t$ in Theorem 5 (`main.tex:124–127`)
- **Source statement**: For $t \ge 2$ and $G$ a $P_{r+1}$-free graph on $m$ edges, equality holds for $t \ne 2$ if and only if $G$ is a disjoint union of copies of $K_r$ with any number of isolated vertices.
- **Note**: When $2 \le r < t$, any $P_{r+1}$-free graph has clique number at most $r < t$, so both $N(G, K_t) = 0$ and $\frac{m}{\binom{r}{2}} \binom{r}{t} = 0$, giving equality without $G$ being a disjoint union of copies of $K_r$ and isolated vertices (`completeBipartiteGraph_one_three_chakchen_counterexample` on $K_{1,3}$ at $r = 3, t = 4$ in `PathLength.lean`). Adding $t \le r$ repairs the $t \ge 3$ equality characterization (`chakchen` in `PathLength.lean`).

### 5. Notation & Domain-Guard Conventions

- **Shadowed summation variable in total-clique corollaries**: In Corollary 1 (`main.tex:109`), Corollary 2 (`main.tex:119`), Corollary 3 (`main.tex:190`), and Corollary 4 (`main.tex:210`), the outer "Let $t \ge 1$" / "Let $t \ge 2$" clause introduces a variable immediately bound by the summation over clique orders $t \ge 1$ or $t \ge 2$; the Lean statements (`woodCor2`, `woodCor1`, `woodcor1`, `woodcor2`) omit that unused outer binder.
- **Standard nonzero-denominator guards**: To ensure real division matches classical mathematical meaning (avoiding division by zero at $r = 0$, $d = 0$, or $r \le 1$), `turan_theorem` states $1 \le r$ (so $2r > 0$), `wood2` and `woodCor1` state $1 \le d$ (so $\binom{d+1}{2} > 0$), and `chakchen_ineq` / `chakchen` state $2 \le r$ (so $\binom{r}{2} > 0$).

## Source & Attribution

- **Title**: *Localization: A Framework to Generalize Extremal Graph Problems*
- **Author(s)**: Rajat Adak, L. Sunil Chandran
- **Copyright**: Copyright © 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20946 (`arXiv:2508.20946v4`); arXiv math.CO (2025; revised 2026-03-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- Every theorem, lemma, corollary, and counterexample witness in `Papers.arxiv_2508_20946` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero non-standard axioms.
- All results are formulated on canonical `SimpleGraph` carriers (`SimpleGraph V`, `G.cliqueFinset`, `G.copyCount`, `turanGraph`, `starGraph`, `completeBipartiteGraph`, `cycleGraph`, `pathGraph`, `G.girth`, `SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.PlanarRotation`, `SimpleGraph.generalizedExtremalNumber`, `SimpleGraph.diamondGraph`, and `SimpleGraph.panGraph`).
- All declarations live inside `namespace Papers.arxiv_2508_20946` and are exported through the umbrella module `Papers/arxiv_2508_20946.lean`.

## Module Structure & Source Correspondence

1. **`Papers/arxiv_2508_20946/Basic.lean`** — *Shared Graph Invariants, Localized Parameters, and Structural Predicates* (Sections 1, 2, 3):
   - Clique and subgraph copy counts: `cliqueCount` ($N(G, K_t)$), `copyCount_top_fin_eq_cliqueCount`, `vertexCliqueCount` ($N(G, K_t, v)$), `totalCliqueCountGe` ($N(G, K_{\ge k})$), and `edgeExtremalNumber` ($\mathrm{mex}(m, H, F)$).
   - Edge-localized weights: `edgeGirth` ($g(e)$), `edgeCommonNeighbors` and `edgeWeight` ($w(e)$ as common neighbors / triangles), `edgeLongestPath` ($p(e)$), and `edgeMaxCliqueOrder` ($w(e)$ as maximum clique order containing $e$).
   - Structural predicates: `IsDiamondFree` (`isDiamondFree_iff_forall_adj_isClique_inter`) and `IsComponentCliques`.

2. **`Papers/arxiv_2508_20946/Turan.lean`** — *Localized Turán Theorem and Turán's Theorem* (Section 1 Theorem 1, Section 1.1 Theorem 6):
   - `localized_turan`, `localized_turan_eq_iff`: Bradač and Malec–Tompkins localized Turán inequality $\sum_{e \in E(G)} w(e) / (w(e) - 1) \le n^2 / 2$ and characterization of equality by regular Turán graphs.
   - `turan_theorem`, `turan_theorem_eq_iff`: classical Turán bound $|E(G)| \le n^2 (r - 1) / (2r)$ for graphs with clique number at most $r \ge 1$ and its equality characterization.

3. **`Papers/arxiv_2508_20946/PlanarGirthBase.lean` & `Papers/arxiv_2508_20946/PlanarGirth.lean`** — *Localized Planar Girth Theorem and Classical Planar Girth Bound* (Section 1 Theorem 2, Section 2 Theorem 7, Section 2.1, Section 3.1):
   - `IsKAngulation`, `IsKAngulation.isTopologicallyPlanar`, `IsKAngulation.isVertexConnected_two`, `isKAngulation_cycleGraph`: combinatorial definition and properties of $k$-angulations via genus-zero planar rotation systems.
   - `girthlocal_ineq`, `girthlocal_strict_of_not_isVertexConnected_two`, `girthlocal_eq_iff`, `girthlocal` (Theorem 7): localized planar girth bound $\sum_{e \in E(G)} (g(e) - 2) / g(e) \le n - 2$ for finite connected topologically planar graphs on $n \ge 2$ vertices, with strict bound $n - 3$ when not $2$-vertex-connected and equality characterization ($G \cong K_2$ or $G$ is a $k$-angulation of girth $k$).
   - `planar_girth_bound_of_girthlocal_two_connected` (Section 2.1), `planar_girth_ineq`, `planar_girth_eq_iff`, `planar_girth_bound` (Theorem 2): classical bound $|E(G)| \le \frac{g}{g-2}(n - 2)$ and $g$-angulation equality characterization.
   - Formalization notes witnesses: `completeGraph_fin1_girthlocal_counterexample` ($K_1$) and `pentangulation8_girthlocal_counterexample` (a $2$-connected planar $5$-angulation on `Fin 8` with girth $4$).

4. **`Papers/arxiv_2508_20946/VertexDegree.lean`** — *Vertex-Degree Localization and Wood's Vertex-Bounded Clique Theorem* (Section 1 Theorem 3, Corollary 1, Section 2 Theorem 8, Corollary 3, Section 2.1, Section 3.2 Lemma 1, Claim 1):
   - `lem1_reduction`, `lem1_ineq_iff` (Lemma 1): reduction to the induced subgraph $G[X]$ on vertices $X = \{v \in V(G) \mid d(v) \ge t - 1\}$.
   - `thm2_claim1`, `thm2_claim1_eq_iff` (Claim 1), `thm2_ineq`, `thm2_eq_one`, `thm2_eq_two`, `thm2_eq_iff`, `thm2_eq_iff_component_cliques`, `thm2` (Theorem 8): vertex-degree localized clique bound $N(G, K_t) \le \frac{1}{t}\sum_{v \in V(G)} \binom{d(v)}{t-1}$ and amended equality characterization.
   - `woodcor1` (Corollary 3): localized total-clique bound $N(G, K_{\ge 1}) \le \sum_{v \in V(G)} (2^{d(v)+1} - 1)/(d(v) + 1)$.
   - `wood1_ineq`, `wood1`, `wood1_maxDegree`, `wood1_of_maxDegree` (Theorem 3), `woodCor2`, `woodCor2_maxDegree` (Corollary 1): Wood's vertex-bounded clique theorem and total-clique corollary.
   - Formalization notes witnesses: `panGraph_three_lem1_and_thm2_counterexample`, `pathGraph_three_thm2_t_eq_two`, `cycleGraph_four_wood1_counterexample`, and `pathGraph_three_wood1_large_t_counterexample`.

5. **`Papers/arxiv_2508_20946/EdgeDegree.lean`** — *Edge-Degree Clique Localization and Wood's Edge-Bounded Theorem* (Section 1 Theorem 4, Corollary 2, Section 2 Theorem 9, Corollary 4, Section 2.1, Section 3.3 Lemma 2, Section 3.4):
   - `lem2_reduction`, `lem2_ineq_iff` (Lemma 2): edge-deletion reduction removing edges $Y = \{e \in E(G) \mid w(e) + 2 < t\}$ while preserving ambient edge weights $w_G(e)$.
   - `thm1_ineq`, `thm1`, `thm1_eq_of_isDiamondFree` (Theorem 9): edge-degree localized clique bound $N(G, K_t) \le \frac{1}{\binom{t}{2}} \sum_{e \in E(G)} \binom{w(e)}{t-2}$ and amended equality characterization.
   - `woodcor2` (Corollary 4): localized total-clique bound summing over edges.
   - `wood2`, `wood2_of_free_starGraph`, `wood2_of_maxDegree` (Theorem 4), `woodCor1`, `woodCor1_of_free_starGraph`, `woodCor1_of_maxDegree` (Corollary 2): Wood's edge-bounded clique theorem and total-clique corollary.
   - `thm2_of_thm1` (Section 3.4): alternative derivation of the vertex-degree clique bound from the edge-degree clique bound.
   - Formalization notes witnesses: `diamondGraph_thm1_t_eq_three`, `diamondGraph_lem2_t_eq_four`, and `cycleGraph_four_wood2_counterexample`.

6. **`Papers/arxiv_2508_20946/PathLength.lean`** — *Path-Length Clique Localization and the Chakraborti–Chen Bound* (Section 1 Theorem 5, Section 2 Theorem 10, Section 2.1, Section 3.5 Lemma 3, Claims 1–4):
   - `lem3_reduction`, `lem3_ineq_iff`, `lem3_eq_iff` (Lemma 3): edge-deletion reduction removing edges $Z = \{e \in E(G) \mid p(e) + 1 < t\}$.
   - `thm3_cl3_4` (Claim 1), `hamiltonian_cycle_edgeLongestPath`, `thm3_light` (Claim 2), `thm3_claim3_6` (Claim 3), `thm3_claim3_7_nat`, `thm3_claim3_7` (Claim 4): inductive claims on longest paths and cycles.
   - `thm3_ineq`, `thm3` (Theorem 10): path-length localized clique bound $N(G, K_t) \le \frac{1}{\binom{t}{2}} \sum_{e \in E(G)} \binom{p(e)-1}{t-2}$ and equality characterization by clique components of $G \setminus Z$.
   - `chakchen_ineq`, `chakchen` (Theorem 5): recovery of the Chakraborti–Chen bound $N(G, K_t) \le \mathrm{mex}(m, K_t, P_{r+1}) \le \frac{m}{\binom{r}{2}} \binom{r}{t}$ for $P_{r+1}$-free graphs.
   - Formalization notes witness: `completeBipartiteGraph_one_three_chakchen_counterexample` ($K_{1,3}$ at $r = 3, t = 4$).

7. **`Papers/arxiv_2508_20946.lean`** — Umbrella module re-exporting all seven modules above.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2508_20946
```

See `## Formalization Notes` for a detailed record of formalization notes and counterexamples to boundary and equality regimes in the source preprint.
