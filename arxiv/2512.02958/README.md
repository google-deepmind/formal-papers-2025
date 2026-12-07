# Generalized Zykov's Theorem (`arXiv:2512.02958v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rajat Adak and L. Sunil Chandran, *"Generalized Zykov's Theorem"* (`arXiv:2512.02958v3`), built on canonical graph and simplex carriers from `Mathlib` and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2512.02958v3`, *"Generalized Zykov's Theorem"* by Rajat Adak and L. Sunil Chandran). Each item is accompanied by a compiling genuine-carrier counterexample and a sharp formalization in `Papers/arxiv_2512_02958/`.

### 1. Isolated-Vertex Reduction Remark in Characterizing Extremal Graphs (Section 2.1.2, `main.tex:275`)

- **Source statement**: At the beginning of *"Characterizing Extremal Graphs"* (`main.tex:275`), the paper remarks: *"Since $t \geq 2$, it is easy to check that isolated vertices do not contribute to either side of the bound in [Theorem 2.1]. Thus we can assume $G$ does not contain any isolated vertices."*
- **Observation**: Although isolated vertices (and, more generally, any vertices with $c(v) < t$) contribute $0$ to both $N(G, K_t)$ and $\sum_{v \in V(G)} c(v)^{-t}\binom{c(v)}{t}$, adding an isolated vertex increases $n = \lvert V(G) \rvert$ by $1$ and therefore strictly increases the right-hand side $n^{t-1} \sum_{v \in V(G)} c(v)^{-t}\binom{c(v)}{t}$ whenever the sum is positive (in particular, whenever $G$ contains a copy of $K_t$). Thus one cannot discard isolated vertices *a priori* before using equality; instead, under Theorem 2.1's standing hypothesis ($G$ contains a copy of $K_t$) together with equality in Theorem 2.1, equality itself forces every vertex $v \in V(G)$ to satisfy $c(v) \ge t$ (so in particular $G$ has no isolated vertices since $t \ge 2$).
- **Counterexample (`counterexample_isolated_vertex_increases_rhs` in [`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean))**: At $t = 2$, $K_2$ (`⊤ : SimpleGraph (Fin 2)`) attains equality $1 = 2 \cdot \frac{1}{2}$, whereas $K_2 \sqcup K_1$ (`SimpleGraph.edge 0 1` on `Fin 3`) has an isolated vertex $2$ and satisfies $1 < \frac{3}{2} = 3 \cdot \frac{1}{2}$.
- **Amended formalization**:
  - `vertexCliqueNum_ge_t_of_ourtheorem_eq` ([`ExtremalGraphs.lean`](Papers/arxiv_2512_02958/ExtremalGraphs.lean)) proves $\forall v, t \le c(v)$ directly from `¬ G.CliqueFree t` and equality in Theorem 2.1, by applying `ourtheorem_le` to `G.induce {v | t ≤ G.vertexCliqueNum v}` (`card_cliqueFinset_induce_ge_t` and `sum_cliqueWeight_induce_ge_t` in [`MaclaurinMultipartite.lean`](Papers/arxiv_2512_02958/MaclaurinMultipartite.lean)) and observing that omitting any vertex would strictly shrink $n^{t-1}$.
  - Under `¬ G.CliqueFree t` and equality in Theorem 2.1, equality conditions `(1)`–`(3)` (`ec1_and_ec2_of_isMinOn_of_isClique`), Lemma 2.2 (`minimalSupport_of_isMinOn_of_isClique_of_ourtheorem_eq`), and Lemma 2.3 (`isCompleteMultipartite_induce_support_of_isMinOn_of_ourtheorem_eq`) all hold without an external no-isolated-vertex assumption. (For completeness, `sharpness_cliqueFree_cycleGraph_five_three` in [`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean) illustrates the $K_t$-free regime of Note 2.2 at `main.tex:147–149` and confirms that the standalone hypothesis `∀ v ∈ support, t ≤ vertexCliqueNum G v` in the unconditioned helper lemmas cannot be dropped when `G.CliqueFree t` holds.)

### 2. Classical Zykov Theorem Equality Condition When $r < t$ (Theorem 1.2, `main.tex:86–90`)

- **Source statement**: Theorem 1.2 (`\label{zykovthm}`, `main.tex:86–90`) states that for any $K_{r+1}$-free graph $G$ on $n$ vertices and any $t \ge 2$, equality holds in $N(G, K_t) \le \binom{r}{t}(n/r)^t$ if and only if $G$ is a regular complete $r$-partite graph.
- **Observation**: When $r < t$, $\binom{r}{t} = 0$ and every $K_{r+1}$-free graph is also $K_t$-free, so $0 = 0$ holds regardless of graph structure.
- **Counterexample (`counterexample_cycleGraph_five_three` in [`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean))**: For $r = 2$ and $t = 3$, $C_5$ (`SimpleGraph.cycleGraph 5`) is connected, $2$-regular, and $K_3$-free, and satisfies $N(C_5, K_3) = 0 = \binom{2}{3}(5/2)^3$, yet $C_5$ is not complete multipartite and is not isomorphic to `SimpleGraph.completeEquipartiteGraph 2 s` for any $s$.
- **Amended formalization**: `zykovthm_eq_iff_of_le` ([`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean)) proves the regular complete $r$-partite characterization under `2 ≤ t ≤ r`, and `zykovthm_eq_iff` gives the exact equivalence `r < t ∨ ∃ s, Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s)` for all `1 ≤ r` and `2 ≤ t` on nonempty finite graphs.

### 3. Edge-Localized Turán Equality Condition for Edgeless Graphs (Theorem 1.4, `main.tex:110–115`)

- **Source statement**: Theorem 1.4 (`\label{thm:GTuran}`, `main.tex:110–115`) states that for a graph $G$ on $n$ vertices, equality holds in $\sum_{e \in E(G)} \frac{w(e)}{w(e) - 1} \le \frac{n^2}{2}$ if and only if $G$ is a regular complete multipartite graph.
- **Observation**: Consistent with the paper's convention (`main.tex:280` and Theorem 2.1 at $t = 2$, where $r = 1$ regular complete $1$-partite graphs are edgeless), any edgeless nonempty graph `(⊥ : SimpleGraph V)` on $n \ge 1$ vertices is $0$-regular complete multipartite with a single independent part $V$, yet its edge set is empty so the left-hand side is $0 < n^2 / 2$.
- **Counterexample (`counterexample_bradac_bot_fin_two` in [`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean))**: `(⊥ : SimpleGraph (Fin 2))` satisfies `IsRegularCompleteMultipartite`, yet $\sum_{e \in E(G)} \frac{w(e)}{w(e)-1} = 0 \ne 2 = \frac{2^2}{2}$.
- **Amended formalization**: On nonempty finite graphs, `bradac_edgeCliqueNum_eq_iff` ([`ExtremalGraphs.lean`](Papers/arxiv_2512_02958/ExtremalGraphs.lean)) characterizes equality as `IsRegularCompleteMultipartite G ∧ G ≠ ⊥` (equivalently `∃ r s, 2 ≤ r ∧ 0 < s ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s)` in `bradac_edgeCliqueNum_eq_iff_completeEquipartiteGraph`).

## Source & Attribution

- **Title**: *Generalized Zykov's Theorem*
- **Author(s)**: Rajat Adak, L. Sunil Chandran
- **Copyright**: Copyright © 2026 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02958 (`arXiv:2512.02958v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: Formalizes all definitions, localized inequalities, transfer-method lemmas, extremal graph characterizations (including both `ourtheorem_eq_iff_of_not_cliqueFree` matching Theorem 2.1 under `¬ G.CliqueFree t` and the unconditional `ourtheorem_eq_iff` / `ourtheorem_eq_iff_two`), and classical Turán/Zykov corollaries from `main.tex` inside `namespace Papers.arxiv_2512_02958`, including sharp boundary-regime repairs with genuine-carrier counterexamples documented in `## Formalization Notes`.
- **Canonical carriers**: Reuses `SimpleGraph`, `SimpleGraph.cliqueFinset`, `SimpleGraph.CliqueFree`, `SimpleGraph.IsCompleteMultipartite`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.turanGraph`, and `Convexity.StdSimplex` from `Mathlib`, together with `SimpleGraph.vertexCliqueNum` and `SimpleGraph.edgeCliqueNum` from `PaperLib.Combinatorics.SimpleGraph.LocalClique` and Maclaurin's elementary symmetric inequality and multipartite/Turán clique counting from `PaperLib.Combinatorics.CliqueCovering.ErdosCliqueCount` and `PaperLib.Combinatorics.TrianglePacking.Multipartite`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2512_02958/Defs.lean) | Bounds on `SimpleGraph.vertexCliqueNum` / `SimpleGraph.edgeCliqueNum`, `cliqueContainingNum`, `IsRegularCompleteMultipartite`, localization weights (`cliqueWeight`, `edgeCliqueWeight`, `kirschWeight`) + monotonicity/antitonicity, simplex functionals (`weightedFuncA/B/Phi/Delta`, `funcA/B/phi/delta`), and `transfer`. |
| [`MaclaurinMultipartite.lean`](Papers/arxiv_2512_02958/MaclaurinMultipartite.lean) | Equality case of Maclaurin's inequality (`elemSymm_eq_choose_mul_pow_iff`), regular complete multipartite classification via `completeEquipartiteGraph` and its clique evaluations, and induced-subgraph reduction on `{v \| t ≤ vertexCliqueNum G v}`. |
| [`TransferMethod.lean`](Papers/arxiv_2512_02958/TransferMethod.lean) | Continuity and minimal-support minimizers on `Convexity.StdSimplex`, transfer identities, `delta_eq_zero_of_isMinOn`, independent-set collapse (`collapseIndepSet`), `isClique_support_of_minimalSupport_isMinOn`, `ourtheorem_le`, `card_edgeFinset_le_floor_vertexCliqueNum`, `kirsch_cliqueContainingNum_le`, and `bradac_edgeCliqueNum_le`. |
| [`ExtremalEngine.lean`](Papers/arxiv_2512_02958/ExtremalEngine.lean) | General inductive support structure theorem (`isCompleteMultipartite_induce_support_of_isMinOn_weightedPhi`) and barycenter regularity criterion (`isRegularCompleteMultipartite_of_barycenter_isMinOn_weightedPhi`). |
| [`ExtremalGraphs.lean`](Papers/arxiv_2512_02958/ExtremalGraphs.lean) | Extremal characterizations for generalized Zykov (`ourtheorem`, `ourtheorem_eq_iff`, `ourtheorem_eq_iff_of_not_cliqueFree`, `ourtheorem_eq_iff_two`), Kirsch–Nir (`kirsch_cliqueContainingNum_eq_iff`), and Bradač / Malec–Tompkins (`bradac_edgeCliqueNum_eq_iff`). |
| [`ClassicalBounds.lean`](Papers/arxiv_2512_02958/ClassicalBounds.lean) | Classical Zykov (`zykovthm_le`, `zykovthm_le_from_kirsch`, `zykovthm_eq_iff`) and Turán (`turan_edgeFinset_le`, `turan_edgeFinset_eq_iff`) theorems, genuine-carrier counterexamples, the $K_t$-free sharpness witness (`sharpness_cliqueFree_cycleGraph_five_three`), and the `K_{2,2,2}` non-vacuity benchmark. |
| [`../arxiv-2512.02958.lean`](Papers/arxiv_2512_02958/) | Top-level module re-exporting the entire formalization. |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2512_02958'`
- `lake exe axioms --module 'Papers.arxiv_2512_02958'` (only `propext`, `Classical.choice`, `Quot.sound`)
