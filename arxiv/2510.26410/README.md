# Formalization of `arXiv:2510.26410`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lele Liu and Bo Ning, *A new spectral Turán theorem for weighted graphs and consequences* (`arXiv:2510.26410`).

## Formalization Notes

The following discrepancies were identified when formalizing Lele Liu and Bo Ning, *A new spectral Turán theorem for weighted graphs and consequences* (`arXiv:2510.26410`, compiled LaTeX source dated 2025-12-14). All items below refer exclusively to compiled LaTeX statements and proofs, with formal counterexamples verified in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean).

### 1. Equality Characterization in `thm:main` (Lines 148–161)

- **Source statement**: Equality holds in $\lambda(G) \leq \sqrt{2 \sum_{e \in E(G)} \frac{\cl(e) - 1}{\cl(e)} w(e)^2}$ if and only if $G$ is, up to isolated vertices, a complete $r$-partite graph with a vector $\bm{w}$ satisfying conditions (1) and (2).
- **Note**: As stated, the "only if" direction requires two additional hypotheses:
  1. **Nonvanishing edge weights ($w(e) \neq 0$ for every $e \in E(G)$)**: Zero-weight edges contribute $0$ to both $A(G)$ and the weighted Turán upper bound, so a graph containing zero-weight edges can satisfy equality without being complete $r$-partite on its support.
  2. **Non-empty edge set ($E(G) \neq \emptyset$)**: On an edgeless graph $G = \bot$ on $n \geq 1$ vertices, both sides equal $0$, whereas a complete $r$-partite decomposition satisfying condition (1) requires $r \geq 2$ nonempty parts with edges between distinct parts. (Likewise, the equality characterizations of Corollary 1.1 `coro:Liu-Ning-26` at lines 217–224 and Corollary 2.6 `coro:spectral-vertex-degree-localized` at lines 450–457 omit the non-edgeless hypothesis, since on $G = \bot$ both sides equal $0$ while $\omega(G) \leq 1$.)
- **Formal counterexamples**:
  - `erratum_thm_main_zero_weight_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean): `SimpleGraph.pathGraph 4` (connected, no isolated vertices, nonempty edge set, not complete multipartite) with edge weights `w(0, 1) = w(1, 0) = 1` and `0` elsewhere attains `weightedSpectralRadius = weightedTuranBound = 1` while `¬ IsWeightedTuranExtremal (pathGraph 4) w`.
  - `erratum_empty_edge_set_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean): `(⊥ : SimpleGraph (Fin 2))` with `w ≡ 1` attains `0 = 0` in `thm:main`, `coro:Liu-Ning-26`, and `coro:spectral-vertex-degree-localized`, yet `¬ IsWeightedTuranExtremal ⊥ w` and `cliqueNum = 1`.
- **Formalized statement**: `thm_main_eq_iff` in [MainSpectralTuran.lean](Papers/arxiv_2510_26410/MainSpectralTuran.lean) includes explicit hypotheses `G.edgeFinset.Nonempty` and `∀ u v, G.Adj u v → w u v ≠ 0`; `coro_liu_ning_26_eq_iff` and `coro_spectral_vertex_degree_localized_eq_iff` include `G.edgeFinset.Nonempty`.

### 2. Equality Characterization in `lem:generalized-MS-inequality` (Lines 580–588)

- **Source statement**: For a graph $G$ with $\omega(G) = \omega$ and no isolated vertices and $\bm{x} \in \triangle^{n-1}$, $\bm{x}^{\mathrm{T}} (W(G) \circ A(G)) \bm{x} \leq 1$, with equality if and only if $G[\supp(\bm{x})]$ is a complete $\omega$-partite graph whose vertex classes satisfy $\sum_{v \in V_i} x_v = 1 / \omega$.
- **Note**: Even without isolated vertices, $\supp(\bm{x})$ may lie in a component whose local vertex clique numbers are strictly smaller than $\omega(G)$, so equality can hold when $G[\supp(\bm{x})]$ is complete $r$-partite for some $2 \leq r < \omega(G)$ rather than $\omega(G)$-partite.
- **Formal counterexample**: `erratum_generalized_ms_eq_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean): on $K_3 \sqcup K_2$ (`k3UnionK2` on `Fin 5`, no isolated vertices, $\omega(G) = 3$), the simplex vector `x = (0, 0, 0, 1/2, 1/2)` attains `xᵀ (W(G) ⊙ A(G)) x = 1`, while `supp(x) = {3, 4}` has cardinality $2 < 3$ and admits no complete $3$-partite partition.
- **Formalized statement**: `generalized_ms_eq_iff` in [WeightedMotzkinStraus.lean](Papers/arxiv_2510_26410/WeightedMotzkinStraus.lean) characterizes equality by existence of `r ≥ 2` and a complete `r`-partite partition `P` of `{v | 0 < x v}` with part sums `1 / r` and `G.vertexCliqueNum v = r` for all `v` with `0 < x v`. (Note that `generalized_ms_ineq` also holds without requiring `G.HasNoIsolatedVertices`.)

### 3. Proof Step and Equality Characterization in `coro:weighted-MS-inequality` (Lines 673–683)

- **Source deduction and statement**:
  1. **Proof step (lines 673–674)**: From $\cl(e) \leq \min\{\cl(u), \cl(v)\}$ for every edge $e = uv$, the preprint states that Corollary 3.1 follows immediately from Lemma 3.2. Because $t \mapsto t / (t - 1)$ is strictly decreasing on $(1, \infty)$, $\cl(e) \leq \min\{\cl(u), \cl(v)\}$ instead implies $\frac{\cl(e)}{\cl(e) - 1} \geq \frac{1}{2}\big(\frac{\cl(u)}{\cl(u)-1} + \frac{\cl(v)}{\cl(v)-1}\big)$, the opposite direction needed to deduce the edge-clique inequality from the vertex-clique inequality.
  2. **Equality characterization (lines 681–683)**: Equality in $2 \sum_{ij \in E(G)} \frac{\cl(ij)}{\cl(ij) - 1} x_i x_j \leq 1$ is stated to force $G[\supp(\bm{x})]$ to be complete $\omega(G)$-partite, which fails even on connected graphs when an edge outside the maximum clique supports $\bm{x}$.
- **Formal counterexamples**:
  - `erratum_weighted_ms_proof_step_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean): on `SimpleGraph.trianglePendantGraph` ($K_3$ on $\{0, 1, 2\}$ plus pendant edge $\{2, 3\}$), `vertexCliqueWeightMatrix trianglePendantGraph 2 3 = 7 / 4 < 2 = edgeCliqueWeightMatrix trianglePendantGraph 2 3`.
  - `erratum_weighted_ms_eq_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean): on connected `SimpleGraph.trianglePendantGraph` ($\omega(G) = 3$), `x = (0, 0, 1/2, 1/2)` attains quadratic form `1` while `supp(x) = {2, 3}` admits no complete $3$-partite partition.
- **Formalized statement**: `weighted_ms_ineq` and `weighted_ms_sum_le` in [WeightedMotzkinStraus.lean](Papers/arxiv_2510_26410/WeightedMotzkinStraus.lean) are proved directly from `simplex_quad_le_one_of_clique_bound` and `lem:pre-for-weighted-MS` (independent of Lemma 3.2), and `weighted_ms_eq_iff` characterizes equality by existence of `r ≥ 2` and a complete `r`-partite partition `P` of `{v | 0 < x v}` with part sums `1 / r` and `G.edgeCliqueNum s(u, v) = r` for all adjacent `u, v ∈ supp(x)`.

### 4. Minor Proof Arithmetic Note (`Lemma:Main`, Case 1, Lines 1216–1225)

- In Case 1 of the proof of `Lemma:Main` (Section 5, when $\delta = n - 2$ and $2m = n^2 - n - 2$), the preprint writes the degree counts as $4$ vertices of degree $n - 2$ and $n - 4$ vertices of degree $n - 1$. By the handshaking identity $k(n - 2) + (n - k)(n - 1) = n^2 - n - k$, the exact counts are $k = 2$ vertices of degree $n - 2$ and $n - 2$ vertices of degree $n - 1$. The theorem statement of `Lemma:Main` holds verbatim and is proved in `lemma_main` ([TechnicalLemmas.lean](Papers/arxiv_2510_26410/TechnicalLemmas.lean)).

### 5. Implicit Nonemptiness in Weighted Chromatic Bounds (`coro:weighted-Edwards-Elphick`, `coro:weighted-Cvetkovic`, Lines 476–491)

- **Source statements**: Corollaries 2.8 (`coro:weighted-Edwards-Elphick`, lines 476–481) and 2.9 (`coro:weighted-Cvetkovic`, lines 485–491) state $\chi(G) \geq 1 + \frac{\lambda(G)^2}{\|A(G)\|_F^2 - \lambda(G)^2}$ and $\chi(G) \geq 1 + \frac{\lambda(G)}{n - \lambda(G)}$ without explicitly writing $n \geq 1$.
- **Note**: On the empty graph ($V = \emptyset$, $n = 0$), $\chi(G) = 0$, whereas the totalized left-hand side evaluates to $1 + 0 / 0 = 1$, making $1 \leq 0$ false.
- **Formal counterexample**: `erratum_empty_vertex_set_chromatic_counterexample` in [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean) verifies both failures on `Empty`.
- **Formalized statement**: `coro_weighted_edwards_elphick` and `coro_weighted_cvetkovic` in [MainSpectralTuran.lean](Papers/arxiv_2510_26410/MainSpectralTuran.lean) make the standing nonemptiness hypothesis `[Nonempty V]` explicit.

## Source & Attribution

- **Title**: *A new spectral Turán theorem for weighted graphs and consequences*
- **Author(s)**: Lele Liu, Bo Ning
- **Copyright**: Copyright © 2025 Lele Liu, Bo Ning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26410 (`arXiv:2510.26410v2`, submitted 2025-12-14); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, Remark 1.1, Example 1.1 (`fig:example-graph`), joint non-vacuity and sharpness witnesses, and formalization notes counterexamples in the compiled LaTeX source (`A_new_spectral_Turan_theorem_for_weighted_graphs_and_consequences.tex`, `arXiv:2510.26410`, dated 2025-12-14) are formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.

Where equality characterizations or proof deductions in the preprint omit hypotheses or overconstrain disconnected/pendant supports, the amended statements are proved faithfully in Lean and documented with compiling counterexamples in `## Formalization Notes`. Specifically:

- `thm:main`, `coro:Liu-Ning-26`, and `coro:spectral-vertex-degree-localized` add the non-edgeless assumption `G.edgeFinset.Nonempty`, and `thm:main` adds nonvanishing edge weights `∀ u v, G.Adj u v → w u v ≠ 0`.
- `coro:weighted-Edwards-Elphick` and `coro:weighted-Cvetkovic` make explicit `[Nonempty V]`.
- `lem:generalized-MS-inequality` and `coro:weighted-MS-inequality` characterize equality on `supp(x)` via an arbitrary `r ≥ 2` matching all local clique numbers on `supp(x)` rather than `ω(G)`, and `coro:weighted-MS-inequality` is proved directly rather than via `cl(e) ≤ min{cl(u), cl(v)}`.
- Theorem 1.4 (`thm:spectral-localized-Turan-vertex`) and Corollary 2.7 (`coro:spectral-localized-Turan-vertex`) state the same localized Wilf result in Sections 1 and 2 and share `thm_spectral_localized_turan_vertex_le` and `thm_spectral_localized_turan_vertex_eq_iff`.
- In Section 1, motivating Problem 1.1 (`problem-1`) is answered affirmatively by Theorem 1.1 (`thm_main_le`) together with Corollary 2.1 (`coro_bradac_2022`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2510_26410/Defs.lean) | Weighted spectral radius, Frobenius norm, Rayleigh and edge-incidence identities, clique factors (`edgeCliqueFactor`, `vertexCliqueFactor`), clique weight matrices (`vertexCliqueWeightMatrix`, `edgeCliqueWeightMatrix`), `IsSimplexVec` |
| [MultipartiteDefs.lean](Papers/arxiv_2510_26410/MultipartiteDefs.lean) | `IsCompleteMultipartiteOn`, `IsRegularCompleteMultipartite`, `IsWeightedTuranExtremal`, `partVec`/`complPartVec`, and bridges to `LocalClique`, `SpectralTuran`, and `completeEquipartiteGraph` |
| [InverseCliqueBounds.lean](Papers/arxiv_2510_26410/InverseCliqueBounds.lean) | Property P (`HasExternalCliqueNeighbor`, `lem_property_p`) and inverse-clique edge sum lower bounds (`thm_lowerbound_ce_minor`, `thm_lowerbound_ce_components`, `thm_lowerbound_ce_connected`, `thm_lowerbound_ce`) |
| [TechnicalLemmas.lean](Papers/arxiv_2510_26410/TechnicalLemmas.lean) | Quadratic degree-reciprocal edge bound (`lemma_main`) |
| [WeightedMotzkinStraus.lean](Papers/arxiv_2510_26410/WeightedMotzkinStraus.lean) | Unweighted Motzkin–Straus equality (`ms_equality_iff`), weighted simplex optimality (`lem:pre-for-weighted-MS`), and generalized/weighted Motzkin–Straus bounds (`generalized_ms_*`, `weighted_ms_*`) |
| [MainSpectralTuran.lean](Papers/arxiv_2510_26410/MainSpectralTuran.lean) | Main theorem (`thm_main_le`, `thm_main_eq_of_extremal`, `thm_main_eq_iff`) and spectral/extremal corollaries (`coro:Liu-Ning-26`, `coro:Niki-spectral-Turan-edge`, `coro:Bradc2022`, `coro:weighted-Edwards-Elphick`, `coro:weighted-Cvetkovic`) |
| [LocalTuranDegree.lean](Papers/arxiv_2510_26410/LocalTuranDegree.lean) | Vertex-degree localized Turán theorem (`thm_local_turan_degree_quad_eq`, `thm_local_turan_degree_le`, `thm_local_turan_degree_eq_iff`) and Remark 1.1 (`thm_local_turan_degree_diff_mono`, `remark_turan_of_local_turan_degree`) |
| [LocalizedWilfAndAC.lean](Papers/arxiv_2510_26410/LocalizedWilfAndAC.lean) | Vertex-degree localized spectral bound (`coro:spectral-vertex-degree-localized`), localized Wilf theorem (`thm:spectral-localized-Turan-vertex`), and Adak–Chandran theorem (`thm:AC`) |
| [ClassicalCorollaries.lean](Papers/arxiv_2510_26410/ClassicalCorollaries.lean) | Stanley's spectral bound (`coro_stanley`) and Hong's spectral bound (`coro_hong`, `coro_hong_of_hasNoIsolatedVertices`) |
| [ExamplesAndErrata.lean](Papers/arxiv_2510_26410/ExamplesAndErrata.lean) | Worked Example 1.1 (`fig:example-graph`), joint non-vacuity and sharpness witnesses, and compiling counterexamples for `## Formalization Notes` |

## Source-to-Lean Index

| Paper Label | Result | Lean Declaration(s) (`Papers.arxiv_2510_26410.*`) |
|:--- |:--- |:--- |
| `thm:main` (Theorem 1.1) | Main weighted spectral Turán theorem | `thm_main_le`, `thm_main_eq_of_extremal`, `thm_main_eq_iff` |
| `example`, `fig:example-graph` (Example 1.1) | 5-vertex weighted 3-partite extremal graph | `exampleGraph`, `exampleWeight`, `exampleWeight_extremal`, `example_spectralRadius_eq` |
| `problem-1` (Problem 1.1) | Localized Turán implication | Answered via `thm_main_le` + `coro_bradac_2022` |
| `coro:Liu-Ning-26` (Corollary 1.1) | Localized unweighted spectral Turán theorem | `coro_liu_ning_26_le`, `coro_liu_ning_26_eq_iff` |
| `thm:lowerbound-c(e)` (Theorem 1.2) | Inverse-clique edge lower bounds | `thm_lowerbound_ce_minor`, `thm_lowerbound_ce_components`, `thm_lowerbound_ce_connected`, `thm_lowerbound_ce` |
| `thm:local-Turan-degree` (Theorem 1.3) | Vertex-degree localized Turán theorem | `thm_local_turan_degree_quad_eq`, `thm_local_turan_degree_le`, `thm_local_turan_degree_eq_iff` |
| Remark 1.1 | Monotonicity and Turán bound deduction | `thm_local_turan_degree_diff_mono`, `remark_turan_of_local_turan_degree` |
| `thm:spectral-localized-Turan-vertex` (Theorem 1.4), `coro:spectral-localized-Turan-vertex` (Corollary 2.7) | Localized Wilf theorem | `thm_spectral_localized_turan_vertex_le`, `thm_spectral_localized_turan_vertex_eq_iff` |
| `coro:Bradc2022` (Corollary 2.1) | Bradač / Malec–Tompkins localized Turán theorem | `coro_bradac_2022` |
| `thm:AC` (Corollary 2.2) | Adak–Chandran localized Turán theorem | `thm_ac_le`, `thm_ac_eq_iff` |
| `coro:Stanley` (Corollary 2.3) | Stanley's spectral inequality | `coro_stanley` |
| `coro:Hong` (Corollary 2.4) | Hong's spectral inequality | `coro_hong`, `coro_hong_of_hasNoIsolatedVertices` |
| `coro:Niki-spectral-Turan-edge` (Corollary 2.5) | Nikiforov's edge-spectral Turán inequality | `coro_niki_spectral_turan_edge` |
| `coro:spectral-vertex-degree-localized` (Corollary 2.6) | Vertex-degree localized spectral bound | `coro_spectral_vertex_degree_localized_le`, `coro_spectral_vertex_degree_localized_eq_iff` |
| `coro:weighted-Edwards-Elphick` (Corollary 2.8) | Weighted Edwards–Elphick inequality | `coro_weighted_edwards_elphick` |
| `coro:weighted-Cvetkovic` (Corollary 2.9) | Weighted Cvetković inequality | `coro_weighted_cvetkovic` |
| `prop:MS-equality` (Proposition 3.1) | Motzkin–Straus equality characterization | `ms_equality_iff` |
| `lem:pre-for-weighted-MS` (Lemma 3.1) | Weighted simplex maximizer clique lemma | `exists_max_simplex_quad`, `exists_min_supp_max_simplex_quad`, `pre_weighted_ms_eq`, `pre_weighted_ms_isClique` |
| `lem:generalized-MS-inequality` (Lemma 3.2) | Vertex-clique weighted Motzkin–Straus bound | `generalized_ms_ineq`, `generalized_ms_eq_iff` |
| `coro:weighted-MS-inequality` (Corollary 3.1) | Edge-clique weighted Motzkin–Straus bound | `weighted_ms_ineq`, `weighted_ms_sum_eq`, `weighted_ms_sum_le`, `weighted_ms_eq_iff` |
| `Lem:Property-P` (Lemma 5.1) | Property P inverse-clique lower bound | `HasExternalCliqueNeighbor`, `lem_property_p` |
| `Lemma:Main` (Lemma 5.2) | Quadratic degree-reciprocal edge bound | `lemma_main` |
