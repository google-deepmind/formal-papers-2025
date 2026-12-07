# Optimal Mediated Graphs (`arXiv:2502.03288`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Víctor Blanco and Miguel Martínez-Antón,
*"Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization"* (`arXiv:2502.03288v1`,
February 2025).

## Scope

- **Coverage**: All mathematical definitions, properties, examples (including the TikZ diagrams in
  `MG_continuous.tex`, `MG_discrete.tex`, and `MMG_1.tex`–`MMG_5.tex`), remarks, lemmas,
  propositions, theorems, and corollaries in Sections 1–2 and Appendix A of
  `mediated_arxiv.tex` are formalized. Section 3 (*Computational
  Experiments*) consists of empirical solver benchmarks and plots and contains no additional
  mathematical theorems.
- **Formalization notes and Repairs**: Four mathematical discrepancies in the preprint (Lemma 1 / Theorem 2 /
  Corollary 2, Theorem 4 / Corollary 1, Theorem 5 big-$M$, and Corollary 3) are documented in
  [Formalization Notes](#formalization-notes), each paired with formally verified counterexamples and sharp repaired
  theorems under standard Lean axioms.

## Formalization Notes

This document records mathematical discrepancies identified during formalization of
Víctor Blanco and Miguel Martínez-Antón, *"Optimal Mediated Graphs: The role of Combinatorics
in Conic Optimization"* (`arXiv:2502.03288v1`, `mediated_arxiv.tex`),
together with formally verified counterexamples and sharp amended theorems under standard Lean
axioms. (Note: In `mediated_arxiv.tex`, Lemma 1 shares the theorem counter, so the compiled
theorems are numbered Theorems 2–9.)

### 1. Lemma 1 (`lemma:wang`), Theorem 2 (`theo:ub`), and Corollary 2 (`coro:ub`)

- **Location**: `mediated_arxiv.tex:294-300` (Lemma 1), `mediated_arxiv.tex:310-322` (Theorem 2),
  `mediated_arxiv.tex:405-407` (Corollary 2).
- **Note**:
  1. *Rationality requirement*: Lemma 1 and Theorem 2 assume only $\mathbf{b} \in \mathrm{conv}(\mathcal{A})^\circ$
     (respectively $\mathcal{B} \subset \mathrm{conv}(\mathcal{A})$). However, every vertex of an
     $\mathcal{A}$-mediated graph is a rational convex combination of $\mathcal{A}$ (proved in
     `Papers.arxiv_2502_03288.isMediatedGraph_vertex_isRationalConvexComb`), so $\mathcal{M}_{\mathcal{A}}(\mathcal{B})$
     is empty whenever some $\mathbf{b} \in \mathcal{B}$ has irrational barycentric coordinates.
  2. *Missing binary-support remainder term*: Lemma 1 states $|V| = \sum_{\mathbf{a} \in \mathcal{A}} |\Omega(s_{\mathbf{a}})| + |\mathcal{A}| - 1$,
     omitting the term $|\Omega(2^{\lceil \log_2 \|\mathbf{s}\|_1 \rceil} - \|\mathbf{s}\|_1)|$ from
     the dyadic-tree construction of Wang (2024, Corollary 28) when $\|\mathbf{s}\|_1$ is
     not a power of $2$.
  3. *Uncovered base vertices in Theorem 2 / Corollary 2*: In the proof of Theorem 2, taking
     $V = \bigcup_{\mathbf{b} \in \mathcal{B}} V_{\mathcal{A}(\mathbf{b})}$ omits base points in
     $\mathcal{A} \setminus \bigcup_{\mathbf{b} \in \mathcal{B}} \mathcal{A}(\mathbf{b})$, so
     $\nu_{\mathcal{A}}(\mathcal{B})$ can be strictly smaller than $|\mathcal{A} \cup \mathcal{B}|$
     even when every $\|\mathbf{s}^{\mathbf{b}}\|_1$ is a power of $2$.
- **Verified counterexamples**:
  - `Papers.arxiv_2502_03288.lemma1_irrational_counterexample`: for $\mathcal{A} = \{0, 1\} \subset \mathbb{R}$
    and $b = \sqrt{2}/2 \in \mathrm{conv}(\mathcal{A})^\circ$, $\mathcal{M}_{\mathcal{A}}(\{b\}) = \emptyset$.
  - `Papers.arxiv_2502_03288.lemma1_binary_support_counterexample`: for $\mathcal{A} = \{0, 1\} \subset \mathbb{R}$
    and $b = 1/3$ ($\mathbf{s} = (2, 1)$, $\|\mathbf{s}\|_1 = 3$), the stated formula evaluates to $3$,
    yet every $G \in \mathcal{M}_{\mathcal{A}}(\{1/3\})$ satisfies $|V(G)| \ge 4$.
  - `Papers.arxiv_2502_03288.theorem1_uncovered_base_counterexample`: for
    $\mathcal{A} = \{(0,0), (1,0), (0,1)\} \subset \mathbb{R}^2$ and $\mathcal{B} = \{(1/2, 0)\}$,
    the minimal affinely independent support $\mathcal{C} = \{(0,0), (1,0)\}$ has $\mathbf{s} = (1, 1)$
    (a power of $2$), giving $\nu_{\mathcal{A}}(\mathcal{B}) = 3$, yet every $G \in \mathcal{M}_{\mathcal{A}}(\mathcal{B})$
    satisfies $|V(G)| \ge 4$.
- **Adjusted formulations**:
  - `Papers.arxiv_2502_03288.exists_reducedMediatedGraph_simplex_bound` and
    `Papers.arxiv_2502_03288.exists_reducedMediatedGraph_simplex_bound_of_barycentric`:
    establishes existence of a reduced mediated graph with
    $|V| \le \sum_{\mathbf{a} \in \mathcal{A}} |\Omega(s_{\mathbf{a}})| + |\Omega(2^{\lceil \log_2 \|\mathbf{s}\|_1 \rceil} - \|\mathbf{s}\|_1)| + |\mathcal{A}| - 1$
    (and `Papers.arxiv_2502_03288.exists_reducedMediatedGraph_simplex_pow_two` recovers the paper's
    bound when $\|\mathbf{s}\|_1 = 2^m$).
  - `Papers.arxiv_2502_03288.exists_reducedMediatedGraph_upperBound`,
    `Papers.arxiv_2502_03288.minMediatedGraph_card_le_repNu`, and
    `Papers.arxiv_2502_03288.minReducedMediatedGraph_card_le_repNu`:
    assuming every $\mathbf{b} \in \mathcal{B}$ is a rational convex combination of $\mathcal{A}$,
    establishes $|V| \le \tilde{\nu}_{\mathcal{A}}(\mathcal{B}) := |\mathcal{A}| + \sum_{\mathbf{b} \in \mathcal{B}} \mathrm{repPointCost}(\mathcal{A}, \mathbf{b})$.

### 2. Theorem 4 (`theo:connected`) and Corollary 1

- **Location**: `mediated_arxiv.tex:377-401`.
- **Note**: In the proof of Theorem 4, the induced subgraph on
  $V'' = \{\mathbf{v} \in V : \text{there exists a path from }\mathcal{B}\text{ to }\mathbf{v}\}$
  need not contain all base points $\mathcal{A}$ if some $\mathbf{a} \in \mathcal{A} \setminus \mathcal{B}$
  is unreachable from $\mathcal{B}$. Isolated base points in $\mathcal{A} \setminus \mathcal{B}$ create
  additional weak connected components and have indegree $0$, falsifying both the literal bound
  $\le |\mathcal{B}|$ weak connected components (Theorem 4) and $\deg^-(\mathbf{v}) \ge 1$ for all
  $\mathbf{v} \in V \setminus \mathcal{B}$ (Corollary 1).
- **Verified counterexamples**:
  - `Papers.arxiv_2502_03288.not_literal_theorem3_connected` and
    `Papers.arxiv_2502_03288.not_literal_corollary1_inDeg` (via `Papers.arxiv_2502_03288.erratum2Graph`):
    for $\mathcal{A} = \{(0,0), (2,0), (0,2)\}$ and $\mathcal{B} = \{(1,0)\}$ (on $\mathbb{R}^2$ or $\mathbb{Z}^2$),
    the $4$-vertex reduced mediated graph with $(1,0) \to \{(0,0), (2,0)\}$ and isolated $(0,2)$ is
    minimal (`IsMinMediatedGraph` and `IsMinReducedMediatedGraph`), yet has $2 > 1 = |\mathcal{B}|$
    weak connected components and $\deg^-(0,2) = 0$.
- **Adjusted formulations**:
  - *General case* (no extra hypotheses on $\mathcal{A}, \mathcal{B}$):
    `Papers.arxiv_2502_03288.isMinMediatedGraph_reachable_of_not_mem_base` shows every
    $\mathbf{v} \in V \setminus \mathcal{A}$ is reachable from $\mathcal{B}$;
    `Papers.arxiv_2502_03288.isMinMediatedGraph_inDeg_pos_of_not_mem_union` establishes
    $\deg^-(\mathbf{v}) \ge 1$ for all $\mathbf{v} \in V \setminus (\mathcal{A} \cup \mathcal{B})$;
    and `Papers.arxiv_2502_03288.isMinMediatedGraph_weakComponentCount_le_add` bounds the weak
    component count by $|\mathcal{B}|$ plus the number of base vertices in $\mathcal{A} \setminus \mathcal{B}$
    with no incoming arc from $V \setminus \mathcal{A}$.
  - *Interior-point hypothesis*:
    `Papers.arxiv_2502_03288.isMinMediatedGraph_weakComponentCount_le_of_openSimplex` and
    `Papers.arxiv_2502_03288.isMinMediatedGraph_inDeg_pos_of_openSimplex` restore the exact
    conclusions of Theorem 4 ($\le |\mathcal{B}|$ weak connected components) and Corollary 1
    ($\deg^-(\mathbf{v}) \ge 1$ for all $\mathbf{v} \in V \setminus \mathcal{B}$) whenever
    $\mathcal{A}$ is affinely independent and $\mathcal{B} \cap \mathrm{conv}(\mathcal{A})^\circ \neq \emptyset$.

### 3. Theorem 5 (`th:continuous`, `(C-MinMGP)`)

- **Location**: `mediated_arxiv.tex:425-445`.
- **Note**:
  1. *Insufficient big-$M$ constant*: The parameter $\Delta := \max\{\|\mathbf{a}\|_\infty : \mathbf{a} \in \mathcal{A}\}$
     in constraints `(c:4)`–`(c:5)` is too small when $\mathcal{A}$ contains points of opposite signs.
     When $y_{vw} = 0$ and $y_{vu} = 1$, $2 - y_{vw} - y_{vu} = 1$, while
     $|2 x_v - (x_w + x_u)| = |(2 x_v - x_u) - x_w|$ can reach $\mathrm{diam}_\infty(\mathcal{A})$,
     which can be as large as $2 \max_{\mathbf{a} \in \mathcal{A}} \|\mathbf{a}\|_\infty$.
  2. *Index-set cardinality and rationality*: Theorem 5 also inherits the rationality hypothesis and
     repaired upper bound $\tilde{\nu}_{\mathcal{A}}(\mathcal{B})$ from Note 1.
- **Counterexample**:
  - `Papers.arxiv_2502_03288.cMinMGP_bigM_counterexample`: for $\mathcal{A} = \{-1, 1\} \subset \mathbb{R}$
    and $\mathcal{B} = \{1/2\}$, $\Delta = \max_{\mathbf{a} \in \mathcal{A}} \|\mathbf{a}\|_\infty = 1$,
    a $4$-vertex minimal reduced mediated graph exists, yet `(C-MinMGP)` with $\Delta = 1$ is strictly
    infeasible for every finite index set $\mathcal{V} \supseteq \mathcal{A} \cup \mathcal{B}$ and
    every tolerance $\varepsilon > 0$.
- **Formalization**:
  - `Papers.arxiv_2502_03288.exists_cMinMGP_of_reducedMediatedGraph` and
    `Papers.arxiv_2502_03288.theorem4_cMinMGP_exact`: with $\Delta \ge \mathrm{diam}_\infty(\mathcal{A})$
    (for instance $\Delta = 2 \max_{\mathbf{a} \in \mathcal{A}} \|\mathbf{a}\|_\infty$, proved sufficient
    in `linfDiam_le_two_mul_linfMaxNorm`), $|\mathcal{V}| \ge \tilde{\nu}_{\mathcal{A}}(\mathcal{B})$,
    and every $\mathbf{b} \in \mathcal{B}$ a rational convex combination of $\mathcal{A}$, `(C-MinMGP)`
    is feasible and its optimal solutions induce exactly minimal reduced mediated graphs for all
    sufficiently small $\varepsilon > 0$.

### 4. Corollary 3 (`th:sossonc`)

- **Location**: `mediated_arxiv.tex:662-668`.
- **Note**:
  1. *Unrestricted $\mathbb{Z}^d$ vs. even-children $(2\mathbb{Z})^d$ mediated graphs*: Corollary 3
     applies `(D-MaxMGP)` on $\mathbb{Z}^d$ (which permits odd-coordinate children), whereas the SOS
     characterization of Iliman–de Wolff (2016, Theorem 5.2) and Hartzer et al. (2022, Theorem 3.9)
     requires *even-children* mediated graphs ($\delta^+(\mathbf{v}) \subset (2\mathbb{Z})^d$).
  2. *Multi-circuit SONC necessity*: Even after restricting `(D-MaxMGP)` to even children, the
     "only if" direction holds for a single nonnegative circuit polynomial ($|\mathcal{B}| = 1$),
     not for an arbitrary multi-circuit SONC polynomial supported on $\mathcal{A} \cup \mathcal{B}$
     with $|\mathcal{B}| \ge 2$, because positive even-exponent circuit terms can absorb negative
     cross terms in a sum of squares.
- **Verified counterexamples**:
  - `Papers.arxiv_2502_03288.motzkin_counterexample_unrestricted`: for
    $\mathcal{A} = \{(0,0), (4,2), (2,4)\}$ and $\mathbf{b} = (2,2)$, the Motzkin polynomial
    $M(x, y) = 1 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2$ is a nonnegative circuit polynomial and $(2,2)$
    belongs to an unrestricted $\mathbb{Z}^2$-mediated graph for $\mathcal{A}$ (so $x^*_{(2,2)} = 1$
    in unrestricted `(D-MaxMGP)`), yet $M$ is not a sum of squares.
  - `Papers.arxiv_2502_03288.multicircuit_sonc_counterexample`: for
    $\mathcal{A} = \{(0,0), (4,2), (2,4)\}$ and $\mathcal{B} = \{(1,1), (2,2)\}$, the two-circuit
    SONC polynomial
    $f(x, y) = 3 + x^4 y^2 + x^2 y^4 + 2 x^2 y^2 - 2 x y = (x y - 1)^2 + (\sqrt{2})^2 + (x y)^2 + (x^2 y)^2 + (x y^2)^2$
    is a sum of squares, yet $(1,1) \notin (2\mathbb{Z})^2$ and $(1,1)$ does not belong to the
    maximal even-children $\mathcal{A}$-mediated set $\overline{\mathcal{A}}$.
- **Adjusted formulations**:
  - `Papers.arxiv_2502_03288.single_circuit_isSumSq_iff` and
    `Papers.arxiv_2502_03288.corollary3_single_circuit_iff_dMaxMGPEven`: proves the full
    "if and only if" characterization for any single nonnegative circuit polynomial ($|\mathcal{B}| = 1$)
    in terms of the optimal solution of the even-children ILP `(D-MaxMGP-even)`.
  - `Papers.arxiv_2502_03288.sonc_isSumSq_of_mem_maxEvenMediatedSet` and
    `Papers.arxiv_2502_03288.corollary3_sonc_of_dMaxMGPEven`: proves the sufficiency ($\Leftarrow$)
    direction for arbitrary finite $\mathcal{B}$.

### 5. Minor Typographical Corrections Noted in Optimization Formulations

- **Remark 2.2 (`remark:allmin`, `mediated_arxiv.tex:555-559`)**: The no-good cut is printed as
  $\sum_{\mathbf{v}, \mathbf{w} \in \mathcal{V}} y_{\mathbf{v}\mathbf{w}} \le |A_{(k)}| - 1$.
  Since every reduced mediated graph of minimum cardinality $\nu$ has the same total number of arcs
  $2(\nu - |\mathcal{A}|)$ (`Papers.arxiv_2502_03288.sum_arcs_eq_two_mul_nonbase`), the sum
  must be restricted to $(\mathbf{v}, \mathbf{w}) \in A_{(k)}$, as proved in
  `Papers.arxiv_2502_03288.nogood_cut_exact`.
- **Theorem 9 (`th:max_discrete`, `mediated_arxiv.tex:642, 647`)**: Constraint `(maxmg:c1)` prints
  $x_{\mathbf{v}}$ instead of $x_{\mathbf{w}}$ on the right-hand side, and `(maxmg:c6)` retains
  $\mathcal{A} \cup \mathcal{B}$ from Theorem 6 although $\mathcal{B}$ is not present in Theorem 9.
  Both are corrected to $x_{\mathbf{w}}$ and $\mathcal{A}$ in
  `Papers.arxiv_2502_03288.IsDMaxMGPFeasible` and `Papers.arxiv_2502_03288.theorem8_dMaxMGP_exact`.
- **GPCP-to-SOCP reformulation (`mediated_arxiv.tex:488-493`)**: Two minor display corrections are
  applied in `Papers.arxiv_2502_03288.gpcp_iff_socp_reformulation`: (i) at line 488, the sum
  $\sum_{j=1}^d t_j \le \eta_{\beta_{\alpha}}$ is indexed up to $n$ (the dimension of $\mathbf{x}$,
  matching $t_1, \dots, t_n$ in line 489); and (ii) at line 489, the equality
  $\xi_{j\beta_p} = x_j$ paired with $\mathbf{x} \in \mathbb{R}^n$ (line 477) and $\Xi \ge 0$
  (line 493) is infeasible whenever $x_j < 0$, so it is stated as $\xi_{j\beta_p} = |x_j|$ (which
  coincides with $x_j$ on $\mathbb{R}_+^n$ and matches the $\|\mathbf{x}\|_p$ constraint on all of
  $\mathbb{R}^n$).

## Source & Attribution

- **Title**: *Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization*
- **Author(s)**: Víctor Blanco, Miguel Martínez-Antón
- **Copyright**: Copyright © 2025 Víctor Blanco, Miguel Martínez-Antón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03288 (`arXiv:2502.03288v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2502_03288` and are re-exported by
[`Papers/arxiv_2502_03288.lean`](Papers/arxiv_2502_03288/).

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Finite geometric digraphs (`GeoDigraph` on `Digraph (Fin d → ℝ)`), lattices $\mathbb{Z}^d$ and $(2\mathbb{Z})^d$, Definition 1.1 (`IsMediatedGraph`), Remark 1.1 (`IsReducedMediatedGraph`), even-children mediated graphs, cardinality partial order (`mediatedLe`), Definitions 2.1–2.2 (`IsMinMediatedGraph`, `IsMaxMediatedGraph`, mediated sets), Definition 1.2 (`binarySupport`), open simplex, and rational barycentric weights. |
| `Properties.lean` | Outdegree-$2$/$0$ reduction (Remark 1.1), Properties 1.1(i)–(iv) (domain monotonicity, base monotonicity, $\mathcal{M}_\emptyset = \{(\emptyset, \emptyset)\}$, closure under union), and Example 1.1 (the $7$-vertex $\mathbb{R}^2$ and $10$-vertex $\mathbb{Z}^2$ mediated graphs). |
| `Laplacian.lean` | Property 1.1(vii) (invertibility and entrywise nonnegativity of $(L^+(G)_{V \setminus \mathcal{A}})^{-1}$), explicit Laplacian barycentric weights, Property 1.1(v) ($V \subseteq \mathrm{conv}(\mathcal{A})$), Property 1.1(vi) ($\deg^-(a) \ge 1$ under affine independence and strict interior intersection), rationality of mediated vertices, and finiteness of $\mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^d$. |
| `PowersReznick.lean` | Self-contained proof of Theorem 3 (Powers–Reznick 2021): for affinely independent $\mathcal{A} \subset (2\mathbb{Z})^d$ and $k \ge \max\{2, |\mathcal{A}| - 2\}$, $\mathrm{conv}(k\mathcal{A}) \cap \mathbb{Z}^d$ carries an even-children $(k\mathcal{A})$-mediated graph. |
| `ExistenceBounds.lean` | Binary support identities, Note 1 counterexamples (`lemma1_irrational_counterexample`, `lemma1_binary_support_counterexample`, `theorem1_uncovered_base_counterexample`), sharp amended Lemma 1, Theorem 2, and Corollary 2 (`exists_reducedMediatedGraph_simplex_bound`, `exists_reducedMediatedGraph_upperBound`, `minMediatedGraph_card_le_repNu`), and Example 1.2. |
| `MinimalMaximal.lean` | Cardinality partial order properties, Note 2 counterexamples (`not_literal_theorem3_connected`, `not_literal_corollary1_inDeg`), sharp amended Theorem 4 and Corollary 1 (both general and interior-point forms), and Theorem 8 (equivalence, uniqueness, and lattice existence of maximal mediated graphs and sets, including the even-children variant). |
| `CircuitSOS.lean` | Multivariate circuit polynomials in `MvPolynomial (Fin d) ℝ`, circuit numbers, unique global minimizers, nonnegativity characterization (Iliman–de Wolff 2016), and explicit SOBS decompositions (Theorem 7 Parts 1–2 and SONC corollary). |
| `CircuitCounterexamples.lean` | Self-contained proof of the single-circuit SOS characterization (`single_circuit_isSumSq_iff`, Iliman–de Wolff 2016 / Hartzer et al. 2022), Note 4 counterexamples (`motzkin_counterexample_unrestricted`, `multicircuit_sonc_counterexample`), and sharp amended Corollary 3 (`sonc_isSumSq_of_mem_maxEvenMediatedSet`). |
| `ContinuousOptimization.lean` | `(C-MinMGP)` MILP formulation, Note 3 big-$M$ counterexample (`cMinMGP_bigM_counterexample`), and sharp amended Theorem 5 (`theorem4_cMinMGP_exact`). |
| `GpcpSocp.lean` | Mediated geometric mean inequality (`mediated_geom_mean_le`, `mediated_geom_mean_achieve`), exact GPCP-to-SOCP extended reformulation (`gpcp_iff_socp_reformulation`), and SOCP constraint count (`gpcp_socp_constraint_count`). |
| `DiscreteOptimization.lean` | `(D-MinMGP)` ILP formulation and Theorem 6 (`theorem5_dMinMGP_exact`), redundancy/aggregation remarks, Remark 2.2 no-good cut (`nogood_cut_exact`), `(D-MaxMGP)` and Theorem 9 (`theorem8_dMaxMGP_exact`), and the even-children ILP bridge to amended Corollary 3 (`corollary3_single_circuit_iff_dMaxMGPEven`, `corollary3_sonc_of_dMaxMGPEven`). |
| `Example21.lean` | Verification of the five $10$-vertex $\mathbb{Z}^2$-mediated graphs of Example 2.1 (`MMG_1.tex`–`MMG_5.tex`), pairwise distinctness, and reflection symmetries across $x_1 = x_2$. |

## Main Results Correspondence

| Paper Result | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Definition 1.1 (`def:mg`) | `IsMediatedGraph` | Formalized |
| Remark 1.1 (`rem:1`) | `exists_reduced_of_isMediatedGraph` | Proved |
| Example 1.1 (`fig:ejemplomg`) | `example1ContinuousGraph_spec`, `example1DiscreteGraph_spec` | Proved |
| Properties 1.1(i)–(vii) (`prop:prop`) | `isMediatedGraph_mono_domain`, `isMediatedGraph_mono_base`, `isMediatedGraph_empty_iff`, `isMediatedGraph_union`, `isMediatedGraph_vertices_subset_convexHull`, `isMediatedGraph_inDeg_pos_of_openSimplex`, `laplacianSubmatrix_isUnit`, `laplacianSubmatrix_inv_nonneg` | Proved |
| Definition 1.2 (Binary Support) | `binarySupport`, `sum_two_pow_binarySupport` | Formalized |
| Lemma 1 (`lemma:wang`) | `lemma1_irrational_counterexample`, `lemma1_binary_support_counterexample`, `exists_reducedMediatedGraph_simplex_bound_of_barycentric`, `exists_reducedMediatedGraph_simplex_pow_two` | Repaired (see `## Formalization Notes`) |
| Theorem 2 (`theo:ub`) & Corollary 2 (`coro:ub`) | `theorem1_uncovered_base_counterexample`, `exists_reducedMediatedGraph_upperBound`, `minMediatedGraph_card_le_repNu` | Repaired (see `## Formalization Notes`) |
| Example 1.2 | `example2_mediatedFamily_empty` | Proved |
| Theorem 3 (Powers–Reznick 2021) | `powers_reznick_dilate` | Proved |
| Definition 2.1 & Partial Order | `IsMinMediatedGraph`, `mediatedLe_refl`, `mediatedLe_trans`, `mediatedLe_antisymm`, `isMinMediatedGraph_iff_minimal` | Proved |
| Theorem 4 (`theo:connected`) & Corollary 1 | `not_literal_theorem3_connected`, `not_literal_corollary1_inDeg`, `isMinMediatedGraph_weakComponentCount_le_add`, `isMinMediatedGraph_inDeg_pos_of_not_mem_union`, `isMinMediatedGraph_weakComponentCount_le_of_openSimplex`, `isMinMediatedGraph_inDeg_pos_of_openSimplex` | Repaired (see `## Formalization Notes`) |
| Theorem 5 (`th:continuous`, `(C-MinMGP)`) | `cMinMGP_bigM_counterexample`, `theorem4_cMinMGP_exact` | Repaired (see `## Formalization Notes`) |
| GPCP-to-SOCP Reformulation | `gpcp_iff_socp_reformulation`, `gpcp_socp_constraint_count` | Proved |
| Theorem 6 (`th:discrete`, `(D-MinMGP)`) & Remarks | `theorem5_dMinMGP_exact`, `dMinMGP_c1_of_c5`, `dMinMGP_c2_iff_aggregated`, `nogood_cut_exact` | Proved |
| Example 2.1 (`ex:listMinMG`) | `example21_all_valid`, `example21_pairwise_distinct`, `example21_symmetries` | Proved |
| Theorem 7 (`the:sobs`) | `theorem6_sobs_not_even`, `theorem6_sobs_even`, `sonc_isSumSq_of_mediatedGraph` | Proved |
| Definition 2.2 & Theorem 8 (`theo:maximal`) | `IsMaxMediatedGraph`, `isMaxMediatedGraph_iff_isMaxMediatedSet`, `isMaxMediatedGraph_vertices_eq`, `exists_isMaxMediatedGraph_of_subset_intLattice` | Proved |
| Theorem 9 (`th:max_discrete`, `(D-MaxMGP)`) | `theorem8_dMaxMGP_exact`, `dMaxMGPEven_exact` | Proved (with typo notes in `## Formalization Notes`) |
| Corollary 3 (`th:sossonc`) | `motzkin_counterexample_unrestricted`, `multicircuit_sonc_counterexample`, `single_circuit_isSumSq_iff`, `corollary3_single_circuit_iff_dMaxMGPEven`, `corollary3_sonc_of_dMaxMGPEven` | Repaired (see `## Formalization Notes`) |
