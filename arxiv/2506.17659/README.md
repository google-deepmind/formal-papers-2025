# Coloring Outside the Lines: Spectral Bounds for Generalized Hypergraph Colorings (`arXiv:2506.17659`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lies Beers and Raffaella Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"* (`arXiv:2506.17659`, *Linear Algebra and its Applications*, DOI: `10.1016/j.laa.2026.02.026`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Lies Beers and Raffaella Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"* (`arXiv:2506.17659`, DOI: `10.1016/j.laa.2026.02.026`, `hypergraphs.tex`), together with the corresponding compiling counterexamples in `Papers/arxiv_2506_17659/Errata.lean` and the amended hypotheses proved in the formalization.

---

### 1. Remark 2.20 (`hypergraphs.tex`, lines 359–361) — Connectedness required for $\lambda_N = \max_{e \in E} \lvert e \rvert \implies c$-uniformity

- **Compiled statement (`arXiv:2506.17659`, lines 359–361)**: If $\Gamma$ is an oriented hypergraph in which all vertices are inputs in all edges they belong to, then by Proposition 2.18 its largest eigenvalue $\lambda_N$ equals $\max_{e \in E} \lvert e \rvert$ if and only if $\Gamma$ is $c$-uniform.
- **Note**: Proposition 2.18 assumes $\Gamma$ is connected, whereas Remark 2.20 drops connectedness (and immediately discusses multiple connected components in the next sentence). By Remark 2.11, the spectrum of a disconnected hypergraph is the union of the spectra of its connected components, so a single uniform component realizing the maximum edge size suffices for $\lambda_N = \max_{e \in E} \lvert e \rvert$ even when other components have smaller edges.
- **Counterexample (`Papers.arxiv_2506_17659.errata_rmk_lambdaN_disconnected`)**: On $V = \mathrm{Fin}\,5$, the all-input hypergraph with two disjoint edges $\{0, 1\}$ (size $2$) and $\{2, 3, 4\}$ (size $3$) has positive vertex degrees (`∀ v, 0 < Γ.degree v`), nonempty edges, and $\lambda_5 = 3 = \max_{e \in E} \lvert e \rvert$, yet is not $c$-uniform for any $c$.
- **Repair (`Papers.arxiv_2506_17659.rmk_lambdaN_eq_uniform`)**: Retain `Γ.IsConnected` (together with `Γ.edgeFinset.Nonempty` and `Γ.HasNonemptyEdges`) for the characterization $\lambda_N = \max_{e \in E} \lvert e \rvert \iff \exists c,\, \Gamma.\mathrm{IsUniform}\,c$; the multiplicity and componentwise-constant eigenspace statements (`Papers.arxiv_2506_17659.rmk_lambdaN_eq_uniform_multiplicity`) hold for arbitrary finite unoriented $c$-uniform hypergraphs with positive vertex degrees without connectedness.

---

### 2. Theorem 4.9 (`hypergraphs.tex`, lines 1025–1031) — Non-sharpness of $\chi^{q\text{-}\mathrm{t}} \ge (c - \lambda_1)/(q + 1 - \lambda_1)$ on $[(c - 1)/2, c - 1)$

- **Compiled statement (`arXiv:2506.17659`, lines 1025–1031)**: For $c \ge 2$ and $q \in [0, c - 1]$, $\chi^{q\text{-}\mathrm{t}} \ge \frac{c - \lambda_1}{q + 1 - \lambda_1}$. *"Furthermore, the bound is sharp."* The proof (line 1051) cites Theorem 4.3, which establishes sharpness at $q = d - 1$ only when $d \mid c$.
- **Note**: Whenever $q \in \bigl[\frac{c - 1}{2}, c - 1\bigr)$ (for example, $c = 3$ and $q = 1$), no $c$-uniform unoriented hypergraph with positive vertex degrees can attain equality:
  1. Since $q < c - 1$ and $\Gamma$ has a vertex of positive degree, $1$-coloring is not $q$-tailored, so $\chi^{q\text{-}\mathrm{t}}(\Gamma) \ge 2$.
  2. Since $\Gamma$ is unoriented and $c$-uniform ($c \ge 2$) with positive degrees, $\lambda_N = c > 1$, hence $A(\Gamma) \neq \mathbf{0}$ and $0 \le \lambda_1 < 1$.
  3. Because $q \ge \frac{c - 1}{2}$ and $\lambda_1 < 1$, we have $c - \lambda_1 < 2(q + 1 - \lambda_1)$, so $\frac{c - \lambda_1}{q + 1 - \lambda_1} < 2 \le \chi^{q\text{-}\mathrm{t}}(\Gamma)$.
- **Counterexamples (`Papers.arxiv_2506_17659.errata_thm_q_tailored_not_sharp_interval`, `errata_thm_q_tailored_not_sharp_three_one`)**: Proven universally across all nonempty finite unoriented $c$-uniform hypergraphs with positive vertex degrees for every $q \in \bigl[\frac{c - 1}{2}, c - 1\bigr)$, and instantiated at $c = 3, q = 1$ (`errata_thm_q_tailored_three_one_witness`).
- **Repair (`Papers.arxiv_2506_17659.thm_q_tailored`, `thm_q_tailored_sharp_top`, `thm_q_tailored_sharp_div`)**: Prove the lower bound unconditionally for all $q \in [0, c - 1]$, and prove sharpness explicitly at $q = c - 1$ (on every such $\Gamma$, where $\chi^{(c-1)\text{-}\mathrm{t}} = 1$) and at $q = d - 1$ whenever $1 \le d \le c - 1$ and $d \mid c$ (attained on `hyperflower c 2 1` with $\lambda_1 = 0$ and $\chi^{(d-1)\text{-}\mathrm{t}} = c / d$).

---

### 3. Corollary 4.10 (`hypergraphs.tex`, lines 1054–1063) — Boundary case $q = c - 1$ ($\chi^{q\text{-}\mathrm{t}} = 1$)

- **Compiled statement (`arXiv:2506.17659`, lines 1054–1063)**: Under the standing assumptions of Section 4.2 ($q \in [0, c - 1]$), if the bound in Theorem 4.9 holds with equality, then $\sum_{w \in V_i} \lvert A_{v,w} \rvert = q \deg v$ for all $v \in V_i$, and the functions $g_{ij}$ (Definition 3.4) are eigenfunctions with eigenvalue $\lambda_1 = \frac{(q + 1)\chi^{q\text{-}\mathrm{t}} - c}{\chi^{q\text{-}\mathrm{t}} - 1}$.
- **Note**: At the endpoint $q = c - 1$, every nonempty unoriented $c$-uniform hypergraph with positive vertex degrees satisfies $\chi^{(c-1)\text{-}\mathrm{t}} = 1 = \frac{c - \lambda_1}{(c - 1) + 1 - \lambda_1}$, so Theorem 4.9 holds with equality regardless of $\lambda_1 \in [0, 1)$. However, $\chi^{(c-1)\text{-}\mathrm{t}} - 1 = 0$: there are no pairs of distinct color classes $i \neq j$, and the fraction $\frac{(q + 1)\chi^{q\text{-}\mathrm{t}} - c}{\chi^{q\text{-}\mathrm{t}} - 1}$ becomes $\frac{0}{0}$ (which does not determine $\lambda_1$, e.g. when $\lambda_1 > 0$).
- **Counterexamples (`Papers.arxiv_2506_17659.errata_cor_q_tailored_boundary`, `errata_cor_q_tailored_exAZero_underlying`)**: Verified on `hyperflower 3 2 1` and on `exAZero.underlying` ($c = 3, q = 2$, where $\lambda_1 = \frac{1}{3} > 0$).
- **Repair (`Papers.arxiv_2506_17659.cor_q_tailored_sum_eq`, `cor_q_tailored`)**: Prove the degree-weighted sum identity $\sum_{w : \mathrm{col}(w) = \mathrm{col}(v)} \lvert A_{v,w} \rvert = q \deg v$ for all $q \in [0, c - 1]$, and restrict the distinct-pair $g_{ij}$ eigenfunction and $\lambda_1 = \frac{(q + 1)\chi^{q\text{-}\mathrm{t}} - c}{\chi^{q\text{-}\mathrm{t}} - 1}$ conclusions to $q \in [0, c - 1)$ (where $\chi^{q\text{-}\mathrm{t}} \ge 2$).

---

### 4. Theorem 5.4 (`hypergraphs.tex`, lines 1142–1144) — Regularity fails at $d = 0$

- **Compiled statement (`arXiv:2506.17659`, lines 1142–1144)**: Let $d \ge 0$ and let $G$ be a graph for which the normalized Laplacian $d$-improper coloring bound $\chi^d \ge \frac{\lambda_N}{\lambda_N - 1 + d / \overline{\deg}}$ (Theorem 5.3) is attained with equality. Then $G$ must be a regular graph.
- **Note**: In the final step of the proof (lines 1178–1180), the identity $0 = d \cdot \chi^d \bigl(1 - \frac{\deg v}{\overline{\deg}}\bigr)$ is divided by $d \cdot \chi^d$ to conclude $\deg v = \overline{\deg}$. When $d = 0$, this equation is $0 = 0$ and imposes no constraint on vertex degrees: every nonempty bipartite graph with at least one edge has $\chi^0 = \chi = 2$ and $\lambda_N = 2$, so $\frac{\lambda_N}{\lambda_N - 1 + 0 / \overline{\deg}} = \frac{2}{2 - 1} = 2 = \chi^0$ holds whether or not $G$ is regular.
- **Counterexample (`Papers.arxiv_2506_17659.errata_thm_d_improperequality_zero`)**: The $3$-vertex path graph $P_3$ (`SimpleGraph.pathGraph 3`) satisfies $P_3 \neq \bot$, $\chi^0(P_3) = 2$, and $\lambda_3(P_3) = 2$, attaining equality $2 = \frac{2}{2 - 1 + 0 / \overline{\deg}}$, yet $P_3$ is not regular ($\deg(0) = 1 \neq 2 = \deg(1)$).
- **Repair (`Papers.arxiv_2506_17659.isRegular_of_beersMulas_improper_eq`)**: Require $1 \le d$ (alongside $G \neq \bot$).

---

### 5. Remark 6.6 (`hypergraphs.tex`, lines 1312–1315) — Missing $\mu_1 = 0$ and equality hypotheses for $m_\Gamma(0) \ge N + \chi' - 1 - M$

- **Compiled statement (`arXiv:2506.17659`, lines 1312–1315)**: Let $\Gamma$ be a $c$-uniform hypergraph in which all vertices are inputs in all edges they belong to. *"However, if $M < N + \chi' - 1$, then $0$ is an eigenvalue of $L$ with multiplicity at least $N + \chi' - 1 - M$."*
- **Note**: Combining $m_V(0) - m_E(0) = N - M$ (Remark 6.2) with $m_E(0) \ge \chi' - 1$ yields $m_V(0) \ge N + \chi' - 1 - M$, but $m_E(0) \ge \chi' - 1$ comes from Case 1 of Proposition 6.5, which holds only when $\mu_1 = 0$ and equality holds in Theorem 6.4. Without those hypotheses, $L^1$ and $L$ need not have $0$ as an eigenvalue even when $M < N + \chi' - 1$.
- **Counterexample (`Papers.arxiv_2506_17659.errata_rmk_edgecoloring_zero_multiplicity`)**: On the $2$-uniform all-input triangle `completeEquipartiteUniform 2 1 3` ($K_3^+$ on $N = 3$ vertices and $M = 3$ pairwise-intersecting edges), every vertex has degree $2 > 0$ and $\chi' = 3$, so $M = 3 < 5 = N + \chi' - 1$ and $N + \chi' - 1 - M = 2$, yet the normalized Laplacian spectrum is $\bigl\{2^{(1)}, \bigl(\frac{1}{2}\bigr)^{(2)}\bigr\}$, giving $m_\Gamma(0) = 0$.
- **Repair (`Papers.arxiv_2506_17659.rmk_edgecoloring_lapMultiplicity_zero_ge`)**: Assume $\mu_1 = 0$ and equality $\chi' = \frac{c - \mu_1}{c / \overline{\deg} - \mu_1}$ in Theorem 6.4, under which $m_E(0) \ge \chi' - 1$ and hence $m_V(0) \ge N + \chi' - 1 - M$ (realized non-vacuously on `completeEquipartiteUniform 3 2 3` in `Papers.arxiv_2506_17659.rmk_edgecoloring_zero_witness`).

## Source & Attribution

- **Title**: *Coloring outside the lines: Spectral bounds for generalized hypergraph colorings*
- **Author(s)**: Lies Beers, Raffaella Mulas
- **Copyright**: Copyright © 2026 Lies Beers, Raffaella Mulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17659 (`arXiv:2506.17659v2`); DOI: https://doi.org/10.1016/j.laa.2026.02.026; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4, including repaired hypotheses and counterexamples for minor statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, proposition, theorem, corollary, and proof across Sections 2–6 of `hypergraphs.tex` (including Bilu's 2006 adjacency spectral bound for $d$-improper graph colorings, Mulas's 2021 largest-eigenvalue bound and sharpness characterization, Jost–Mulas vertex–edge Laplacian zero-multiplicity duality, and Andreotti–Mulas hyperflower and complete multipartite spectra) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s, **zero** external `megatheorem` axioms, and **zero** unproved conjecture or preprint hypotheses.

Reusable paper-independent foundations for oriented hypergraphs, standard hypergraph colorings, hypergraph Laplacians and Rayleigh quotients, hypergraph spectral theory, and Bilu's adjacency spectral bound for improper graph colorings live in `PaperLib`:

- `PaperLib.Combinatorics.Hypergraph.Oriented`
- `PaperLib.Combinatorics.Hypergraph.OrientedColoring`
- `PaperLib.Combinatorics.Hypergraph.OrientedMatrix`
- `PaperLib.Combinatorics.Hypergraph.OrientedSpectrum`
- `PaperLib.Combinatorics.SpectralGraph.ImproperBound`

All paper-specific definitions (`q`-tailored colorings), theorems, Rayleigh-quotient proofs, sharpness families, equality characterizations, and counterexamples live inside `namespace Papers.arxiv_2506_17659` and are exported via `Papers/arxiv_2506_17659.lean`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_17659/Defs.lean` | §§2.2, 3, 4, 6 | Color-class test functions `crossAdjSum` (Eq. (10)), `colorPairRestrict` (Eq. (11)), `colorDiffIndicator` (Definition 3.4), `edgeColorDiffIndicator` (§6), linear independence, and $q$-tailored coloring invariants `IsQTailoredColoring` / `qTailoredChromNum` (Definition 2.24) |
| `Papers/arxiv_2506_17659/Background.lean` | §§2.1–2.2 | Normalized Laplacian off-diagonal formula, component spectrum decomposition (Remark 2.11), Example 2.13 (`Fin 4` non-bipartite $A = \mathbf{0}$ hypergraph), Remark 2.14 dichotomy, Rayleigh quotients and Courant–Fischer min–max (Theorem 2.16), Mulas bound (Proposition 2.18), bipartite isospectrality (Proposition 2.19), Remark 2.20, and coloring reductions |
| `Papers/arxiv_2506_17659/StrongColoring.lean` | §3.1 | Convention 1, Rayleigh-quotient proof of the Abiad–Mulas–Zhang strong coloring bound (Theorem 3.1), and sharpness eigenspace characterizations (Propositions 3.2 and 3.3) |
| `Papers/arxiv_2506_17659/UniformStrongColoring.lean` | §3.2 | Unoriented $c$-uniform specialization (Corollary 3.5), hyperflower spectrum and sharpness (Example 3.6), complete equipartite $c$-uniform spectrum (Proposition 3.8) and sharpness corollary (Corollary 3.9) |
| `Papers/arxiv_2506_17659/DProperColoring.lean` | §4.1 (Part 1) | Trivial bound $\chi_d \ge c / d$ (Remark 4.2), spectral lower bound $\chi_d \ge (c - \lambda_1)/(d - \lambda_1)$ and sharpness $\iff d \mid c$ (Theorem 4.3), Figure 4 witness $H^9_{3,2}$ |
| `Papers/arxiv_2506_17659/DProperEquality.lean` | §4.1 (Part 2) | Eigenfunction characterization for $m$-uniform intersections (Theorem 4.4), equality structure for $d$-proper colorings (Corollary 4.5), and $m = 1$ strong-coloring specializations (Theorem 4.6, Corollary 4.7) |
| `Papers/arxiv_2506_17659/QTailoredColoring.lean` | §4.2 | Spectral lower bound $\chi^{q\text{-}\mathrm{t}} \ge (c - \lambda_1)/(q + 1 - \lambda_1)$ and sharpness regimes (Theorem 4.9), equality sum identity and eigenfunction characterization (Corollary 4.10) |
| `Papers/arxiv_2506_17659/ImproperColoring.lean` | §5 (Part 1) | Reductions at $d = 0$ and on $k$-regular graphs (Remark 5.1), Bilu's adjacency bound (Theorem 5.2), and Rayleigh-quotient proof of the Beers–Mulas normalized Laplacian bound and $K_{2d+2}$ sharpness (Theorem 5.3) |
| `Papers/arxiv_2506_17659/ImproperEquality.lean` | §5 (Part 2) | Proof of regularity of equality graphs for $1 \le d$ (Theorem 5.4) and $K_4$ intended-domain witness |
| `Papers/arxiv_2506_17659/EdgeColoring.lean` | §6 | Edge Laplacian spectrum (Definition 6.1), zero-multiplicity duality (Remark 6.2), hyperflower $L^1$ spectrum (Example 6.3), Convention 2, strong edge coloring bound and hyperflower sharpness (Theorem 6.4), equality dichotomy (Proposition 6.5), and zero-multiplicity bounds (Remark 6.6) |
| `Papers/arxiv_2506_17659/Errata.lean` | §§2, 4.2, 5, 6 | Compiling counterexamples on genuine `OrientedHypergraph` and `SimpleGraph` carriers for all statement discrepancies recorded in `## Formalization Notes` |
