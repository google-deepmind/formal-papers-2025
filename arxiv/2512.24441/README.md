# Uniform Continuity in Distribution for Borel Transformations of Random Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander I. Bufetov, *Uniform Continuity in Distribution for Borel Transformations of Random Fields*, `arXiv:2512.24441v1` (*Theor. Prob. Appl.* 70:4 (2025), 663–671), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope & Overview

This formalization covers every formalizable definition, proposition, lemma, theorem, and corollary across Sections 1–4 of `arXiv:2512.24441v1`:

1. **Section 1 — Spaces of Borel Kernels, Topologies of Uniform Convergence in Probability, and Main Theorem (`Basic.lean`, `MainTheorem.lean`)**:
   - Fréchet product metric $d(t_1, t_2) = \sum_{l=1}^{\infty} 2^{-l} |t_1(l) - t_2(l)| / (1 + |t_1(l) - t_2(l)|)$ on $\mathbb{C}^{\mathbb{N}}$ (`seqComplexDist`, `seqComplexMetricSpace`).
   - Borel families of mappings $g \in \mathscr{B}(\mathfrak{N} \times V, Y)$, induced pushforward measures $g_* \eta = (g(\eta, \cdot))_* \eta$ (`pushforwardMap`, `pushforwardMap_eq_map_extension`), and Borel measurability of $g_* : \mathfrak{N} \to \mathfrak{M}_1(Y)$ (`measurable_pushforwardMap`).
   - Uniform convergence in probability $\mathfrak{T}_{\mathrm{prob}}$ via the series distance `probDist` (satisfying the $2$-relaxed triangle inequality `probDist_triangle_two`), the Ky Fan pseudometric `kyFanDist`, and the basis of neighborhoods $U(g_0, \varepsilon, \delta)$ (`probNbhd`).
   - Tchebycheff uniform metric `chebyshevLPDist` on $\mathscr{B}(\mathfrak{N}, \mathfrak{M}_1(Y))$ with respect to the Lévy–Prokhorov distance, closedness of $\mathscr{B}(\mathfrak{N}, K)$ (`isClosed_borelTargetMeasureMap`), and **Theorem 1.1 (`thm:main` / `thm1_1_uniformContinuous`)** on arbitrary complete separable metric spaces $W$.
2. **Section 2 — Coordinate Topologies, Embeddings, and Uniform Continuity on $\mathbb{C}^{\mathbb{N}}$ (`GeneralPolish.lean`, `SeqSpaceMain.lean`, `SeqSpaceCorollaries.lean`)**:
   - **Proposition 2.1 (`prop:2.1`)**: Counterexample (`prop2_1_counterexample`) showing that a compact subset $K$ of a complete separable metric space need not admit a *bi-Lipschitz* embedding into $(\mathbb{C}^{\mathbb{N}}, d)$, together with the repaired $1$-Lipschitz topological embedding (`prop2_1_topological_embedding`).
   - **Proposition 2.2 (`prop:2.2` / `prop2_2_isEmbedding`)**: Topological embedding $\tau_* : \mathfrak{N} \to \mathfrak{M}_1(W)$ onto its image for separable metric spaces $V, W$, a subset $\mathfrak{N} \subset \mathfrak{M}_1(V)$ supported on a Borel set $V' \subset V$, and a Borel map $\tau : V' \to W$ that is uniformly $R$-bi-Lipschitz on Borel subsets $V(\varepsilon) \subset V'$ with $\eta(V' \setminus V(\varepsilon)) < \varepsilon$ for every $\eta \in \mathfrak{N}$.
   - **Theorem 2.3 (`thm:2.3` / `thm2_3_uniformContinuous`)**: Uniform continuity of $g \mapsto g_*$ on $\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V, \mathbb{C}^{\mathbb{N}})$ with respect to $\mathfrak{T}_{\mathrm{prob}}$ (and coordinatewise $\mathfrak{T}_{\mathrm{prob, coord}}$).
   - **Corollary 2.4 (`cor:2.4` / `cor2_4_uniformContinuous_of_tendsto`)**: If $\mathfrak{N} \subset \mathfrak{M}_1(W)$ is compact, $(g_n)_*$ is continuous on $\mathfrak{N}$ for every $n \in \mathbb{N}$, and $g_n \to g$ in $\mathscr{B}(\mathfrak{N} \times V, \mathbb{C}^{\mathbb{N}})$ (under $\mathfrak{T}_{\mathrm{prob, coord}}$ / $\mathfrak{T}_{\mathrm{prob}}$), then $g_* : \mathfrak{N} \to \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ is uniformly continuous with respect to the Lévy–Prokhorov metrics.
   - **Proposition 2.5 (`prop:2.5` / `prop2_5_isEmbedding`)**: Topological embedding of a compact set $K \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ under coordinate restriction $\mathbb{C}^{\mathbb{N}} \to \mathbb{C}^{S_0}$ under the uniform coordinate approximation condition.
3. **Section 3 — Finite-Dimensional Projections (`FiniteDimReduction.lean`, `SeqSpaceMain.lean`)**:
   - Coordinate projections $\pi_l : \mathbb{C}^{\mathbb{N}} \to \mathbb{C}^l$ (`finProj`, `finProjMeasure`), monotonicity of Lévy–Prokhorov distance under $\pi_l$ (`levyProkhorovDist_finProjMeasure_mono`), and determination of measures by finite-dimensional marginals (`eq_of_finProjMeasure_eq`).
   - **Lemma 3.2 (`lem:3.2` / `lem3_2_exists_finDim_le`)**, **Proposition 3.1 (`prop:3.1` / `prop3_1_uniformContinuous`)**, and **Corollary 3.3 (`cor:3.3` / `cor3_3_tendsto_iff`)**.
4. **Section 4 — Random Fields on Complete Separable Metric Spaces (`RandomFields.lean`, `FieldUniformContinuity.lean`)**:
   - Bockstein's countable-support lemma (`bockstein_countable_support`), weak convergence topology `weakFieldTopologicalSpace` on $\mathfrak{M}_1(\mathbb{C}^S)$ with canonical cylindrical product $\sigma$-algebra, **Proposition 4.2 (`prop:4.2` / `prop4_2_tendsto_iff_finDim`)** characterizing weak convergence in $\mathfrak{M}_1(\mathbb{C}^S)$ via finite-dimensional distributions, closedness of the second-moment family $\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ (`isClosed_m2Set`), **Proposition 4.3 (`prop:4.3` / `prop4_3_isEmbedding`)** on the topological embedding of $\mathfrak{M}_2(\ell_1^+, \ell_2^+)$ into $\mathfrak{M}_1(\mathbb{C}^{S_0})$ via coordinate restriction $\mathbb{C}^S \to \mathbb{C}^{S_0}$ for countable dense $S_0 \subset S$, the $L^2$-field metric $d_2$ (`l2FieldDist`), **Corollary 4.1 (`cor:4.1` / `cor4_1_uniformContinuous`)**, and joint non-vacuity on the uncountable Polish space $S = \mathbb{R}$ (`cor4_1_nonvacuous_real`).
   - *(Note: The concluding remarks at the end of Section 4, lines 506–513, sketch normalized exponential transformations for Gaussian Multiplicative Chaos and refer to a sequel without stating formal theorems.)*

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_24441/Basic.lean` | Section 1 | `seqComplexDist`, `seqComplexMetricSpace`, `BorelKernelMap`, `pushforwardMap`, `pushforwardMap_eq_map_extension`, `measurable_pushforwardMap`, `probDist`, `probDist_triangle_two`, `probDist_not_triangle`, `kyFanDist`, `probPseudoMetricSpace`, `probNbhd`, `chebyshevLPDist`, `borelMeasureMapMetricSpace`, `BorelTargetMeasureMap`, `BorelTargetKernelMap`, `isClosed_borelTargetMeasureMap` |
| `Papers/arxiv_2512_24441/FiniteDimReduction.lean` | Section 3 | `finProj`, `finProjMeasure`, `levyProkhorovDist_finProjMeasure_mono`, `eq_of_finProjMeasure_eq`, `lem3_2_exists_finDim_le`, `prop3_1_uniformContinuous`, `cor3_3_tendsto_iff` |
| `Papers/arxiv_2512_24441/SeqSpaceMain.lean` | Sections 2–3 | `coordProbDist`, `coordProbDist_triangle_two`, `coordKyFanDist`, `uniformContinuous_id_coordProb_to_prob`, `uniformContinuous_id_prob_to_coordProb`, `thm2_3_uniformContinuous`, `thm2_3_uniformContinuous_coord` |
| `Papers/arxiv_2512_24441/SeqSpaceCorollaries.lean` | Section 2 | `cor2_4_uniformContinuous_of_tendsto`, `subCoordProj`, `subCoordProjMeasure`, `HasUniformCoordApprox`, `prop2_5_isEmbedding` |
| `Papers/arxiv_2512_24441/GeneralPolish.lean` | Section 2 | `UltraPt`, `ultraDist`, `prop2_1_counterexample`, `prop2_1_topological_embedding`, `prop2_2_isEmbedding` |
| `Papers/arxiv_2512_24441/MainTheorem.lean` | Sections 1–2 | `thm1_1_uniformContinuous` |
| `Papers/arxiv_2512_24441/RandomFields.lean` | Section 4 | `bockstein_countable_support`, `weakFieldTopologicalSpace`, `finCoordProj`, `finCoordProjMeasure`, `prop4_2_tendsto_iff_finDim`, `M2Set`, `isClosed_m2Set`, `subFieldProj`, `subFieldProjMeasure`, `prop4_3_isEmbedding` |
| `Papers/arxiv_2512_24441/FieldUniformContinuity.lean` | Section 4 | `ennrealRatioOneAdd`, `l2FieldDist`, `l2FieldPseudoMetricSpace`, `evalSeqMeasure_isEmbedding`, `m2MetricSpace`, `m2ChebyshevMetricSpace`, `cor4_1_uniformContinuous`, `cor4_1_nonvacuous_real`, `cor4_1_without_dense_counterexample` |

## Formalization Notes

The items below document mathematical discrepancies and formalization adjustments found while formalizing compiled statements of Alexander I. Bufetov, *Uniform Continuity in Distribution for Borel Transformations of Random Fields*, `arXiv:2512.24441v1` (`cont-distr-301225.tex`), together with compiling Lean 4 counterexamples on genuine carriers and the sharp amended statements used in the formalization.

---

### 1. Proposition 2.1 (`prop:2.1`, Section 2, `cont-distr-301225.tex`, lines 200–209)

- **Source statement (`arXiv:2512.24441v1`)**: Claims that for every complete separable metric space $W$ and every compact subset $K \subset W$, there exists a countable sequence of $1$-Lipschitz functions $\varphi_n : W \to \mathbb{C}$ such that the induced map $\Phi : W \to \mathbb{C}^{\mathbb{N}}$, $\Phi(w) = (\varphi_n(w))_{n \in \mathbb{N}}$, is a *bi-Lipschitz* homeomorphism between $K$ and $\Phi(K) \subset \mathbb{C}^{\mathbb{N}}$ endowed with the Fréchet product metric
  $$d(t_1, t_2) = \sum_{l=1}^{\infty} 2^{-l} \frac{|t_1(l) - t_2(l)|}{1 + |t_1(l) - t_2(l)|}.$$
- **Note**: Every compact subset of $(\mathbb{C}^{\mathbb{N}}, d)$ has bounded metric entropy growth at dyadic scales: for each $L \ge 1$, the tail $\sum_{l > L} 2^{-l} = 2^{-L}$ contributes at most $2^{-L}$, while each of the first $L$ coordinates lies in a bounded disk and can be covered by $O(2^L)$ intervals of radius $2^{-L}$, so any subset of $(\mathbb{C}^{\mathbb{N}}, d)$ contains at most $2^{O(L^2)}$ points at pairwise distance $\ge 2^{-L}$. By contrast, a compact Polish ultrametric space $K$ whose $m$-th branching factor is $2^{(m+1)^3}$ contains $2^{(L+1)^3}$ points at pairwise distance $2^{-L}$, which grows faster than $2^{C L^2}$ for any constant $C > 0$. Thus no $1$-Lipschitz map $\Phi : K \to (\mathbb{C}^{\mathbb{N}}, d)$ can satisfy a lower Lipschitz inequality $c \cdot d_W(x, y) \le d(\Phi(x), \Phi(y))$ with $c > 0$.
- **Compiling Lean counterexample**: `Papers.arxiv_2512_24441.prop2_1_counterexample` in `Papers/arxiv_2512_24441/GeneralPolish.lean`, constructed on the compact Polish ultrametric space `UltraPt` (`W = K = UltraPt`).
- **Formalized statement**: `Papers.arxiv_2512_24441.prop2_1_topological_embedding` in `Papers/arxiv_2512_24441/GeneralPolish.lean`, proving that there exists a sequence of $1$-Lipschitz functions $\varphi_n : W \to \mathbb{C}$ whose induced map $\Phi : W \to (\mathbb{C}^{\mathbb{N}}, d)$ is $1$-Lipschitz, injective on all of $W$, and restricts to a topological embedding (`Topology.IsEmbedding`) from $K$ onto $\Phi(K)$. This $1$-Lipschitz topological embedding suffices directly for Theorem 1.1 (`thm1_1_uniformContinuous`), while Proposition 2.2 (`prop2_2_isEmbedding`) is formalized independently with its verbatim bi-Lipschitz hypothesis.

---

### 2. Triangle Inequality for the Series Distances in Sections 1 and 2 (`cont-distr-301225.tex`, lines 156 and 247)

- **Source statement (`arXiv:2512.24441v1`)**: Defines
  $$d(g, \widehat{g}) = \sum_{\ell=1}^{\infty} 2^{-\ell} \frac{\sup_{\eta \in \mathfrak{N}} \eta\bigl(\{x \in V : d_W(g(\eta, x), \widehat{g}(\eta, x)) > 2^{-\ell}\}\bigr)}{1 + \sup_{\eta \in \mathfrak{N}} \eta\bigl(\{x \in V : d_W(g(\eta, x), \widehat{g}(\eta, x)) > 2^{-\ell}\}\bigr)}$$
  on line 156 (and its coordinatewise analogue on $\mathbb{C}^{\mathbb{N}}$ on line 247) and treats $d$ as a metric on $\mathscr{B}(\mathfrak{N} \times V, W)$ inducing the topology $\mathfrak{T}_{\mathrm{prob}}$.
- **Note**: In the $\ell$-th summand, the event threshold $2^{-\ell}$ shrinks by a factor of $1/2$ upon passing from $\ell$ to $\ell + 1$. When applying $d_W(g_1, g_3) \le d_W(g_1, g_2) + d_W(g_2, g_3)$, the event $\{d_W(g_1, g_3) > 2^{-\ell}\}$ is contained in $\{d_W(g_1, g_2) > 2^{-(\ell+1)}\} \cup \{d_W(g_2, g_3) > 2^{-(\ell+1)}\}$, whose weights $2^{-(\ell+1)} = \frac{1}{2} 2^{-\ell}$ incur a factor of $2$. Consequently, $d$ satisfies the $2$-relaxed triangle inequality
  $$d(g_1, g_3) \le 2\bigl(d(g_1, g_2) + d(g_2, g_3)\bigr)$$
  rather than the strict triangle inequality $d(g_1, g_3) \le d(g_1, g_2) + d(g_2, g_3)$. (In particular, for $W = \mathbb{R}$, the compact singleton $\mathfrak{N} = \{\delta_0\} \subset \mathfrak{M}_1(\mathbb{R})$, $V = \mathbb{R}$, and constant maps $g_1 \equiv 0$, $g_2 \equiv 3/8$, $g_3 \equiv 9/16$, one has $d(g_1, g_2) + d(g_2, g_3) = 1/4 + 1/8 = 3/8 < 1/2 = d(g_1, g_3)$.) By contrast, the $L^2$-field distance $d_2$ on line 400 has no index-dependent threshold inside the $\ell$-th summand and therefore satisfies the exact triangle inequality (`l2FieldDist_triangle`).
- **Compiling Lean counterexample**: `Papers.arxiv_2512_24441.probDist_not_triangle` in `Papers/arxiv_2512_24441/Basic.lean`.
- **Formalized statement**: `Papers.arxiv_2512_24441.probDist_triangle_two` (`Basic.lean`) and `Papers.arxiv_2512_24441.coordProbDist_triangle_two` (`SeqSpaceMain.lean`) establish the sharp $2$-relaxed triangle inequality, and `probDist_ball_subset_probNbhd` / `probNbhd_inter_subset_probDist_ball` / `kyFanDist_ball_subset_probNbhd` / `probNbhd_subset_kyFanDist_ball` (`Basic.lean`) prove that `probDist` and the Ky Fan pseudometric `kyFanDist` (`probPseudoMetricSpace`) generate the exact same uniformity and topology $\mathfrak{T}_{\mathrm{prob}}$.

---

### 3. Corollary 4.1 (`cor:4.1`, Section 4, `cont-distr-301225.tex`, lines 397–414)

- **Source statement (`arXiv:2512.24441v1`)**: On line 397, $S_0 = \{s_1, s_2, \ldots\} \subset S$ is introduced as a countable subset (without explicitly requiring density in $S$) to define the $L^2$-field distance $d_2$, and Corollary 4.1 (`cor:4.1`, lines 410–414) states uniform continuity of $g \mapsto g_*$ from $(\mathscr{B}(\ell_1^+, \ell_2^+; \widetilde{\ell}_1^+, \widetilde{\ell}_2^+), d_2)$ to $\mathscr{B}(\mathfrak{M}_2(\ell_1^+, \ell_2^+), \mathfrak{M}_2(\widetilde{\ell}_1^+, \widetilde{\ell}_2^+))$ endowed with the Tchebycheff uniform metric.
- **Note**: Density of $S_0$ in $S$ is mathematically required so that $d_2$ controls coordinates outside $S_0$ (via the $L^2$-continuity modulus $\ell_2^+$ and Chebyshev's inequality) and so that Proposition 4.3 (`prop4_3_isEmbedding`) applies to embed and metrize $\mathfrak{M}_2(\widetilde{\ell}_1^+, \widetilde{\ell}_2^+)$ inside $\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$. Without density (for instance $S = \mathbb{R}$, $s_\ell \equiv 0$), $d_2$ vanishes on distinct deterministic Lipschitz fields agreeing on $S_0$, while their pushforward measures differ.
- **Compiling Lean counterexample**: `Papers.arxiv_2512_24441.cor4_1_without_dense_counterexample` in `Papers/arxiv_2512_24441/FieldUniformContinuity.lean`.
- **Formalized statement**: `Papers.arxiv_2512_24441.cor4_1_uniformContinuous` in `Papers/arxiv_2512_24441/FieldUniformContinuity.lean` explicitly adds the hypothesis `hs_dense : DenseRange s` and metrizes `M2Set` (`m2MetricSpace`, `m2ChebyshevMetricSpace`) via the pullback of the Lévy–Prokhorov distance on $\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ along `evalSeqMeasure s`. Joint non-vacuity on $S = \mathbb{R}$ is witnessed by `cor4_1_nonvacuous_real`.

## Source & Attribution

- **Title**: *Uniform Continuity in Distribution for Borel Transformations of Random Fields*
- **Author**: Alexander I. Bufetov
- **Source & Version**: `arXiv:2512.24441v1` (<https://arxiv.org/abs/2512.24441>), published in *Theor. Prob. Appl.* 70:4 (2025), 663–671
- **Copyright**: Copyright © 2025 Alexander I. Bufetov (retained by the author under the license below)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2512_24441/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2512.24441v1`.
- **Non-Endorsement Notice**: No endorsement of this formalization by Alexander I. Bufetov or any publisher is implied.
