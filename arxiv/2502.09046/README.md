# Criteria-Aware Graph Filtering (`arXiv:2502.09046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, *"Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate Multi-Criteria Recommendation"* (`arXiv:2502.09046v1`), proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`s).

## Formalization Notes

The items below document mathematical statement discrepancies identified in the compiled source of Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, *"Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate Multi-Criteria Recommendation"* (`arXiv:2502.09046v1`, `main.tex`, strictly excluding `%`-commented draft lines), together with machine-checked counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2502_09046/ErrataWitnesses.lean) and amended statements proved in the Lean 4 modules.

---

### 1. Missing factor of 2 in the graph smoothness quadratic form

- **Source location**: `arXiv:2502.09046v1`, Section 2.2, Eq. (1) (`main.tex:394-396`).
- **Note**: The compiled equation states
  $$S(\mathbf{x}) = \sum_{i,j} A_{i,j}(x_i - x_j)^2 = \mathbf{x}^{\mathsf{T}} L \mathbf{x}$$
  for a weighted undirected graph with symmetric adjacency matrix $A$ and Laplacian $L = D - A$ (or normalized Laplacian $L = I - D^{-1/2} A D^{-1/2}$). Because the double sum $\sum_{i,j}$ runs over all ordered pairs $(i,j) \in V \times V$ rather than unordered edges (or including a factor of $1/2$), each undirected edge $(i,j)$ contributes twice, so the double sum equals $2\mathbf{x}^{\mathsf{T}} L \mathbf{x}$ rather than $\mathbf{x}^{\mathsf{T}} L \mathbf{x}$.
- **Counterexample**: `Papers.arxiv_2502_09046.err1_eq1_counterexample` (`ErrataWitnesses.lean`) on the 2-vertex complete graph $K_2$ (`err1Adj`) and unit signal $\mathbf{x} = [1, 0]$ (`err1Sig`) proves `graphSmoothness err1Adj err1Sig = 2`, while both `dotProduct err1Sig (combLaplacian err1Adj *ᵥ err1Sig) = 1` and `dotProduct err1Sig (normGraphLaplacian err1Adj *ᵥ err1Sig) = 1`.
- **Formalized statement**: `Papers.arxiv_2502_09046.graphSmoothness_eq_two_mul_dotProduct_combLaplacian` (`Preliminaries.lean`) proves `graphSmoothness A x = 2 * dotProduct x (combLaplacian A *ᵥ x)` for every symmetric matrix $A$, and `Papers.arxiv_2502_09046.dotProduct_normGraphLaplacian_mulVec_eq` establishes the weighted quadratic identity $\mathbf{x}^{\mathsf{T}} L_{\mathrm{norm}} \mathbf{x} = \frac{1}{2}\sum_{i,j} A_{i,j}(x_i/\sqrt{d_i} - x_j/\sqrt{d_j})^2$ (on non-isolated vertices).

---

### 2. Dimensional mismatch and asymmetry in the GF-CF ideal low-pass filter

- **Source location**: `arXiv:2502.09046v1`, Section 2.3, Eq. (6) (`\label{gfcf}`, `main.tex:440-443`).
- **Note**: The compiled equation writes the GF-CF graph convolution as
  $$\mathbf{s}_u = \mathbf{r}_u\bigl(\tilde{P} + \alpha D_U^{-1/2} \bar{U} \bar{U}^{\mathsf{T}} D_I^{-1/2}\bigr),$$
  where $D_U = \mathrm{diag}(R_0 \mathbf{1}) \in \mathbb{R}^{|\mathcal{U}| \times |\mathcal{U}|}$, $D_I = \mathrm{diag}(\mathbf{1}^{\mathsf{T}} R_0) \in \mathbb{R}^{|\mathcal{I}| \times |\mathcal{I}|}$, and $\bar{U} \in \mathbb{R}^{|\mathcal{I}| \times k}$ contains the top-$k$ right singular vectors of $\tilde{R}_0$. Whenever $|\mathcal{U}| \neq |\mathcal{I}|$ (including every benchmark dataset in Table 1 of the paper), the matrix product $D_U^{-1/2} \bar{U} \bar{U}^{\mathsf{T}} D_I^{-1/2}$ is dimensionally ill-formed. Even in the square case $|\mathcal{U}| = |\mathcal{I}|$ with strictly positive user and item degrees, $D_U^{-1/2} \bar{U} \bar{U}^{\mathsf{T}} D_I^{-1/2}$ need not be symmetric when $D_U \neq D_I$, and hence cannot realize a graph filter $H(L) = U\,\mathrm{diag}(h(\lambda_i))\,U^{\mathsf{T}}$ of a symmetric/Hermitian matrix. The intended ideal filter uses item-side degree normalization on both sides, $D_I^{-1/2} \bar{U} \bar{U}^{\mathsf{T}} D_I^{-1/2}$.
- **Counterexample**: `Papers.arxiv_2502_09046.err2_gfcf_not_symm` (`ErrataWitnesses.lean`) constructs the $2 \times 2$ rating matrix `err2R = [[1, 1], [0, 1]]` with strictly positive row and column degrees and its genuine unit top-1 right singular vector `err2Ubar` (`err2Ubar_is_top1_singular_vector`), and proves that `gfcfIdealFilterLiteral err2R err2Ubar` is not symmetric (`(0, 1) = √2 / 6 ≠ √2 / 3 = (1, 0)`), whereas `gfcfIdealFilter err2R err2Ubar` is symmetric.
- **Formalized statement**: `Papers.arxiv_2502_09046.gfcfIdealFilter`, `Papers.arxiv_2502_09046.isSymm_gfcfIdealFilter`, and `Papers.arxiv_2502_09046.gfcfScores` (`Preliminaries.lean`).

---

### 3. Notational and dimensional discrepancy in preference matrix normalization

- **Source location**: `arXiv:2502.09046v1`, Section 3.3.3, Eq. (16) (`\label{pref_mat}`, `main.tex:594-600`).
- **Note**: Eq. (16) prints
  $$\tilde{X} = X D_X^{-1} X = (R_0 \mathbf{1}) \parallel (R_1 \mathbf{1}) \parallel \cdots \parallel (R_C \mathbf{1})$$
  and describes $D_X^{-1} = \mathrm{diag}(X\mathbf{1})$. Here $(R_0 \mathbf{1}) \parallel \cdots \parallel (R_C \mathbf{1}) \in \mathbb{R}^{|\mathcal{U}| \times (C + 1)}$ defines the unnormalized sum matrix $X$ itself, $D_X = \mathrm{diag}(X\mathbf{1}) \in \mathbb{R}^{|\mathcal{U}| \times |\mathcal{U}|}$ has inverse $D_X^{-1} = \mathrm{diag}((X\mathbf{1})^{-1})$, and right-multiplying $X D_X^{-1}$ by $X$ is dimensionally ill-typed whenever $|\mathcal{U}| \neq C + 1$ while failing row-stochasticity even when $|\mathcal{U}| = C + 1$. The intended row-normalized preference matrix is $\tilde{X} = D_X^{-1} X$.
- **Counterexample**: `Papers.arxiv_2502_09046.err3_pref_mat_counterexample` (`ErrataWitnesses.lean`) takes a $2 \times 2$ two-criterion rating tensor `err3R` with $|\mathcal{U}| = C + 1 = 2$ and strictly positive row sums, proving that neither `X * invDiag (X *ᵥ 1) * X` nor `X * Matrix.diagonal (X *ᵥ 1) * X` has unit row sums, whereas `normPrefMat err3R` has row sums equal to `1`.
- **Formalized statement**: `Papers.arxiv_2502_09046.normPrefMat` and `Papers.arxiv_2502_09046.normPrefMat_row_sum_eq_one` (`CAGF.lean`).

---

### 4. Unconditional low-pass failure for Hadamard-adjusted similarity matrices $\bar{P}_f$

- **Source location**: `arXiv:2502.09046v1`, Section 3.3.2, Corollaries `\label{thm_linear}`, `\label{thm_outward}` (`main.tex:559-587`), Appendix A (`\label{app:LPF}`, `main.tex:1083-1089`), and Appendix C (`\label{app:proof}`, `main.tex:1124-1210`; referred to in Appendix C as Corollaries 4.1–4.3).
- **Note**: While the algebraic frequency-response identities for $\bar{P}_f$, $\bar{P}_f^2$, and $2\bar{P}_f - \bar{P}_f^2$ on the eigendecomposition of $L = I - \bar{P}_f$ hold for any symmetric matrix $\bar{P}_f$ (`polyFilter_eq_graphFilter`, `linearFilter_eq_graphFilter`, `inwardFilter_eq_graphFilter`, `outwardFilter_eq_graphFilter`), Appendix C asserts unconditionally that each of the three polynomial filters is a low-pass filter (`IsKLowPassFilter` in Appendix A) for the Hadamard-adjusted similarity graph $(\bar{P}_f)_{ij} = (\tilde{P}_{\mathrm{MC}})_{ij}^{s_f}$. When $s_f \neq 1$, entrywise Hadamard powers need not preserve the spectral enclosure $\mathrm{spec}(L) \subseteq [0, 1]$ (nor even positive semidefiniteness of $L = I - \bar{P}_f$). When $L$ acquires eigenvalues outside $[0, 1]$, $|h(\lambda)|$ need no longer be decreasing across the sorted spectrum $\lambda_0 \le \cdots \le \lambda_{|V|-1}$, causing the low-pass ratio $\eta_k$ in Appendix A to exceed $1$.
- **Counterexample**: On the connected $3 \times 4$ binary rating matrix `err4R` with adjustment exponent $s_f = 1/8$ (`err4AdjSim`), `Papers.arxiv_2502_09046.err4_not_posSemidef` (`ErrataWitnesses.lean`) proves `¬ (1 - err4AdjSim kind).PosSemidef` (the smallest eigenvalue satisfies $\lambda_0 < -1.29$), and `Papers.arxiv_2502_09046.err4_not_isKLowPassFilter` proves that for all three filter kinds (`.linear`, `.inward`, `.outward`), all passband responses for $i < 3$ are strictly nonzero (so $\eta_3$ has a positive denominator) yet `¬ IsKLowPassFilter _ (filterResponse kind) 3` (the stopband magnitude at $\lambda_3 > 1.46$ strictly exceeds the passband magnitude at $\lambda_2 \in (0.61, 0.65)$).
- **Formalized statement**: `Papers.arxiv_2502_09046.isKLowPassFilter_filterResponse` (`SpectralFiltering.lean`) establishes `IsKLowPassFilter hL (filterResponse kind) k` for every `FilterKind` under the hypotheses `spectrum ℝ (1 - P) ⊆ Set.Icc 0 1`, `1 ≤ k`, `k < Fintype.card V`, and `ascEigenvalue hL ⟨k - 1, _⟩ < 1`; `Papers.arxiv_2502_09046.isKLowPassFilter_itemSimMatrix` and `Papers.arxiv_2502_09046.isKLowPassFilter_cagfNoAdjust` verify that this spectral hypothesis always holds in the unadjusted regime $s_f = 1$.

---

### 5. Nonzero-entry count description for $P = R_{\mathrm{MC}}^{\mathsf{T}} R_{\mathrm{MC}}$

- **Source location**: `arXiv:2502.09046v1`, Appendix D (`\label{app:complexity}`, `main.tex:1216`).
- **Note**: Appendix D states that for $P = R_{\mathrm{MC}}^{\mathsf{T}} R_{\mathrm{MC}} \in \mathbb{R}^{|\mathcal{I}| \times |\mathcal{I}|}$, $\mathrm{nnz}(P)$ is equivalent to "the total number of user pairs sharing common items." Since $P = R_{\mathrm{MC}}^{\mathsf{T}} R_{\mathrm{MC}}$ is an item–item matrix, for nonnegative rating matrices its $(i,j)$ entry is nonzero if and only if items $i$ and $j$ share a common criterion-user $(c, u)$; hence $\mathrm{nnz}(P)$ counts ordered **item** pairs sharing a common criterion-user, whereas the count of criterion-user pairs sharing common items equals $\mathrm{nnz}(R_{\mathrm{MC}} R_{\mathrm{MC}}^{\mathsf{T}})$.
- **Counterexample**: `Papers.arxiv_2502_09046.err5_nnz_ne` (`ErrataWitnesses.lean`) proves on the multi-criterion instance `sampleRatings` (`Fin 3 → Matrix (Fin 2) (Fin 3) ℝ`) that `matrixNnz ((mcExpansionMatrix sampleRatings)ᵀ * mcExpansionMatrix sampleRatings) = 7`, whereas `matrixNnz (mcExpansionMatrix sampleRatings * (mcExpansionMatrix sampleRatings)ᵀ) = 26` (and the total number of ordered original user pairs is at most $2^2 = 4$).
- **Formalized statement**: `Papers.arxiv_2502_09046.matrixNnz_mcUnnormItemCooccur_eq` and `Papers.arxiv_2502_09046.matrixNnz_mcUnnormUserCooccur_eq` (`CAGF.lean`).

## Source & Attribution

- **Title**: Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate Multi-Criteria Recommendation
- **Authors**: Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin
- **Copyright**: Copyright © 2025 held by the owner/author(s) (Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin), retained under the Creative Commons Attribution 4.0 International License (published in *Proceedings of the ACM Web Conference 2025 (WWW '25)*, ISBN `979-8-4007-1274-6/25/04`).
- **Source**: <https://arxiv.org/abs/2502.09046> (`arXiv:2502.09046v1`); DOI [`10.1145/3696410.3714799`](https://doi.org/10.1145/3696410.3714799)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided on an "as-is" basis without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2502_09046.lean` and `Papers/arxiv_2502_09046/*.lean`), this `README.md` are an AI-generated formalization adapted from `arXiv:2502.09046v1` by translating its mathematical definitions, equations, algorithms, and theorems into Lean 4 (with formal repairs and explicit counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

This formalization covers every mathematical definition, equation, spectral characterization, algorithm, ablation variant, attribution decomposition, sparse support identity, and ranking metric bound appearing in the compiled text of `main.tex` (Sections 1–4 and Appendices A–E, strictly ignoring `%`-commented draft blocks):

- Empirical evaluation numbers reported on benchmark datasets (TripAdvisor, Yahoo!Movie, BeerAdvocate) in Section 4 and Appendix E are experimental results rather than mathematical theorems; their formal properties (`Recall@K`, `NDCG@K` bounds, attribution decomposition, ablation equivalences, and concrete multi-criterion recommendation instances on `Papers.arxiv_2502_09046.sampleRatings`) are verified formally.
- Five statement discrepancies discovered during formalization—together with machine-checked counterexamples and amended formulations—are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Location | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 (Definition 1) | Top-$K$ multi-criteria recommendation problem and optimality | [`Metrics.lean`](Papers/arxiv_2502_09046/Metrics.lean) |
| Section 4.1 (`Recall@K`, `NDCG@K`) | Rank discount, `DCG@K`, `IDCG@K`, `Recall@K`, `NDCG@K ∈ [0, 1]` | [`Metrics.lean`](Papers/arxiv_2502_09046/Metrics.lean) |
| Section 2.2 (Eqs. (1)–(4), Definitions 2–3) | Graph smoothness, combinatorial & normalized Laplacians, GFT/IGFT, graph filters, graph convolution | [`Preliminaries.lean`](Papers/arxiv_2502_09046/Preliminaries.lean) |
| Section 2.3 & Appendix E.2 | Normalized bipartite rating matrix, item similarity graph $\tilde{P}$ with spectrum in `[0, 1]`, GF-CF and $\text{GF-CF}_{\text{MC}}$ | [`Preliminaries.lean`](Papers/arxiv_2502_09046/Preliminaries.lean) |
| Appendix A | $k$-low-pass ratio $\eta_k$ and `IsKLowPassFilter` | [`Preliminaries.lean`](Papers/arxiv_2502_09046/Preliminaries.lean) |
| Section 3.3.2 & Appendix C (`\label{matrix_polynomial}`, `\label{thm_linear}`–`\label{thm_outward}`) | Polynomial graph filters, Lemma 4 (`polyFilter_eq_graphFilter`), linear/inward/outward filters and responses, repaired $k$-low-pass theorems (Corollaries 4.1–4.3) | [`SpectralFiltering.lean`](Papers/arxiv_2502_09046/SpectralFiltering.lean) |
| Sections 3.2–3.3 | MC user-expansion graph, Hadamard adjustment, criterion-specific filtering, criteria preference aggregation, end-to-end `CA-GF` | [`CAGF.lean`](Papers/arxiv_2502_09046/CAGF.lean) |
| Appendix B (Algorithm 1) | Staged pseudocode `cagfAlgorithm` and equivalence with `cagfScores` | [`CAGF.lean`](Papers/arxiv_2502_09046/CAGF.lean) |
| Sections 4.4, 4.6, Appendices D & E.5 | RQ5 criterion attribution, ablations (`CA-GF-m/s/f/p`, `CA-GF_MC`), `nnz` support counts, concrete `sampleRatings` witnesses | [`CAGF.lean`](Papers/arxiv_2502_09046/CAGF.lean) |
| Compiled-source discrepancy witnesses | Explicit finite counterexamples for the 5 items in `## Formalization Notes` | [`ErrataWitnesses.lean`](Papers/arxiv_2502_09046/ErrataWitnesses.lean) |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_09046'
```
