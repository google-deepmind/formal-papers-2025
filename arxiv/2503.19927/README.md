# Fully Personalized PageRank and Algebraic Methods to Distribute a Random Walker

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gonzalo Contreras-Aso, Regino Criado, and Miguel Romance,
*Fully personalized PageRank and algebraic methods to distribute a random walker*
(`arXiv:2503.19927v1`, DOI: `10.1007/s40314-025-03336-2`).

## Scope

- All 18 numbered statements (definitions, lemmas, propositions, theorems, corollaries, and
  counterexamples) in `content_PRcontrol.tex` (`arXiv:2503.19927v1`, `content_PRcontrol.tex:1-820`)
  are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and zero extra axioms.
- Section 4.2 includes an empirical scatter plot (`Figure 3`, `content_PRcontrol.tex:476-481`)
  evaluating the ranking-control bound across 84 real-world networks from the KONECT and CASOS
  repositories; this numerical dataset plot is outside the theorem/proof scope, whereas the
  underlying theoretical bound (`Theorem 8`, `Eq. (16)`, `content_PRcontrol.tex:457-462`) is
  proved in full.
- Four minor algebraic discrepancies in Section 4.3, together with four explicit
  domain/convention clarifications across Sections 3.2 and 4.1–4.3, are documented with exact
  repaired theorems and explicit finite-digraph counterexamples in
  [Formalization Notes](#formalization-notes) and
  [`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean).

## Module Map

All declarations live in `namespace Papers.arxiv_2503_19927` across 9 standalone leaf modules:

| File | Namespace | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2503_19927/Defs.lean) | `Papers.arxiv_2503_19927` | Canonical simplex carriers (`TopologicalSpace.stdSimplexSet`, `TopologicalSpace.stdSimplexInterior`), digraph hypotheses (`IsPositiveWeighting`, `HasNoDanglingNodes`, `rowNormMatrix`), `IsEigenvectorCentrality`, classical PageRank (`googleMatrix`, `pageRankVec`), node-dependent restart PageRank (`ndrGoogleMatrix`, `ndrPageRankVec`), matrix-personalized PageRank (`mprGoogleMatrix`), and ranking predicates (`Order.RepresentsTotalPreorder`, `RealizesStrictOrder`) |
| [`PerronFrobenius.lean`](Papers/arxiv_2503_19927/PerronFrobenius.lean) | `Papers.arxiv_2503_19927` | Perron–Frobenius theorem (`Theorem 1`), eigenvector centrality uniqueness (`Eq. (2)`), structural weight tuning (`Theorem 2`, `content_PRcontrol.tex:185-187`, both unit-sum and arbitrary positive vectors + `Figure 1` 4-node witness at `content_PRcontrol.tex:191-196`), and directed 6-cycle invariance counterexamples (`Counterexample 3`, `content_PRcontrol.tex:212-221`) |
| [`LaxSimpleEigenvalue.lean`](Papers/arxiv_2503_19927/LaxSimpleEigenvalue.lean) | `Papers.arxiv_2503_19927` | Lax's simple-eigenvalue differentiability theorem (`Theorem 4`, `content_PRcontrol.tex:238-240`), in both pointwise (`lax_differentiable_simple_eigenvector`) and open-neighborhood (`lax_differentiableOn_simple_eigenvector`) forms |
| [`SelfLoopPageRank.lean`](Papers/arxiv_2503_19927/SelfLoopPageRank.lean) | `Papers.arxiv_2503_19927` | Self-loop asymptotic eigenvector limit (`selfLoop_transition_tendsto_eigenvector`), stationarity for all `α ∈ [0, 1]`, and PageRank/MPR dominance (`Theorem 5`, `content_PRcontrol.tex:246-315`, `selfLoop_pageRank_increase`, `selfLoop_mprPageRank_increase`) |
| [`ParametricPageRank.lean`](Papers/arxiv_2503_19927/ParametricPageRank.lean) | `Papers.arxiv_2503_19927` | Classical PageRank localization (`Definition 1`, `Theorem 6`), complete parametric control (`Theorem 7`), barycenter reachability (`Eq. (15)`, `content_PRcontrol.tex:450`), and ranking control (`Theorem 8`, `Eq. (16)`, `content_PRcontrol.tex:457-462`) |
| [`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean) | `Papers.arxiv_2503_19927` | Standard PageRank realization of NPR (`Theorem 9`, `Eq. (18)`, `content_PRcontrol.tex:513-525`), diagonal dominance (`Lemma 10`, `content_PRcontrol.tex:577-584`), and repaired NPR localization (`Definition 2`, `Theorem 11`, `content_PRcontrol.tex:605-620`, `nprFundMatrix`, `nprFundMatrix_offDiag_lt_diag`, `nprLocalization_eq_Ioo`) |
| [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean) | `Papers.arxiv_2503_19927` | Exact and sufficient complete/ranking control for NPR (`Theorem 12`, `content_PRcontrol.tex:670-686`; `Theorem 13`, `content_PRcontrol.tex:700-717`; `exists_posSimplex_ndrPageRankVec_iff`, `exists_posSimplex_ndrPageRankVec_of_sup_lt`, `npr_preorder_rankingControl_iff`, `npr_strictOrder_rankingControl_iff`, `npr_rankingControl_of_sup_mul_colSum_lt`) |
| [`MatrixPageRank.lean`](Papers/arxiv_2503_19927/MatrixPageRank.lean) | `Papers.arxiv_2503_19927` | Matrix-personalized PageRank stationarity and equivalence (`Theorem 14`, `content_PRcontrol.tex:729-734`; `existsUnique_stationary_mprGoogleMatrix`), localization (`Corollary 1`, `content_PRcontrol.tex:757-759`), and complete/ranking controllability (`Corollary 2`, `content_PRcontrol.tex:762-764`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean) | `Papers.arxiv_2503_19927` | Compiling finite-digraph counterexamples on strongly connected digraphs (`Fin 2` 2-cycle and `Fin 3` unweighted loopless star) for the four Section 4.3 statements noted in [Formalization Notes](#formalization-notes) |

## Source & Attribution

- **Title**: *Fully personalized PageRank and algebraic methods to distribute a random walker*
- **Author(s)**: Gonzalo Contreras-Aso, Regino Criado, Miguel Romance
- **Copyright**: Copyright © 2025 Gonzalo Contreras-Aso, Regino Criado, Miguel Romance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19927 (`arXiv:2503.19927v1`); DOI: https://doi.org/10.1007/s40314-025-03336-2; arXiv cs.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This note documents four algebraic discrepancies identified while formalizing
`content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3, together with the repaired Lean 4 statements in
[`Defs.lean`](Papers/arxiv_2503_19927/Defs.lean),
[`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean), and
[`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean), compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean), and four explicit
domain/convention clarifications in Sections 3.2 and 4.1–4.3.

### 1. Normalizing Factor for Node-Dependent Restart PageRank (`Eq. (18)`–`Eq. (19)`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, `Eq. (18)` and `Eq. (19)` (`content_PRcontrol.tex:523-529`).
- **Source claim**: Writes $\bm{\pi}_{\rm NPR}(\mathcal{A}, \bm{w}) = \frac{1}{\gamma} \bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1}$ with $\gamma = \bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e} = \sum_{i=1}^N \frac{w_i}{1 - \alpha_i}$.
- **Discrepancy**: For heterogeneous damping factors $\alpha_i \in (0, 1)$, the row sums of $(\mathbb{I}_N - \mathcal{A} P)^{-1}$ depend on the row index, so $\bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1} \bm{e}$ does not generally equal $\bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e}$. Dividing by $\sum_{i=1}^N w_i / (1 - \alpha_i)$ therefore fails to yield a unit-sum vector.
- **Counterexample (`counterexample_ndr_normalization_factor`)**: On the strongly connected directed 2-cycle $C_2$ ($P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$) with $\bm{\alpha} = (1/2, 1/4)$ and $\bm{w} = (1/2, 1/2)$, $\sum_{i=1}^2 w_i / (1 - \alpha_i) = 5/3$, whereas $\bm{w}^T (\mathbb{I}_2 - \mathcal{A} P)^{-1} \bm{e} = 11/7$; dividing by $5/3$ gives total mass $33/35 \neq 1$.
- **Repaired formulation**: Defined `ndrNormFactor P α w := ∑ i, (w ᵥ* (1 - Matrix.diagonal α * P)⁻¹) i` in [`Defs.lean`](Papers/arxiv_2503_19927/Defs.lean), yielding unit-sum stationarity (`ndrPageRankVec_mem_stdSimplexInterior`, `ndrPageRankVec_vecMul_ndrGoogleMatrix`).

### 2. Localization Matrix for Node-Dependent Restart PageRank (`Lemma 10` and `Theorem 11`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, `Lemma 10` (`content_PRcontrol.tex:577-584`) and `Theorem 11` (`content_PRcontrol.tex:615-620`).
- **Source claim**: Defines $X = \gamma (\mathbb{I}_N - \mathcal{A} P)^{-1}$ with scalar $\gamma = [\bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e}]^{-1}$ and states $\mathcal{PR}(i) = (\min_j x_{ji}, x_{ii})$.
- **Discrepancy**: Because the normalizing factor $\bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1} \bm{e}$ varies with $\bm{w}$ whenever $\alpha_i$ are not all equal, a fixed scalar multiple of $(\mathbb{I}_N - \mathcal{A} P)^{-1}$ does not characterize the achievable range of $\bm{\pi}_{\rm NPR}(\bm{w})_i$ as $\bm{w}$ ranges over the open simplex `stdSimplexInterior`. Instead, $\bm{\pi}_{\rm NPR}(\bm{w})_i = \sum_j \theta_j \widetilde{X}_{ji}$ for a convex combination $\theta_j = w_j s_j / \sum_k w_k s_k$, where $s_j = \sum_r (\mathbb{I}_N - \mathcal{A} P)^{-1}_{jr}$ and $\widetilde{X}_{ji} = (\mathbb{I}_N - \mathcal{A} P)^{-1}_{ji} / s_j$ is the row-normalized resolvent.
- **Counterexample (`counterexample_ndr_localization_interval`)**: On the strongly connected directed 2-cycle $C_2$ with $\bm{\alpha} = (1/2, 1/4)$ and $\bm{w} = (1/2, 1/2)$, the scalar-rescaled matrix gives interval $(6/35, 24/35)$ at node $0$, which contains $13/70$, whereas the true localization interval `nprLocalization` is $(1/5, 2/3)$ and $13/70 < 1/5$.
- **Repaired formulation**: Proved strict column-entry dominance for every positive scalar multiple (`ndr_diagDom_lemma`) and for the row-normalized resolvent `nprFundMatrix P α_vec` (`nprFundMatrix_offDiag_lt_diag`), establishing `nprLocalization_eq_Ioo` in [`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean).

### 3. Necessity in Complete Control for Node-Dependent Restart PageRank (`Theorem 12`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, `Theorem 12` (`content_PRcontrol.tex:662,670-686`).
- **Source claim**: States that a positive unit-sum personalization vector $\bm{w}$ realizing $\bm{\pi}_{\rm NPR} = \bm{\pi}_0$ exists **if and only if** $\bm{\pi}_0^T \bm{e}_j > (\max_i \alpha_i) \bm{\pi}_0^T P \bm{e}_j$ for all $j$.
- **Discrepancy**: In the proof (`content_PRcontrol.tex:683`), replacing $\alpha_i$ by $\max_i \alpha_i$ bounds $\bm{\pi}_0^T (\mathbb{I}_N - \mathcal{A} P) \bm{e}_j$ from below by $\bm{\pi}_0^T (\mathbb{I}_N - (\max_i \alpha_i) P) \bm{e}_j$. Thus the max-damping inequality is **sufficient**, not necessary; the exact necessary and sufficient condition is $\sum_{i=1}^N (\pi_0)_i \alpha_i P_{ij} < (\pi_0)_j$ for all $j$.
- **Counterexample (`counterexample_ndr_complete_control_necessity`)**: On the strongly connected directed 2-cycle $C_2$ with $\bm{\alpha} = (3/4, 1/4)$ and $\bm{\pi}_0 = (2/5, 3/5)$, the exact inequalities hold ($3/20 < 2/5$ and $6/20 < 3/5$), so $\bm{\pi}_0$ is realized by $\bm{w}$ in `stdSimplexInterior (Fin 2)`, yet $(\max_i \alpha_i) (\bm{\pi}_0^T P)_0 = (3/4)(3/5) = 9/20 > 2/5 = (\pi_0)_0$.
- **Repaired formulation**: Proved both the exact equivalence `exists_posSimplex_ndrPageRankVec_iff` and the paper's sufficient condition `exists_posSimplex_ndrPageRankVec_of_sup_lt` in [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean).

### 4. Necessity in Ranking Control for Node-Dependent Restart PageRank (`Theorem 13`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, `Theorem 13` (`content_PRcontrol.tex:700-720`).
- **Source claim**: States that every ranking of the nodes can be obtained under node-dependent restart PageRank **if and only if** $\frac{1}{\max_k \alpha_k} > \max_j \left(\sum_{i=1}^N P_{ij}\right)$.
- **Discrepancy**: Line 714 writes $1 > \bm{e}^T \mathcal{A} P \bm{e}_j \geq (\max_k \alpha_k) \sum_{i=1}^N P_{ij}$, reversing the inequality $\sum_i \alpha_i P_{ij} \leq (\max_k \alpha_k) \sum_i P_{ij}$. Consequently, $(\max_k \alpha_k) \max_j \sum_i P_{ij} < 1$ is **sufficient**, not necessary; the exact necessary and sufficient condition is $\sum_{i=1}^N \alpha_i P_{ij} < 1$ for all $j$.
- **Counterexample (`counterexample_ndr_ranking_control_necessity`)**: On the unweighted loopless strongly connected 3-node star digraph `threeNodeStarDigraph` ($0 \leftrightarrow 1$, $0 \leftrightarrow 2$), row normalization gives transition matrix $P$ with rows $(0, 1/2, 1/2)$, $(1, 0, 0)$, $(1, 0, 0)$. With $\bm{\alpha} = (3/4, 1/4, 1/4)$, we have $\sum_i \alpha_i P_{i,0} = 1/2 < 1$ and $\sum_i \alpha_i P_{i,1} = \sum_i \alpha_i P_{i,2} = 3/8 < 1$, so every total preorder and every strict linear order on `Fin 3` is realizable, even though $(\max_k \alpha_k) \sum_i P_{i,0} = (3/4) \cdot 2 = 3/2 > 1$ (equivalently $(\max_k \alpha_k)^{-1} = 4/3 < 2 = \max_j \sum_i P_{ij}$).
- **Repaired formulation**: Proved the exact characterizations `npr_preorder_rankingControl_iff` and `npr_strictOrder_rankingControl_iff` alongside the sufficient max-damping corollary `npr_rankingControl_of_sup_mul_colSum_lt` in [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean).

### 5. Explicit Domain and Convention Clarifications

- **Entrywise positivity of personalization matrices (`MatrixPageRank.lean`, `Corollary 1`–`Corollary 2`, `content_PRcontrol.tex:729-764`)**: While `mpr_stationary_eq_pageRankVec` holds for any row-stochastic matrix $M$ and $\bm{\pi} \in \mathrm{stdSimplexSet}(V)$, `existsUnique_stationary_mprGoogleMatrix`, `mprLocalization`, `mpr_completeControl_iff`, `mpr_preorder_rankingControl_iff`, and `mpr_strictOrder_rankingControl_iff` explicitly require entrywise strict positivity ($\forall r\,c,\, 0 < M_{rc}$), mirroring $\bm{v} > 0$ (`stdSimplexInterior V`) in standard PageRank. Without $M > 0$, stationary uniqueness fails for reducible $P$ (e.g., $M = I_N$), and rank-one boundary matrices $M = \bm{e}\bm{e}_i^T$ would add the closed upper endpoint $x_{ii}$ to $\mathcal{MPR}(i)$ whereas $\mathcal{PR}(i) = (\min_j x_{ji}, x_{ii})$ is open.
- **Nontrivial vertex sets (`[Nontrivial V]`, `Theorem 5`, `Theorem 6`, `Theorem 11`, `content_PRcontrol.tex:246-315,350-356,615-620`)**: `prLocalization_eq_Ioo` and `nprLocalization_eq_Ioo` assume `[Nontrivial V]` ($|V| \ge 2$) because on a 1-vertex graph `stdSimplexInterior V` is the singleton $\{1\}$ while `Set.Ioo 1 1 = ∅`. Similarly, `SelfLoopPageRank.lean` assumes `[Nontrivial V]` to match the $(N-1)\times(N-1)$ complementary submatrix $B$ in the proof of `Theorem 5` (`content_PRcontrol.tex:294`) and ensure positive out-degree under strong connectivity.
- **Continuous eigenvalue branch selection (`LaxSimpleEigenvalue.lean`, `Theorem 4`, `content_PRcontrol.tex:238-240`)**: `lax_differentiable_simple_eigenvector` and `lax_differentiableOn_simple_eigenvector` explicitly require `ContinuousAt a t₀` / `ContinuousOn a s` so that `a(t)` selects a continuous branch of the simple eigenvalue rather than jumping between distinct eigenvalues of $A(t)$ away from $t_0$.
- **Unweighted base digraph in self-loop tuning (`SelfLoopPageRank.lean:77-79`, `Theorem 5`, `content_PRcontrol.tex:246-268`)**: `selfLoopWeightMatrix D v₀ w` sets unit weights on edges of $D$ and weight $w$ on the self-loop $(v_0, v_0)$, matching the unweighted adjacency coefficients $a_{1j}$ and out-degree $k_1^{\mathrm{out}}$ in the source proof (`content_PRcontrol.tex:257`).
