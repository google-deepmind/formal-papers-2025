# Formalization of `arxiv-2509.18773v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Enide Andrade and Geir Dahl, *"Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs"* (`arXiv:2509.18773v1`; published in *Linear Algebra and its Applications*, DOI: https://doi.org/10.1016/j.laa.2026.03.016).

## Source & Attribution

- **Title**: *Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs*
- **Author(s)**: Enide Andrade, Geir Dahl
- **Copyright**: Copyright © 2025 Enide Andrade, Geir Dahl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18773 (`arXiv:2509.18773v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

This directory contains a complete, `sorry`-free Lean 4 formalization (under standard Lean axioms) of `DoublyStoch_ModLaplacianGraphs_V1.tex`, exported via `Papers/arxiv_2509_18773.lean` under `namespace Papers.arxiv_2509_18773`:

- **`Basic.lean`** — *Section 1, Section 4 (centrality metric), and Section 5 (heat equation & implicit Euler foundations)*:
  - Modified graph Laplacian $\tilde{L}_G = L_G + I$ (`modLapMatrix`) and shifted Laplacian $\tilde{L}_G^h = I + h L_G$ (`shiftedLapMatrix`), symmetry, positive definiteness, invertibility, and cone-graph principal submatrix realization (`coneGraph_lapMatrix_submatrix_some`).
  - Doubly stochastic inverse matrices $B_G = \tilde{L}_G^{-1}$ (`doublyStochMatrix`) and $(\tilde{L}_G^h)^{-1}$ (`shiftedDoublyStochMatrix`), Laplacian linear equations, discrete minimum-principle nonnegativity, exact walk-reachability characterization of strict positivity (`0 < B_G i j ↔ G.Reachable i j`), and membership in `doublyStochastic ℝ V`.
  - Path-product inequality $b_{ij} b_{jk} \le b_{jj} b_{ik}$, vertex metric $\rho(v_i, v_j) = b_{ii} + b_{jj} - 2 b_{ij}$ (`modLapDist`, `modLapMetricSpace`), equivalence between minimizing remoteness $r(i) = \sum_j \rho(v_i, v_j)$ (`modLapRemoteness`) and minimizing $b_{ii}$, and heat-equation matrix exponential identity $\exp(t L_G) = \exp(-t I)\exp(t \tilde{L}_G) = e^{-t}\exp(t \tilde{L}_G)$.
- **`PathMonotonicity.lean`** — *Section 2 (Example 1, Lemma 2.1, Theorem 2.2) and Section 3 tightened path bound*:
  - Auxiliary tridiagonal matrices $M_k$ (`pathAuxM`) and $\tilde{M}_k$ (`pathAuxMTilde`), reversal determinant identity, Fibonacci closed forms $\det M_k = f_{2k+1}$ and $\det \tilde{L}_{P_n} = f_{2n}$, and Lemma 2.1 (`two_mul_det_pathAuxM_lt`).
  - $d$-monotone matrices (`IsDMonotone`), Theorem 2.2 (`isDMonotone_pathGraph_doublyStochMatrix`, `pathGraph_doublyStochMatrix_ge_two_mul_succ`, `pathGraph_doublyStochMatrix_ge_two_mul_pred`), boundary pendant equalities, and tighter interior $5/2$ decay.
- **`PathFactorization.lean`** — *Section 2 (Proposition 2.3, Example 2, Proposition 2.4), Example 3, and Example 7*:
  - Doolittle $L_1 U$ factorization (`pathLowerL`, `pathUpperU`, `pathGraph_modLapMatrix_eq_mul_lu`, `pathGraph_lu_factorization`, `not_exists_pathGraph_one_lu_with_y_one_eq_two`), explicit $4 \times 4$ factors (`pathLowerL_four`, `pathUpperU_four`), Fibonacci inverse factors $U^{-1}$ and $L_1^{-1}$ (`pathUpperUInv`, `pathLowerLInv`, `pathGraph_doublyStochMatrix_eq_mul_lu_inv`), closed-form entries of $B_{P_n}$ (`pathGraph_doublyStochMatrix_apply`), explicit $4 \times 4$ evaluation $B_{P_4}$ (Example 3), and last-column Fibonacci formula (Example 7).
- **`GeneralMonotonicity.lean`** — *Section 3 (Lemma 3.1, Theorem 3.2, Corollary 3.3, Theorem 3.4) and Section 5 (monotonicity extensions, bullets 1–4)*:
  - Lemma 3.1 (`isPendant_doublyStochMatrix_adj_eq` and `isPendant_shiftedDoublyStochMatrix_adj_eq`), Theorem 3.2 (`isTree_two_mul_doublyStochMatrix_le_along_path`, `isTree_doublyStochMatrix_along_pendant_path`, and $h > 0$ extensions), Corollary 3.3 (`isTree_doublyStochMatrix_diag_ge_inv_sum` and $h > 0$ extension), and Theorem 3.4 (`connected_exists_strictMono_path_doublyStochMatrix`, `connected_doublyStochMatrix_lt_diag_of_ne`, and $h > 0$ extensions).
- **`BroomTrees.lean`** — *Section 3, Example 4 and Figure 2*:
  - Broom tree $\mathrm{Br}(k, \ell)$ (`broomGraph`, `isTree_broomGraph`, `isTree_broomGraph_fig2`), closed-form inverse-power distance sums (`broomGraph_sum_two_zpow_neg_dist_spine`, `broomGraph_sum_two_zpow_neg_dist_leaf`), and diagonal lower bounds (`broomGraph_doublyStochMatrix_diag_ge_spine`, `broomGraph_doublyStochMatrix_diag_ge_leaf`).
- **`TreeAlgorithm.lean`** — *Section 4 (Theorem 4.1, Theorem 4.2, Corollary 4.3, Corollary 4.4) and Section 5 (algorithm extensions, bullets 5–6)*:
  - Linear-time bottom-up/top-down tree algorithm $B_T$ (`isTree_algMult`, `isTree_algColumn`, `isTree_shiftedAlgMult`, `isTree_shiftedAlgColumn`) and Theorem 4.1 (`isTree_algColumn_eq`, `isTree_algMult_eq_div`, `isTree_sum_card_childrenFinset`, and $h > 0$ extensions).
  - Multiplier bounds and tightness (Theorem 4.2 + $h > 0$ extension), minimum-child multiplier lower bound (Corollary 4.3 via guarded `Finset.min'`), and entrywise bounds on degree-$3$ trees $\mathcal{T}^{(3)}_n$ (Corollary 4.4).
- **`TreeExamples.lean`** — *Section 4, Examples 5, 6, and 8 (Figures 3 and 4)*:
  - Closed-form evaluations on star graphs $S_n$ (`doublyStochMatrix_starGraph_apply` and specializations, Example 6), Figure 3 ($n = 6$ benchmark tree `fig3Tree`, Example 5), and starlike trees $S(n_1, \dots, n_{k-1})$ (`StarlikeVert`, `starlikeTree`, `isTree_starlikeTree_fig4`, Example 8).
- **`CentralityBenchmarks.lean`** — *Section 4, Example 9 (Figure 5) and Corollary 4.4 sharpness witness*:
  - Figure 5 ($n = 10$ centrality benchmark `fig5Tree`, Example 9) and `6`-vertex degree-$3$ double-star `doubleStarTree` witnessing `IsDegreeThreeTree` and exact equality in Corollary 4.4.

## Upstream Library Reuse

Built directly on canonical carriers from:
- **Mathlib**: `SimpleGraph`, `SimpleGraph.lapMatrix`, `SimpleGraph.IsTree`, `SimpleGraph.dist`, `SimpleGraph.starGraph`, `doublyStochastic`, `Nat.fib`, `NormedSpace.exp`.
- **TauCeti**: `SimpleGraph.pathGraph`, `TauCeti.pathGraphRevIso`, `SimpleGraph.isAcyclic_of_forall_adj_le_eq`.
- **PaperLib**: `SimpleGraph.coneGraph` (`PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal`), `SimpleGraph.modLapMatrix`, `SimpleGraph.shiftedLapMatrix`, `SimpleGraph.doublyStochMatrix`, `SimpleGraph.shiftedDoublyStochMatrix`, `SimpleGraph.coneGraph_lapMatrix_submatrix_some` (`PaperLib.Combinatorics.SpectralGraph.ModifiedLaplacian`), `SimpleGraph.modLapDist`, `SimpleGraph.modLapMetricSpace`, `SimpleGraph.modLapRemoteness` (`PaperLib.Combinatorics.SpectralGraph.ModifiedLaplacianMetric`), `Matrix.IsDMonotone` (`PaperLib.LinearAlgebra.Matrix.DMonotoneMatrix`), `SimpleGraph.IsPendant` (`PaperLib.Combinatorics.SimpleGraph.PendantPruning`), and `SimpleGraph.IsTree.uniquePath`, `IsChild`, `treeParent`, `childrenFinset` (`PaperLib.Combinatorics.SimpleGraph.RootedTree`).

## Conditional Hypotheses

- **Open-conjecture / preprint hypotheses (not kernel axioms):** None. (Conjectures 1.1 and 1.2 in Section 1 are historical quotes from Merris [15] resolved in prior literature [1, 20] and are not assumed anywhere in the paper or formalization.)

## Formalization Notes

Three minor boundary and typographical details in `DoublyStoch_ModLaplacianGraphs_V1.tex` (`arXiv:2509.18773v1`) are resolved with explicit counterexamples and sharp repairs:

1. **Boundary Condition $n \ge 2$ on Clause `(i)` of the Path $L_1 U$ Factorization** (`DoublyStoch_ModLaplacianGraphs_V1.tex:435-470`, Proposition 2.3, Eq. (6), `arXiv:2509.18773v1`):
   The proposition states *"Let $P_n$ be a path with $n$ vertices"* without requiring $n \ge 2$ and asserts $\tilde{L}_{P_n} = L_1 U$ with both `(i)` $y_1 = 2$ and `(iii)` $y_n = f_{2n} / f_{2n-1}$ (implicitly assuming $n \ge 2$ as on line 273). For $n = 1$, $P_1$ has a single isolated vertex of degree $0$, so $\tilde{L}_{P_1} = [1]$ and clause `(iii)` gives $y_1 = f_2 / f_1 = 1 \ne 2$.
   - **Compiling disproof**: `Papers.arxiv_2509_18773.not_exists_pathGraph_one_lu_with_y_one_eq_two` (`PathFactorization.lean`).
   - **Sharp repairs**: `Papers.arxiv_2509_18773.pathGraph_modLapMatrix_eq_mul_lu` proves `(pathGraph n).modLapMatrix = pathLowerL n * pathUpperU n` unconditionally for all $n \in \mathbb{N}$ by assigning $y_n = f_{2n} / f_{2n-1}$ (giving $U_{0,0} = 1$ at $n = 1$ and $U_{0,0} = f_3 / f_1 = 2$ for $n \ge 2$), and `Papers.arxiv_2509_18773.pathGraph_lu_factorization` proves clauses `(i)`–`(iii)` under the sharp hypothesis `2 ≤ n`.

2. **Typographical Notation `\bar{\eta}(i, k)` for `\hat{\eta}(i, k)` in Corollary 4.4** (`DoublyStoch_ModLaplacianGraphs_V1.tex:1385`, Corollary 4.4, Eq. (16), `arXiv:2509.18773v1`):
   Equation (14) (lines 1353–1370) defines $\tilde{\eta}(i, j)$ and $\hat{\eta}(i, j)$, while `\bar{\eta}` is never defined elsewhere in the paper. As the proof (lines 1401–1416) makes explicit, the off-diagonal lower bound multiplies $b_{ij} \ge \tilde{\eta}(i, j) b_{ii}$ by the diagonal lower bound $b_{ii} \ge (1 + \sum_{k \ne i} \hat{\eta}(i, k))^{-1}$ from Equation (15) (line 1379), so `\bar{\eta}` is a typographical slip for `\hat{\eta}` (substituting $\tilde{\eta}$ instead would fail).
   - **Compiling witness and refutation of the `\tilde{\eta}`-denominator reading**: On the $6$-vertex double-star `Papers.arxiv_2509_18773.doubleStarTree` $\in \mathcal{T}^{(3)}_6$ (two adjacent degree-$3$ hubs $0, 1$ with pendant pairs $\{2, 3\}$ at $0$ and $\{4, 5\}$ at $1$), `Papers.arxiv_2509_18773.doublyStochMatrix_doubleStarTree_zero_two_eq_etaHat` proves sharp equality $b_{0,2} = \tilde{\eta}(0, 2)(1 + \sum_{k \ne 0} \hat{\eta}(0, k))^{-1} = \frac{1}{2}(1 + \frac{5}{3})^{-1} = 3/16$, whereas `Papers.arxiv_2509_18773.doublyStochMatrix_doubleStarTree_zero_two_lt_etaTilde` proves $b_{0,2} = 3/16 < 1/5 = \frac{1}{2}(1 + \frac{3}{2})^{-1} = \tilde{\eta}(0, 2)(1 + \sum_{k \ne 0} \tilde{\eta}(0, k))^{-1}$.
   - **Sharp repaired theorem**: `Papers.arxiv_2509_18773.isDegreeThreeTree_doublyStochMatrix_offDiag_bounds` (`TreeAlgorithm.lean`).

3. **Step-Size Factor $h$ in the Shifted Step 3(a) Root Formula in Section 5** (`DoublyStoch_ModLaplacianGraphs_V1.tex:1537-1540`, Section 5, bullet 5, Step 3(a), `arXiv:2509.18773v1`):
   For $h > 0$, row $v_i$ of $(I + h L_T) x = e_i$ reads $(1 + h d_i) x_i - h \sum_{j : (v_i, v_j) \in \delta^+(v_i)} x_j = 1$, so dividing by $h$ gives $(1/h + d_i - \sum_{j \in \delta^+(v_i)} 1 / m_{ij}^h) x_i = 1/h$ and hence
   $$x_i = \Bigl(h \Bigl(\frac{1}{h} + d_i - \sum_{j : (v_i, v_j) \in \delta^+(v_i)} \frac{1}{m_{ij}^h}\Bigr)\Bigr)^{-1} = \Bigl(1 + h d_i - h \sum_{j : (v_i, v_j) \in \delta^+(v_i)} \frac{1}{m_{ij}^h}\Bigr)^{-1}.$$
   Line 1539 omits the factor $h$, writing $x_i = (1/h + d_i - \sum_{j \in \delta^+(v_i)} 1 / m_{ij}^h)^{-1}$, which evaluates to $h \cdot (\tilde{L}_T^h)^{-1}_{ii}$ and disagrees whenever $h \ne 1$ (for instance, on $S_2$ at $h = 2$, it gives $6/5 \ne 3/5$).
   - **Compiling disproofs**: `Papers.arxiv_2509_18773.isTree_inv_shiftedAlgMult_root_eq`, `Papers.arxiv_2509_18773.isTree_inv_shiftedAlgMult_root_eq_diag_iff`, and `Papers.arxiv_2509_18773.inv_shiftedAlgMult_starGraph_fin_two_ne` (`TreeAlgorithm.lean`).
   - **Sharp repaired theorems**: `Papers.arxiv_2509_18773.isTree_shiftedAlgColumn_root` and `Papers.arxiv_2509_18773.isTree_shiftedAlgColumn_eq` (`TreeAlgorithm.lean`).
