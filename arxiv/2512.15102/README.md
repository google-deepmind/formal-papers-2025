# Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume Sampling

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the results of Frank de Hoog and Markus Hegland in
*"Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume Sampling"*
(`arXiv:2512.15102v2`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume Sampling*
- **Author(s)**: Frank de Hoog, Markus Hegland
- **Copyright**: Copyright © 2026 Frank de Hoog, Markus Hegland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15102 (`arXiv:2512.15102v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The formalization matches the mathematical content of `arXiv:2512.15102v2` while repairing two small source slips and making implicit rank and dimension non-degeneracy hypotheses explicit:

1. **Lemma 1 (`lem:gram-increment`, eq. `eq:gram-inc`) — subset size repair and dropped $r \ge k + 1$ assumption**: For $X \in \mathbb{R}^{(r+1) \times (k+1)}$, eq. `eq:gram-inc` in the preprint prints $H \in \mathcal{S}_k(r+1)$, which would select $k$ rows rather than $k + 1$ and yield non-square $k \times (k+1)$ submatrices $X_{H,:}$. In `Papers/arxiv_2512_15102/Defs.lean`, `gramDet_increment_first_rows` corrects the index family to `(Finset.univ : Finset (Fin (r + 1))).powersetCard (k + 1)` (i.e., $\mathcal{S}_{k+1}(r+1)$, matching the $(k+1)$-st order minors in Proposition 4 / `prop:cauchy-binet`) and also drops the unnecessary $r \ge k + 1$ condition.
2. **Proposition 7 (`prop:local-cur-final`, eq. `eq:local-cur-final`) — explicit rank hypothesis `k ≤ X.rank`**: The source statement omits the assumption $k \le \operatorname{rank}(X)$. Without it, a rank-deficient matrix such as $X = \operatorname{diag}(1, 0, 0) \in \mathbb{R}^{3 \times 3}$ with $r = k = 2$ has $\det(A_{i,j}^\top A_{i,j}) = 0$ for every $2 \times 2$ submatrix $A_{i,j}$; hence every pair $(i^*, j^*)$ satisfies the average-volume hypothesis trivially, yet choosing $(i^*, j^*) = (0, 0)$ yields $A_{0,0} = 0$ and $X_{\mathrm{CUR}} = 0$, giving $\|X_{\mathrm{CUR}} - X\|_F^2 = 1 > 0 = \frac{(r+1)(k+1)}{r+1-k}\lambda_{\min}(X^\top X)$. Accordingly, `local_cur_frobenius_error_le` (`Papers/arxiv_2512_15102/LocalBounds.lean`) adds `hrank : k ≤ X.rank` (equivalent via `compoundMatrix_norm_sq_pos_iff_le_rank` to $\|C_k(X)\|_F^2 > 0$, ensuring strict positivity of the average-volume Gram determinant). In the symmetric positive-definite specialization `spd_local_cur_frobenius_error_le`, `hX : X.PosDef` already implies `k ≤ X.rank`.
3. **Theorems 1–4 (`thm:volume-sampling-normalisation`, `thm:error-B`, `thm:error-D`, `thm:interpolation-bound`) — explicit `k < m` and `k ≤ M.rank` non-degeneracy assumptions**: Section 3.1 of the preprint states ambient parameter conventions $1 \le k \le r \le m$, $k \le n$, and $m \ge n$, and implicitly relies on non-zero normalization ($\zeta > 0$, $\|C_k(M)\|_F^2 > 0$) and non-zero denominator $m - k$. In `Papers/arxiv_2512_15102/VolumeSampling.lean`:
   - `volumeSamplingNorm_eq` (Theorem 1) requires only `hkr : k ≤ r` and `hrm : r ≤ m` (dropping $1 \le k$, $k \le n$, and $m \ge n$), while `sum_volumeSamplingProb_eq_one` and `volumeSamplingPMF` explicitly add `hrank : k ≤ M.rank` so that `0 < volumeSamplingNorm M r k` ($\zeta > 0$) and the weights define a genuine probability mass function summing to $1$.
   - Theorems 2–4 (`expected_cur_blockB_error_eq`, `expected_cur_blockD_error_le`, `expected_cur_frobenius_error_le`) explicitly assume `hkr : k ≤ r`, `hrm : r ≤ m`, `hkm : k < m`, and `hrank : k ≤ M.rank` (dropping $1 \le k$ and $m \ge n$, while `k ≤ M.rank` automatically ensures `k ≤ n`); here `k < m` prevents division by zero in $m - k$ when $r = m = k$, and `k ≤ M.rank` ensures $\|C_k(M)\|_F^2 > 0$ and $\zeta > 0$. Moreover, any sampled pair $(I, J)$ on which `curBlockA M I J` lacks full column rank has `gramDet (curBlockA M I J) = 0` and therefore `volumeSamplingProb M r k I J = 0`, contributing zero to the expectation in `expected_cur_frobenius_error_le`.
4. **Proposition 9 (`prop:singular-value-bounds`) and Corollary 1 — dual CUR vs. $M - M_k$ formalizations and parameter conditions**: In Section 3.3, Proposition 9 and Corollary 1 write $\mathbb{E}(\|M - M_k\|_F^2)$ (where $M_k$ elsewhere denotes the rank-$k$ truncated SVD), whereas the proof via Theorem 4 (`thm:interpolation-bound`) and the corresponding display in Section 1.4 intend the expected CUR error $\mathbb{E}(\|M - M_{\mathrm{CUR}}\|_F^2)$. Because $\operatorname{rank}(\mathrm{curApprox}\ M\ I\ J) \le |J| = k$, Eckart–Young optimality (`eckart_young_frobenius_sq`) implies $\|M - M_k\|_F^2 \le \|M - M_{\mathrm{CUR}}\|_F^2$ pointwise, so both readings hold. `Papers/arxiv_2512_15102/SingularValues.lean` formalizes both:
   - For Proposition 9 (`prop:singular-value-bounds`), `expected_cur_error_le_esymm_singularValues` establishes the intended CUR bound under `k ≤ r`, `r ≤ m`, `k < m`, and `k ≤ M.rank` (generalizing the paper's $r < \min(m, n)$ to allow oversampling up to $r = m$, while making `k ≤ M.rank` explicit so $e_k(\sigma_1^2, \dots, \sigma_m^2) > 0$), and `best_rank_k_error_le_esymm_singularValues` establishes the literal `M - truncatedSVD M k` inequality under `k ≤ r < min m n` and `k ≤ M.rank`.
   - For Corollary 1 (and Section 1.4), `expected_cur_error_le_tail_singularValues` and `expected_cur_error_le_best_rank_k` establish the intended CUR spectral-tail and best-rank-$k$ inequalities under explicit `k ≤ r`, `r ≤ m`, `k < m`, and `k ≤ M.rank` hypotheses (omitted in the corollary's statement in the source), while `best_rank_k_error_le_tail_singularValues` proves the literal `M - truncatedSVD M k` tail bound under `k ≤ r`, `r ≤ m`, and `k < m`. The ratio bound $e_{k+1} / e_k \le \sum_{i=k+1}^n \sigma_i^2$ is proved directly via `esymm_succ_le_esymm_mul_tail_sum` using zero-based singular-value indexing (`singularValue M i` corresponds to $\sigma_{i+1}$).

## Mathematical Scope & Module Architecture

All declarations live in `namespace Papers.arxiv_2512_15102` and are re-exported by the root
module `Papers/arxiv-2512.15102.lean`.

| Module | Mathematical Contents |
| :--- | :--- |
| `Papers/arxiv-2512.15102/Defs.lean` | Matrix Moore–Penrose pseudoinverse `pseudoInverse`, Penrose equations and full-column-rank Gram formula, Stewart's optimal middle factor `optimalMiddleFactor` (`frobenius_error_optimalMiddleFactor_le`), permutation equivalence `PermEquivalent`, compound matrices `compoundMatrix`, Cauchy–Binet formula `det_mul_eq_sum_minors`, compound norm Gram identities `cauchy_binet_identities`, Gram determinant row-addition increment `gramDet_increment_first_rows`, CUR approximation `curApprox`, and deterministic block error decomposition `curApprox_frobenius_error_sq`. |
| `Papers/arxiv-2512.15102/BorderedGramian.lean` | Bordered matrix extensions `addCol`, `addRow`, `addRowCol`, rank-one matrix determinant lemma `det_add_vecMulVec`, column-addition Gram identity `gramDet_addCol` (and rank-unconditional `gramDet_addCol_any`), row-addition Gram identity `gramDet_addRow`, and doubly-bordered Gram decomposition `gramDet_addRowCol` / `gramDet_submatrix_succAbove`. |
| `Papers/arxiv-2512.15102/LocalBounds.lean` | Principal-minor elementary symmetric eigenvalue identity `sum_principalMinors_eq_esymm_eigenvalues`, positive-definite eigenvalue ratio bound `det_div_principalMinor_le_mul_minEigenvalue`, rectangular Gram determinant multiplicity identity `sum_gramDet_submatrix_succAbove` and bound `gramDet_div_submatrix_le_mul_minEigenvalue`, existence of average-volume submatrices `exists_averaging_submatrix`, deterministic local CUR Frobenius bound `local_cur_frobenius_error_le`, and symmetric positive-definite specialization `spd_local_cur_frobenius_error_le`. |
| `Papers/arxiv-2512.15102/VolumeSampling.lean` | Row-oversampled volume sampling normalization `volumeSamplingNorm`, probability mass `volumeSamplingProb` and discrete Mathlib `PMF` `volumeSamplingPMF`, expectation `volumeSamplingExpectation` (`volumeSamplingExpectation_eq_pmf_sum`), closed-form normalization `volumeSamplingNorm_eq`, unit-sum normalization `sum_volumeSamplingProb_eq_one`, exact expected `B`-block error `expected_cur_blockB_error_eq`, expected `D`-block error bound `expected_cur_blockD_error_le`, and linear oversampling interpolation bound `expected_cur_frobenius_error_le` (`oversamplingFactor`). |
| `Papers/arxiv-2512.15102/SingularValues.lean` | Singular values `singularValue`, compound norm identity `compoundMatrix_norm_sq_eq_esymm_singularValues_rows`, elementary symmetric tail ratio inequality `esymm_succ_le_esymm_mul_tail_sum`, truncated rank-`k` SVD `truncatedSVD` and Frobenius Eckart–Young optimality `eckart_young_frobenius_sq` (via `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`), singular-value and spectral-tail CUR error bounds `expected_cur_error_le_esymm_singularValues`, `expected_cur_error_le_tail_singularValues`, `expected_cur_error_le_best_rank_k` (plus companion `best_rank_k_error_le_*` inequalities), and concrete non-degenerate oversampled witness `oversampled_cur_witness`. |

## Correspondence with Source Statements

| Source Location (`arXiv:2512.15102v2`) | Mathematical Statement | Lean Declaration |
| :--- | :--- | :--- |
| Section 1.1, eq. (1) | Optimal CUR middle factor $U^\star = C^+ M R^+$ | `optimalMiddleFactor`, `frobenius_error_optimalMiddleFactor_le` |
| Section 2.1, `prop:add-col` | Bordered Gramian when adding a column | `gramDet_addCol`, `gramDet_addCol_any` |
| Section 2.1, `prop:add-row` | Bordered Gramian when adding a row | `gramDet_addRow` |
| Section 2.1, `prop:add-both` | Bordered Gramian when adding a row and a column | `gramDet_addRowCol`, `gramDet_submatrix_succAbove` |
| Section 2.2, `prop:cauchy-binet` | Cauchy–Binet compound-matrix norm identities | `cauchy_binet_identities`, `gramDet_eq_compoundMatrix_norm_sq` |
| Section 2.2, `lem:gram-increment` | Gram determinant increment when adding a row | `gramDet_increment_first_rows` |
| Section 2.3, `prop:eig-bound-square` | Positive-definite principal-minor ratio bound | `det_div_principalMinor_le_mul_minEigenvalue` |
| Section 2.3, `prop:rect-bound` | Rectangular average-volume determinant ratio bound | `gramDet_div_submatrix_le_mul_minEigenvalue` |
| Section 2.3, `prop:local-cur-final` | Deterministic local CUR Frobenius error bound & SPD remark | `local_cur_frobenius_error_le`, `spd_local_cur_frobenius_error_le` |
| Section 3.1, `def:volume-sampling` | Volume-sampling probability and normalization | `volumeSamplingNorm`, `volumeSamplingProb`, `volumeSamplingPMF`, `sum_volumeSamplingProb_eq_one` |
| Section 3.1, `thm:volume-sampling-normalisation` | Closed-form volume-sampling normalization factor $\zeta$ | `volumeSamplingNorm_eq` |
| Section 3.1, Definitions 2–4 & `prop:cur-error` | CUR approximation, permutation equivalence, and block error | `curApprox`, `PermEquivalent`, `curApprox_frobenius_error_sq` |
| Section 3.2, `thm:error-B` | Exact expected squared Frobenius error of the $B$ block | `expected_cur_blockB_error_eq` |
| Section 3.2, `thm:error-D` | Expected squared Frobenius error bound for the $D$ block | `expected_cur_blockD_error_le` |
| Section 3.3, `thm:interpolation-bound` | Linear oversampling interpolation bound for expected CUR error | `expected_cur_frobenius_error_le` |
| Section 3.3, `prop:singular-value-bounds` & Corollary (and Section 1.4) | Singular-value symmetric-polynomial and spectral-tail bounds | `expected_cur_error_le_esymm_singularValues`, `expected_cur_error_le_tail_singularValues`, `expected_cur_error_le_best_rank_k`, `best_rank_k_error_le_esymm_singularValues`, `best_rank_k_error_le_tail_singularValues` |
