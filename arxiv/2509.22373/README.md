# Universal Solution to Kronecker Product Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between the compiled source preprint `kronpd-v1.tex` (`arXiv:2509.22373v1`, Daizhan Cheng, *Universal Solution to Kronecker Product Decomposition*) and exact mathematical statements were identified during Lean 4 formalization. Each entry records the compiled source location, a compiling counterexample witness where applicable, and the amended statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2509_22373`.

---

### 1. Section 2.3, Proposition 2.11(ii) — Index Decoding Formula

- **Source location**: `kronpd-v1.tex`, Section 2.3, Proposition 2.11(ii).
- **Note**: The printed decoding equation omits the factor $n_k$ multiplying the integer quotient, writing $i_k = j_{d-k} - \left[\frac{j_{d-k}}{n_k}\right] + 1$ instead of $i_k = j_{d-k} - \left[\frac{j_{d-k}}{n_k}\right] n_k + 1$ (the factor $n_k$ is included in the worked calculation of Example 2.13).
- **Formalization**: In [`Preliminaries.lean`](Papers/arxiv_2509_22373/Preliminaries.lean), `one_based_indexDecode_eq` proves the exact modular decoding identity with the $n_k$ factor restored.

---

### 2. Section 4.2, Proposition 4.9 — Non-Convexity and Stationary Saddle Points of Multilinear Alternating Least Squares

- **Source location**: `kronpd-v1.tex`, Section 4.2, Proposition 4.9.
- **Note**: The multilinear least-squares objective
  $$E(u) = \lVert X - u^1 \otimes \cdots \otimes u^d \rVert_2^2$$
  is convex quadratic in each individual mode vector $u^s$ when all other modes are held fixed, whereas the joint multilinear objective $E(u)$ over $(u^1, \ldots, u^d)$ simultaneously is non-convex in general and can admit non-optimal stationary saddle points for single-variable alternating (SVA) sweeps.
- **Counterexample & Lean formalization**:
  - `Matrix.exists_svaSweep_fixed_saddle_fin_two` (imported from `Papers.arxiv_2509_22373.Prerequisites.LinearAlgebra.SemiTensorProduct.AlternatingLS`) constructs an explicit $2 \times 2$ rank-1 approximation instance admitting a stationary saddle fixed point of the SVA sweep that is not a global minimizer.
  - In [`VectorKPD.lean`](Papers/arxiv_2509_22373/VectorKPD.lean), `monicApproxError_mode_quadratic` proves exact single-mode quadratic convexity, `exists_best_vec_approx` proves unconditional existence of a global least-squares minimizer, and `cyclic_sva_monotone_convergent` proves monotone residual convergence of cyclic modewise minimization.

---

### 3. Section 4.3 & Section 5, Examples 4.14, 5.3, and 5.5 — Rounding and Index Discrepancies in Worked Examples

- **Source locations**: `kronpd-v1.tex`, Section 4.3, Example 4.14, and Section 5, Examples 5.3 and 5.5.
- **Discrepancies & Lean formalization**:
  1. **Example 4.14 ([`VectorKPD.lean`](Papers/arxiv_2509_22373/VectorKPD.lean), `example_finite_sum_decomp`)**: The printed scalars `0.2624 = 4 - 2 * 1.8688`, `2.3221` (rounded from `(-1 + 2 * 0.4306 * 1.8688) / 0.2624`), and `-1.1388 = -2 + 2 * 0.4306` are four-decimal approximations, and the third-step factor $x^3_1$ is printed as $[0, 1, 1]^{\mathrm{T}}$ instead of $[0, 0, 1]^{\mathrm{T}}$ (since entry `14` was cancelled at step `1`). `example_finite_sum_decomp` formalizes the exact rational three-term telescoping decomposition with exact decomposability of $x_2$.
  2. **Example 5.3 ([`MatrixKPD.lean`](Papers/arxiv_2509_22373/MatrixKPD.lean), `example_matrix_kpd_exact`)**: The printed permutation string $\delta_{24}[1,2,7,8,3,4,9,10,\ldots]$ corresponds to $\Psi^{\mathrm{T}} = I_2 \otimes W_{[3,2]} \otimes I_2$ rather than $\Psi = I_2 \otimes W_{[2,3]} \otimes I_2$; the subsequent vector $V := \Psi^{\mathrm{T}} V_c(A)$ in the example uses the true $\Psi^{\mathrm{T}}$.
  3. **Example 5.5 ([`MatrixKPD.lean`](Papers/arxiv_2509_22373/MatrixKPD.lean), `example_matrix_kpd_approx`)**: The printed head index $e(V(A)) = 7$ refers to $e(\Psi^{\mathrm{T}} V_c(A)) = 7$ (`0`-based `6`), whereas $V_c(A)$ itself has `0`-based head index `2` (`1`-based `3`). In addition, the printed first factor $x_1 = (0, 1, -1, -1)^{\mathrm{T}}$ yields squared error $9/2$, whereas the true monic MDA factor $(0, 1, 1/2, 1/2)^{\mathrm{T}}$ reproduces the reported initial squared error $E_0 = 45/4 = 11.25$.

---

### 4. Section 6.2, Remark 6.3(iii) & Proposition 6.7 — Outer-Product Vectorization and Prefix-Matricization Characterization

- **Source locations**: `kronpd-v1.tex`, Section 6.2, Remark 6.3(iii) and Proposition 6.7.
- **Discrepancies & Lean formalization**:
  1. **Remark 6.3(iii) ([`HypermatrixKronecker.lean`](Papers/arxiv_2509_22373/HypermatrixKronecker.lean), `vectorForm_outerKron`)**: The vectorization identity for the outer Kronecker product is printed as $V(\mathcal{A} \circledcirc \mathcal{B}) := V(\mathcal{A}) \otimes V(\mathcal{A})$ with $\mathcal{A}$ repeated; `vectorForm_outerKron` proves the exact identity $V(\mathcal{A} \circledcirc \mathcal{B}) = V(\mathcal{A}) \otimes V(\mathcal{B})$.
  2. **Proposition 6.7 ([`HypermatrixKronecker.lean`](Papers/arxiv_2509_22373/HypermatrixKronecker.lean), `erratum_pkd_3_2_7_counterexample`, `pairedKron_eq_iff_two_mode`; [`HypermatrixNormalForm.lean`](Papers/arxiv_2509_22373/HypermatrixNormalForm.lean), `pairedKron_eq_iff_prefix_perm`)**: Proposition 6.7 states that for order-$d$ hypermatrices $\mathcal{C}, \mathcal{A}, \mathcal{B}$, one has $\mathcal{C} = \mathcal{A} \otimes_d \mathcal{B}$ if and only if for every $k \in \{0, \ldots, d\}$, the prefix matricizations satisfy $M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{C}) = M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{A}) \otimes M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{B})$. This equivalence fails for every order $d \ge 2$ because prefix matricization concatenates $\mathcal{A}$-modes before $\mathcal{B}$-modes on both rows and columns, whereas the paired Kronecker product $\mathcal{A} \otimes_d \mathcal{B}$ interleaves $(m_i, n_i)$ mode-by-mode.
     - **Counterexamples**: `erratum_pkd_3_2_7_counterexample` constructs explicit counterexamples in orders $d = 2$ ($k = 0$) and $d = 3$ ($k = 1$) where $\mathcal{C} = \mathcal{A} \otimes_d \mathcal{B}$ holds with nonzero factors while $M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{C}) \ne M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{A}) \otimes M^{1,\ldots,k}_{k+1,\ldots,d}(\mathcal{B})$.
     - **Amended characterizations**: `pairedKron_eq_iff_two_mode` establishes the sharp order-2 characterization via swap-matrix conjugation, and `pairedKron_eq_iff_prefix_perm` establishes the general order-$d$ characterization via interleaved row and column mode permutations $\sigma_k$.

---

### 5. Section 7.1, Proposition 7.2 — Partition-Based KPD Factor Dimensions

- **Source location**: `kronpd-v1.tex`, Section 7.1, Proposition 7.2.
- **Note**: The factor matrix dimensions in Proposition 7.2 are printed as $u^i \times v^i$ and $u^j \times v^j$, whereas $M^{\vec{i}\times \vec{j}}(\mathcal{A})$ has row dimension $\prod_{k \in \mathbf{i}} m_k = u^i v^i$ and column dimension $\prod_{k \in \mathbf{j}} m_k = u^j v^j$, so the Kronecker factor matrices have dimensions $u^i \times u^j$ and $v^i \times v^j$.
- **Formalization**: In [`HypermatrixNormalForm.lean`](Papers/arxiv_2509_22373/HypermatrixNormalForm.lean), `IsPartitionKPD` and `isPartitionKPD_iff_matrixKPD` use the corrected factor shapes $u^i \times u^j$ and $v^i \times v^j$.

---

### 6. Section 7.2, Proposition 7.4 & Example 7.5 — Mode-Interleaving Permutations and Order-4 Slice/Block Indexing

- **Source locations**: `kronpd-v1.tex`, Section 7.2, Proposition 7.4 and Example 7.5.
- **Discrepancies & Lean formalization**:
  1. **Proposition 7.4 ([`HypermatrixNormalForm.lean`](Papers/arxiv_2509_22373/HypermatrixNormalForm.lean), `interleavePerm`, `matricize_pairedKron_eq_perm`, `pairedKron_eq_iff_prefix_perm`)**: The permutations $\sigma \in \mathbf{S}_{2s}$ and $\mu \in \mathbf{S}_{2t}$ in $C = W_L (A \otimes B) W_R^{\mathrm{T}}$ are printed as the inverse un-shuffling maps rather than the mode-interleaving permutation `interleavePerm` (and similarly in Section 7.3, Lemma 7.7 for $\Psi = W^{\sigma}$). `matricize_pairedKron_eq_perm` and `vectorForm_pairedKron` formalize the exact identities using `interleavePerm`.
  2. **Example 7.5 ([`HypermatrixNormalForm.lean`](Papers/arxiv_2509_22373/HypermatrixNormalForm.lean), `idx4`, `slice4`, `universalNormalForm_fin_four_apply`, `universalNormalForm_pairedKron_fin_four`)**: The formalization repairs the slice/block indexing in the order-$4$ universal normal form example and proves the corresponding block-Kronecker formula `universalNormalForm_pairedKron_fin_four`.

---

### 7. Section 7.3, Lemma 7.7 — Middle Mode-Interleaving Permutation Formula

- **Source location**: `kronpd-v1.tex`, Section 7.3, Lemma 7.7.
- **Note**: In the boundary-mode Kronecker factorization $\Psi = I_{m_1} \otimes W^{\mu} \otimes I_{n_d}$ ($d \ge 2$), the odd-case formula for the interior permutation $\mu \in S_{2(d - 1)}$ is printed as $\mu(i) = d + (i - 1)$ for odd $i$, which exceeds $2(d - 1)$ whenever $i \ge d$.
- **Formalization**: In [`PairedKPD.lean`](Papers/arxiv_2509_22373/PairedKPD.lean), `middleInterleavePerm` and `interleavePerm_succ_succ_mid` formalize the exact interior permutation on $2(d - 1)$ modes sending `1`-based odd $2r + 1 \mapsto (d - 1) + (r + 1)$ and even $2r + 2 \mapsto r + 1$ (`0`-based $2r \mapsto (d - 1) + r$ and $2r + 1 \mapsto r$), and `pairedHypermatrixPsi_middle_factor` proves the resulting factorization $\Psi = I_{m_0} \otimes W^{\mu} \otimes I_{n_{d-1}}$.

## Source & Attribution

- **Title**: *Universal Solution to Kronecker Product Decomposition*
- **Author(s)**: Daizhan Cheng
- **Copyright**: Copyright © 2025 Daizhan Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22373 (`arXiv:2509.22373v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Daizhan Cheng's *Universal Solution to Kronecker Product Decomposition* (`arXiv:2509.22373v1`, `kronpd-v1.tex`), covering every mathematical definition, lemma, proposition, theorem, corollary, and worked numerical example across Sections 2–7. All declarations in `Papers/arxiv_2509_22373/` live inside `namespace Papers.arxiv_2509_22373` and are built over `Mathlib` and the reusable semi-tensor product modules `PaperLib.LinearAlgebra.SemiTensorProduct.{Basic,LexUnfolding,HeadIndexMDA,AlternatingLS}`.

## Module Map

- [`Papers/arxiv_2509_22373.lean`](Papers/arxiv_2509_22373/): Top-level module re-exporting all six formalization modules.
- [`Preliminaries.lean`](Papers/arxiv_2509_22373/Preliminaries.lean) (**Sections 2–3**): Left semi-tensor product (STP) of matrices (`stp`, `stp_assoc`, `isUnit_stp`, `stp_inv`), hypervectors (`IsHypervector`, `headIndex`, `headVal`, `IsMonic`), swap matrices (`swapMatrix`, `swapMatrix_mulVec_vecKronecker`), monic Kronecker decomposition uniqueness (`existsUnique_monic_decomp`, `span_range_eq_of_decomp_eq`), lexicographic index monoid (`doubleIndexEncode`, `indexEncode`, `IndexMonoid`, `indexMonoidEquiv`), hypermatrix matricizations (`Hypermatrix`, `matricize`, `vectorForm`), and $\sigma$-transpose permutation matrices (`sigmaTranspose`, `permMatrix`, `existsUnique_permMatrix`), plus worked examples (`example_two_three_five_matricizations`, `example_three_four_two_permMatrix`).
- [`VectorKPD.lean`](Papers/arxiv_2509_22373/VectorKPD.lean) (**Section 4**): Exact vector Kronecker product decomposition and the Monic Decomposition Algorithm (`IsVecDecomposable`, `iteratedKron_eq_iff_scale`, `mdaProjector_eq_kronecker`, `mdaFactors`, `mda_exact_decomp`, `isVecDecomposable_iff_mda`), monic-anchored least-squares approximation (`monicApproxError`, `hasDerivAt_monicApproxError_coord`, `monicApproxError_mode_quadratic`, `exists_best_vec_approx`, `cyclic_sva_monotone_convergent`), finite-sum MDA deflation and $\varepsilon$-greedy least-squares termination (`mdaDeflation_eq_sub_sum`, `mdaDeflation_terminates_le_dim`, `greedyLS_eps_termination`), and worked examples (`example_mda_simultaneous_and_stepwise`, `example_mda_approx_error`, `example_ls_approx_improvement`, `example_finite_sum_decomp`).
- [`MatrixKPD.lean`](Papers/arxiv_2509_22373/MatrixKPD.lean) (**Section 5**): Matrix Kronecker product decomposition via column-stacking vectorization $V_c$ and the column-shuffle permutation $\Psi = I_n \otimes W_{[m,q]} \otimes I_p$ (`IsMatrixKPD`, `IsPairedMatrixKPD`, `colStackForm`, `matrixColShufflePsi`, `isPairedMatrixKPD_iff_vecDecomp`, `isPairedMatrixKPD_iff_shuffled_vec`, `isPairedMatrixKPD_iff_mda`, `existsUnique_monic_pairedMatrixKPD`, `isMatrixKPD_succ_iff`, `matrixFiniteSum_telescope`), plus worked examples (`example_matrix_kpd_exact`, `example_matrix_kpd_approx`).
- [`HypermatrixKronecker.lean`](Papers/arxiv_2509_22373/HypermatrixKronecker.lean) (**Section 6**): Form-based, outer, partition-based, and paired hypermatrix Kronecker products (`formKron`, `cubicNormalForm`, `outerKron`, `vectorForm_outerKron`, `partitionKron`, `matricize_partitionKron`, `pairedKron`, `pairedKron_insertDummy`), including explicit counterexamples and adjusted formulations for prefix-matricization characterization (`erratum_pkd_3_2_7_counterexample`, `pairedKron_eq_iff_two_mode`).
- [`HypermatrixNormalForm.lean`](Papers/arxiv_2509_22373/HypermatrixNormalForm.lean) (**Sections 7.1–7.2**): Reduction of outer and partition hypermatrix KPD to vector and matrix KPD (`IsOuterKPD`, `isOuterKPD_iff_vecDecomp`, `IsPartitionKPD`, `isPartitionKPD_iff_matrixKPD`), cubic normal form (`vectorForm_cubicNormalForm`, `cubicNormalForm_pairedKron`), interleaved prefix matricization (`interleavePerm`, `matricize_pairedKron_eq_perm`, `pairedKron_eq_iff_prefix_perm`), and general bipartite normal form (`universalNormalForm`, `vectorForm_universalNormalForm`, `universalNormalForm_pairedKron_fin_four`).
- [`PairedKPD.lean`](Papers/arxiv_2509_22373/PairedKPD.lean) (**Section 7.3**): Universal solution to paired hypermatrix KPD via the interleaving permutation matrix $\Psi = W^{\sigma}$ and its boundary-mode factorization $\Psi = I_{m_1} \otimes W^{\mu} \otimes I_{n_d}$ (`IsPairedHypermatrixKPD`, `IsPairedHypermatrixKPDOver`, `pairedHypermatrixPsi`, `middleInterleavePerm`, `pairedHypermatrixPsi_middle_factor`, `vectorForm_pairedKron`, `isPairedHypermatrixKPD_iff_vecDecomp`, `isPairedHypermatrixKPD_iff_mda`, `existsUnique_monic_pairedHypermatrixKPD`, `pairedKron_finiteSum_of_vecSum`, `isPairedHypermatrixKPD_insertDummy`, `pairedKron_assoc`, `iteratedPairedKron`, `existsUnique_monic_iteratedPairedKron`, `example_paired_hypermatrix_kpd`).
