# Randomized Block Krylov Method for Approximation of Truncated Tensor SVD (`arXiv:2504.04989`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the third-order tensor T-product algebra, tensor decompositions (T-SVD,
truncated T-SVD, T-QR, and tensor Moore–Penrose pseudoinverse), randomized block Krylov subspace
algorithm and deterministic spectral/Frobenius approximation error bounds, and tensor completion
alternating least squares (ALS) formulations from `arXiv:2504.04989`, built directly on canonical
`PaperLib.NumericalAnalysis.LinearAlgebra.TProduct` (`Fin n₃ → Matrix (Fin n₁) (Fin n₂) R`),
`PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`, and `PaperLib.Analysis.OperatorSpace.Defs`
carriers under standard Lean axioms.

## Source & Attribution

- **Title**: *Randomized block Krylov method for approximation of truncated tensor SVD*
- **Author(s)**: Malihe Nobakht Kooshkghazi, Salman Ahmadi-Asl, Andre L. F. de Almeida
- **Copyright**: Copyright © 2026 Malihe Nobakht Kooshkghazi, Salman Ahmadi-Asl, Andre L. F. de Almeida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04989 (`arXiv:2504.04989v3`); arXiv math.NA (2026-03-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algorithms, lemmas, propositions, and
theorems in Sections 2–5 of `elsarticle-template-num.tex` under
standard Lean axioms (with zero custom axioms or external theorem pillars):

- **Section 2 (Preliminary concepts, lines 140–454)**: Third-order tensors
  (`Fin n₃ → Matrix (Fin n₁) (Fin n₂) R`), frontal/lateral slices and mode-3 tubes, conjugation,
  unnormalized and unitary discrete Fourier transforms (`unnormDFT`, `Matrix.dftMatrix`,
  `Matrix.tFft`, `Matrix.tFftReal`, `Matrix.tIfftReal`), block-diagonal (`Matrix.blockDiagRect`)
  and block-circulant (`Matrix.tCirc`) operators, Kronecker DFT block-diagonalization (repaired
  Equation `(1)`), `Matrix.tUnfold`/`Matrix.tFold`, the Kilmer–Martin T-product (`Matrix.tMul`)
  and fast half-spectrum Fourier T-product (Algorithm 1), block tensor concatenations and Lemma 1,
  tensor transpose, T-symmetry, T-orthogonality, orthonormal lateral slices, `Matrix.tCirc`
  algebra properties (Lemma 3), Frobenius and spectral norms (Definition 5, Equation `(2)`,
  Lemma 2), T-positive semidefinite (`Matrix.IsTPSD`) and T-positive definite (`IsTPosDef`)
  tensors (Definition 9, Lemmas 4, 8, 10, repaired Lemma 11), T-eigenvalues and spectral positivity
  (Definition 10, Lemma 5), full/ordered T-SVD (`Matrix.IsFullTSVD`, `Matrix.IsOrderedFullTSVD`),
  tubal rank (`Matrix.tubalRank`), truncated T-SVD (`truncTSVD`, `Matrix.tTruncateFDiag`), and the
  tensor Eckart–Young–Mirsky theorem (`Matrix.tEckartYoung_le`), full and thin T-QR decompositions
  (Algorithm 2), and the tensor Moore–Penrose pseudoinverse (`Matrix.tMoorePenroseReal`,
  Definition 11, Algorithm 3, and repaired Equation `(3)`).
- **Section 3 (Proposed randomized block Krylov method, lines 456–509)**: Deterministic iteration
  and factorization models for the classical randomized subspace method (Algorithm 4
  ) and the proposed randomized block Krylov method (Algorithm 5 ),
  given an explicit test sketch tensor $\mathcal{B}$ (correcting the input-dimension typo
  $n_1 \mapsto n_2$ in line 497 of Algorithm 5 and $\mathcal{K} \mapsto \mathcal{Y}_q$ in line 481
  of Algorithm 4).
- **Section 4 (Theoretical results, lines 511–811)**: T-projections and T-orthogonal projections
  (Definitions 12–13), orthogonal invariance and transpose-product identities for the tensor spectral
  norm (Lemmas 6–7), power-iteration spectral-norm inequality (Lemma 9), spectral-norm error
  bounds for the block Krylov basis and `IsBlockKrylovOutput` (Theorem 12 , Equations
  `(8)`–`(11)` / `\eqref{mn1}`, `\eqref{mn24}`–`\eqref{mn26}`, and Theorem 13), Pythagorean
  Frobenius decomposition under tensor orthogonality (Lemma 14), orthogonal projection identity for
  the reduced-space truncated T-SVD (Lemma 15 ), subspace Eckart–Young–Mirsky
  `IsLeast` optimality (Equation `(13)` ), and the Frobenius-norm approximation error
  bound (Theorem 16), jointly instantiated on a concrete non-degenerate full-rank
  $3 \times 3 \times 3$ witness.
- **Section 5 (Experimental formulations, lines 813–965)**: Tensor element count (`numElements`),
  MSE (`tMSE`), PSNR (`tPSNR`), and relative error (`tRelError`) metrics; the three synthetic
  singular-value decay profiles and truncation error identities of Example 1; and the variational
  equivalence between the single-variable and two-variable tensor completion problems
  (Equations `(14)`–`(15)`, `\eqref{MinRankCompl2}` and `\eqref{MinRankCompl3}`) together with
  monotone objective descent of alternating least-squares (ALS) updates
  (`\eqref{Step1}`–`\eqref{Step2}`, including concrete `truncTSVDOp` via
  `Matrix.exists_orderedFullTSVD` and `Matrix.tEckartYoung_le`) in Example 3.
- **Boundary of formalization**: Empirical MATLAB execution timings, pseudorandom Gaussian sampling
  (`randn`), and visual/PSNR benchmarks on the `peppers`, `baboon`, `house`, and Kodak image
  datasets (Examples 2 and 4 and the numerical plots in Examples 1 and 3) are experimental
  evaluations rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2504_04989.lean`](Papers/arxiv_2504_04989/): Top-level root module importing and
  re-exporting all ten formalization submodules.
- [`Papers/arxiv_2504_04989/BlockTensors.lean`](Papers/arxiv_2504_04989/BlockTensors.lean): Third-order slice/tube
  helpers (`frontalSlice`, `lateralSlice`, `tube`), `tConj`, `tRange`, Algorithm 1
  (`fastTProduct_eq_tMul`), T-product powers (`tPow`), Lemma 3 `Matrix.tCirc` homomorphism
  properties (`tCirc_algebra_properties`), block concatenations (`blockTensor2x2`, Lemma 1
  `blockTensor_tMul_properties`, `hCatFamily`, `tBlockDiag`), and lateral slicing (`takeLateral`,
  `dropLateral`).
- [`Papers/arxiv_2504_04989/Norms.lean`](Papers/arxiv_2504_04989/Norms.lean): Tensor spectral norm (`tSpectralNorm`,
  Definition 5), unitary Kronecker DFT diagonalization
  (`dftMatrix_kronecker_mul_tCirc_mul_conjTranspose`), Fourier Parseval identity (Equation `(2)` via
  `Matrix.blockDiagRect`), submultiplicativity (Lemma 2 `tSpectralNorm_tMul_le`), orthogonal
  invariance (Lemma 6 `tSpectralNorm_tMul_isTOrthogonal`), transpose-product spectral identities
  (Lemma 7), and Pythagorean Frobenius norm identity (Lemma 14).
- [`Papers/arxiv_2504_04989/Projections.lean`](Papers/arxiv_2504_04989/Projections.lean): T-projections and T-orthogonal
  projections (`IsTProjection`, `IsTOrthogonalProjection`, Definitions 12–13) and power-iteration
  spectral norm inequality (Lemma 9 `tSpectralNorm_tMul_le_pow`).
- [`Papers/arxiv_2504_04989/SpectralPositivity.lean`](Papers/arxiv_2504_04989/SpectralPositivity.lean): T-positive
  semidefinite (`Matrix.IsTPSD`) and T-positive definite (`IsTPosDef`) characterizations (Definition
  9), block-circulant positivity characterization (Lemma 4), congruence and power closure (Lemmas 8
  and 10), single-summand Loewner spectral-norm monotonicity (repaired Lemma 11), and T-eigenvalues
  with spectral positivity characterization (Definition 10, Lemma 5).
- [`Papers/arxiv_2504_04989/TruncatedTSVD.lean`](Papers/arxiv_2504_04989/TruncatedTSVD.lean): Singular-tube spectral norm
  (`tSigmaMax`), lateral-slice truncated T-SVD and residual (`truncTSVD`, `truncTSVDCompl`),
  orthogonal decomposition (Equation `(12)`), tensor Eckart–Young–Mirsky `IsLeast` optimality
  (Equation `(13)` via `Matrix.tTruncateFDiag` and `Matrix.tEckartYoung_le`), and fast
  half-spectrum thin and full T-QR bridges (Algorithm 2).
- [`Papers/arxiv_2504_04989/PseudoinverseBridge.lean`](Papers/arxiv_2504_04989/PseudoinverseBridge.lean): Fast
  half-spectrum tensor Moore–Penrose pseudoinverse (`fastTPinv`, Algorithm 3), orthogonal
  projections `A * A†` and `A† * A`, and repaired Equation `(3)` identities for full T-SVD and
  reduced-rank factorizations.
- [`Papers/arxiv_2504_04989/KrylovAlgorithms.lean`](Papers/arxiv_2504_04989/KrylovAlgorithms.lean): Classical randomized
  subspace method (Algorithm 4: `classicalSubspaceIterate`, `ClassicalSubspaceOutput`,
  `IsClassicalSubspaceOutput`, `classicalSubspaceApprox`) and proposed randomized block Krylov method
  (Algorithm 5 & unnumbered `\eqref{mn27}`: `blockKrylovBlock`, `blockKrylovK`, `blockKrylovZ`,
  `BlockKrylovOutput`, `IsBlockKrylovOutput`, `blockKrylovApprox`), existence and tubal-rank
  bounds, and concrete $3 \times 3 \times 3$ full-rank witness definitions.
- [`Papers/arxiv_2504_04989/KrylovBounds.lean`](Papers/arxiv_2504_04989/KrylovBounds.lean): Spectral-norm error bounds
  (Theorem 12, Equations `(8)`–`(11)`, Theorem 13) and Frobenius-norm error bounds (Lemma 15,
  Equation `(13)` `isLeast_subspace_truncTSVD`, Theorem 16) both generally and wired directly to
  `IsBlockKrylovOutput`, plus the joint $3 \times 3 \times 3$ satisfaction witness
  `witnessTensor3x3x3_joint_satisfaction`.
- [`Papers/arxiv_2504_04989/Applications.lean`](Papers/arxiv_2504_04989/Applications.lean): Section 5 metrics
  (`numElements`, `tMSE`, `tPSNR`, `tRelError`), Example 1 synthetic decay profiles and norms, and
  Example 3 tensor completion mask projections (`Matrix.tHadamard`, `Matrix.tOnes`), joint
  variational equivalence (Equations `(14)`–`(15)`, `\eqref{MinRankCompl2}` ↔
  `\eqref{MinRankCompl3}`), and monotone objective descent for `alsIterate` and concrete
  `truncTSVDOp`.
- [`Papers/arxiv_2504_04989/Errata.lean`](Papers/arxiv_2504_04989/Errata.lean): Compiling counterexamples and sharp
  repairs for Equation `(1)`, Equation `(3)`, and Equation `(4)` / Lemma 11 on canonical
  `TProduct` and `BlockToeplitzDFT` carriers.
- [Formalization Notes](#formalization-notes): Detailed mathematical summary of source
  statement discrepancies, counterexamples, and repairs.

## Formalization Notes

This document records three mathematical discrepancies identified in the compiled source manuscript
`elsarticle-template-num.tex` (*Randomized block Krylov method for
approximation of truncated tensor SVD*, `arXiv:2504.04989`), together with compiling counterexamples
and sharp repaired theorems formalized under standard Lean axioms in
[`Papers/arxiv_2504_04989/Errata.lean`](Papers/arxiv_2504_04989/Errata.lean).

### 1. Normalization Factor in Block-Circulant DFT Diagonalization — Equation `(1)` (, line 191)

- **Source statement**: Definition 1 (lines 148–161) defines the unnormalized $n \times n$ discrete
  Fourier transform matrix $F_n$ with entries $(F_n)_{j,k} = e^{-2\pi i jk / n}$, satisfying
  $F_n^* F_n = F_n F_n^* = n I_n$ and $F_n^{-1} = F_n^* / n$. Equation `(1)` (,
  line 191) then states that for $\mathcal{X} \in \mathbb{R}^{n_1 \times n_2 \times n_3}$,
  $$\overline{X} = (F_{n_3} \otimes I_{n_1})\,\mathtt{bcirc}(\mathcal{X})\,(F_{n_3}^* \otimes I_{n_2}).$$
- **Discrepancy**: Because $F_{n_3}$ is unnormalized ($F_{n_3} F_{n_3}^* = n_3 I_{n_3}$), conjugating
  $\mathtt{bcirc}(\mathcal{X})$ by $F_{n_3} \otimes I_{n_1}$ and $F_{n_3}^* \otimes I_{n_2}$
  scales the block-diagonal Fourier matrix by $n_3$, yielding $n_3 \overline{X}$ rather than
  $\overline{X}$ whenever $n_3 \ne 1$.
- **Counterexample and repair (`Errata.lean`, `Norms.lean`)**:
  - `erratumEq1CounterexampleTensor : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ` (both frontal slices equal
    to $[1]$) witnesses
    $(F_2 \otimes I_1)\,\mathtt{bcirc}(\mathcal{X})\,(F_2^* \otimes I_1) \ne \overline{X}$
    (`erratum_eq1_unnormDFT_counterexample`, with $(0,0),(0,0)$ entry $4 \ne 2$).
  - Three equivalent sharp identities are proved on `Matrix.tCirc`, `Matrix.blockDiagRect`,
    `Matrix.tFftReal`, `Matrix.dftMatrix`, and `unnormDFT`:
    1. Unnormalized DFT with factor $n_3$ (`erratum_eq1_unnormDFT_repaired`):
       $(F_{n_3} \otimes I_{n_1})\,\mathtt{bcirc}(\mathcal{X})\,(F_{n_3}^* \otimes I_{n_2}) = n_3\,\overline{X}$.
    2. Unnormalized DFT with $F_{n_3}^{-1}$ on the right (`erratum_eq1_unnormDFT_inv_repaired`):
       $(F_{n_3} \otimes I_{n_1})\,\mathtt{bcirc}(\mathcal{X})\,(F_{n_3}^{-1} \otimes I_{n_2}) = \overline{X}$.
    3. Normalized unitary DFT $\widetilde{F}_{n_3} = F_{n_3} / \sqrt{n_3}$
       (`erratum_eq1_unitaryDFT_repaired` / `dftMatrix_kronecker_mul_tCirc_mul_conjTranspose` in
       `Norms.lean`):
       $(\widetilde{F}_{n_3} \otimes I_{n_1})\,\mathtt{bcirc}(\mathcal{X})\,(\widetilde{F}_{n_3}^* \otimes I_{n_2}) = \overline{X}$.

### 2. Full vs. Reduced T-SVD Factors in Moore–Penrose Projectors — Equation `(3)` (, lines 386–389)

- **Source statement**: Lines 366–368 define the full T-SVD $\mathcal{A} = \mathcal{U} * \mathcal{S} * \mathcal{V}^\top$
  of $\mathcal{A} \in \mathbb{R}^{n_1 \times n_2 \times n_3}$ with square orthogonal tensors
  $\mathcal{U} \in \mathbb{R}^{n_1 \times n_1 \times n_3}$ and
  $\mathcal{V} \in \mathbb{R}^{n_2 \times n_2 \times n_3}$. Equation `(3)` (,
  lines 386–389) states that
  $$\mathcal{A} * \mathcal{A}^\dagger = \mathcal{U} * \mathcal{U}^\top, \qquad \mathcal{A}^\dagger * \mathcal{A} = \mathcal{V} * \mathcal{V}^\top.$$
- **Discrepancy**: When $\mathcal{U}$ and $\mathcal{V}$ are full square orthogonal tensors
  (Definition 8, line 330), $\mathcal{U} * \mathcal{U}^\top = \mathcal{I}_{n_1}$ and
  $\mathcal{V} * \mathcal{V}^\top = \mathcal{I}_{n_2}$ identically, whereas
  $\mathcal{A} * \mathcal{A}^\dagger = \mathcal{U} * (\mathcal{S} * \mathcal{S}^\dagger) * \mathcal{U}^\top$
  and $\mathcal{A}^\dagger * \mathcal{A} = \mathcal{V} * (\mathcal{S}^\dagger * \mathcal{S}) * \mathcal{V}^\top$,
  which fail to equal $\mathcal{I}_{n_1}$ or $\mathcal{I}_{n_2}$ whenever $\mathcal{A}$ is
  rank-deficient. (Equality with $\mathcal{U}_r * \mathcal{U}_r^\top$ and
  $\mathcal{V}_r * \mathcal{V}_r^\top$ holds when $\mathcal{U}_r, \mathcal{V}_r$ are restricted
  to the $r$ active singular tubes with invertible middle factor $\mathcal{S}_r$.)
- **Counterexample and repair (`Errata.lean`, `PseudoinverseBridge.lean`)**:
  - `erratumEq3Tensor : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ` with single frontal slice
    $\mathrm{diag}(1, 0)$ satisfies `Matrix.IsFullTSVD` with
    $\mathcal{U} = \mathcal{V} = \mathcal{I}_2$ (`erratumEq3Tensor_isFullTSVD`) and
    $\mathcal{A}^\dagger = \mathcal{A}$ (`erratumEq3Tensor_isTMoorePenroseReal`,
    `tMoorePenroseReal_erratumEq3Tensor`), while
    $\mathcal{A} * \mathcal{A}^\dagger = \mathcal{A} \ne \mathcal{I}_2 = \mathcal{U} * \mathcal{U}^\top$
    (`erratum_eq3_left_counterexample`, `erratum_eq3_right_counterexample`).
  - `erratum_eq3_repaired` (and `tMul_tMoorePenroseReal_eq_of_isFullTSVD` /
    `tMoorePenroseReal_tMul_eq_of_isFullTSVD` in `PseudoinverseBridge.lean`) establishes the general
    full T-SVD identities
    $\mathcal{A} * \mathcal{A}^\dagger = \mathcal{U} * (\mathcal{S} * \mathcal{S}^\dagger) * \mathcal{U}^\top$
    and $\mathcal{A}^\dagger * \mathcal{A} = \mathcal{V} * (\mathcal{S}^\dagger * \mathcal{S}) * \mathcal{V}^\top$,
    while `erratum_eq3_reducedRank_repaired` (and
    `tMul_tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv` /
    `tMoorePenroseReal_tMul_eq_of_isTOrthonormalCols_mul_inv` in `PseudoinverseBridge.lean`)
    recovers $\mathcal{A} * \mathcal{A}^\dagger = \mathcal{U}_r * \mathcal{U}_r^\top$ and
    $\mathcal{A}^\dagger * \mathcal{A} = \mathcal{V}_r * \mathcal{V}_r^\top$ for reduced-rank
    factorizations $\mathcal{A} = \mathcal{U}_r * \mathcal{S}_r * \mathcal{V}_r^\top$.

### 3. Spectral-Norm Inequality for Sums of Positive Semidefinite Matrices and Tensors — Equation `(4)` (, line 591) and Lemma 11 (, line 595)

- **Source statement**: Equation `(4)` (, line 591) states that for symmetric
  positive semidefinite matrices $A_1, \dots, A_m \in \mathbb{R}^{n \times n}$,
  $$\left\|\sum_{i=1}^m A_i\right\|_2^2 \ge \sum_{i=1}^m \|A_i\|_2^2,$$
  and Lemma 11 (, line 595) states the corresponding inequality
  $\|\sum_{i=1}^m \mathcal{A}_i\|_2^2 \ge \sum_{i=1}^m \|\mathcal{A}_i\|_2^2$ for T-symmetric
  T-positive semidefinite tensors $\mathcal{A}_1, \dots, \mathcal{A}_m$.
- **Discrepancy**: The squared spectral norm is not superadditive on sums of positive semidefinite
  operators with orthogonal ranges: for $A_1 = \mathrm{diag}(1, 0)$ and $A_2 = \mathrm{diag}(0, 1)$,
  $A_1 + A_2 = I_2$ has $\|A_1 + A_2\|_2^2 = 1 < 2 = \|A_1\|_2^2 + \|A_2\|_2^2$. In the proof of
  Theorem 12 (line 608), only the single-summand Loewner monotonicity bound
  $\|\sum_{i=1}^m \mathcal{A}_i\|_2^2 \ge \|\mathcal{A}_j\|_2^2$ for each $j \in \{1, \dots, m\}$
  is needed, which holds for every finite family of positive semidefinite summands.
- **Counterexamples and repairs (`Errata.lean`, `SpectralPositivity.lean`)**:
  - `erratum_eq4_matrix_counterexample` constructs `erratumMatA₁ = diag(1, 0)` and
    `erratumMatA₂ = diag(0, 1)` with $\|A_1 + A_2\|_2^2 < \|A_1\|_2^2 + \|A_2\|_2^2$, and
    `erratum_lemma11_tensor_counterexample` constructs the corresponding $2 \times 2 \times 1$
    T-symmetric `Matrix.IsTPSD` tensors `erratumTensorA₁` and `erratumTensorA₂`.
  - `erratum_eq4_matrix_repaired_le` / `erratum_eq4_matrix_repaired_sq_le` and
    `erratum_lemma11_tensor_repaired_le` / `erratum_lemma11_tensor_repaired_sq_le` (as well as
    `tSpectralNorm_le_sum_of_isTPSD` and `tSpectralNorm_sq_le_sum_sq_of_isTPSD` in
    `SpectralPositivity.lean`) prove the sharp single-summand bounds
    $\|\mathcal{A}_j\|_2 \le \|\sum_{i \in s} \mathcal{A}_i\|_2$ and
    $\|\mathcal{A}_j\|_2^2 \le \|\sum_{i \in s} \mathcal{A}_i\|_2^2$ for every $j \in s$.
