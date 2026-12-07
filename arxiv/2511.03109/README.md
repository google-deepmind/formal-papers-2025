# Parametric Hierarchical Matrix Approximations to Kernel Matrices (`arXiv:2511.03109v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, hierarchical matrix and tensor-train
constructions, exact offline/online and matrix-vector multiplication algorithms, lemmas, and
computational/storage complexity bounds of Abraham Khan, Chao Chen, Vishwas Rao, and Arvind K.
Saibaba, *Parametric Hierarchical Matrix Approximations to Kernel Matrices* (`arXiv:2511.03109v2`).

All declarations in this formalization are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, and `Quot.sound`), with no external `megatheorem` axioms and no unproved
conjecture or preprint hypotheses.

## Formalization Notes

Source: Abraham Khan, Chao Chen, Vishwas Rao, and Arvind K. Saibaba,
*Parametric Hierarchical Matrix Approximations to Kernel Matrices*, `arXiv:2511.03109v2`
(`main_draft.tex`, submitted 2025-11-06).

During the Lean 4 formalization, three minor index/transpose and intermediate-bound discrepancies
in the compiled manuscript were identified. Each is accompanied by a compiling counterexample on
genuine carriers under the paper's standing assumptions in
`Papers/arxiv_2511_03109/Witnesses.lean`, together with a proof of the corresponding repaired
statement.

### 1. Index order of the univariate transfer factor $\mathbf{E}_{\sigma', k}$ (Section 3.6.1 and Lemma 1)

- **Location**: Section 3.6.1 (`main_draft.tex`, line 507) and Appendix A.3, Lemma 1
  (`main_draft.tex`, lines 1702–1705).
- **Statement in source**: Section 3.3 (`main_draft.tex`, line 407) defines the univariate
  cluster-basis factor entries by
  $[\mathbf{U}_{\sigma, k}]_{i, j} = \ell_j^{(B_{\sigma, k})}([\boldsymbol{x}_{\sigma, i}]_k)$
  with point rows $1 \le i \le n_\sigma$ and polynomial basis columns $1 \le j \le p_s$. Section
  3.6.1 (line 507) writes the transfer factor entries as
  $[\mathbf{E}_{\sigma', k}]_{i, j} = \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$, and
  Lemma 1 asserts
  $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$ for
  $\mathbf{E}_{\sigma'} = \mathbf{E}_{\sigma', d} \otimes \cdots \otimes \mathbf{E}_{\sigma', 1}$.
- **Discrepancy and repair**: As derived in the proof of Lemma 1 (`main_draft.tex`, lines
  1708–1709),
  $$\ell_i^{(B_{\sigma, k})}(x)
    = \sum_{j=1}^{p_s} \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})\,
      \ell_j^{(B_{\sigma', k})}(x),$$
  so matching the $(r, i)$ entry of
  $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_{\sigma, k} = \mathbf{U}_{\sigma', k} \mathbf{E}_{\sigma', k}$
  requires the transposed indexing
  $[\mathbf{E}_{\sigma', k}]_{j, i} = \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$.
  With the literal $(i, j)$ indexing of line 507, $\mathbf{E}_{\sigma', k}$ is not symmetric for
  $p_s \ge 2$ on a dyadic half-interval, and
  $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$ does
  not hold.
- **Counterexample and amended theorem**:
  - `Papers.arxiv_2511_03109.errata_lem_transfer_literal_counterexample`
    (`Papers/arxiv_2511_03109/Witnesses.lean`): on $d = 1$, $B = [0, 1]$, $l_{\max} = 1$,
    $n = 4$, $p_s = 2$, and the uniform 4-point cloud $X = (0, 1/4, 3/4, 1) \subset [0, 1]$
    ($C_{\mathrm{leaf}} = 2$, $n_\nu \le 4 / 2^{\mathrm{level}(\nu)}$ for all nodes $\nu$), proves
    that the literal line-507 factor violates
    $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}^{\mathrm{lit}}$
    on the left child $\sigma'$, whereas `transferMat` satisfies equality on the same instance.
  - `Papers.arxiv_2511_03109.lem_transfer` and
    `Papers.arxiv_2511_03109.lem_transfer_bisectClusterTree`
    (`Papers/arxiv_2511_03109/ClusterBasis.lean`): prove
    $\mathbf{\Gamma}_{\sigma'} \mathbf{U}_\sigma = \mathbf{U}_{\sigma'} \mathbf{E}_{\sigma'}$ for
    all $d \ge 0$ and $p_s > 0$ using `transferFactor`
    ($[\mathbf{E}_{\sigma', k}]_{j, i} = \ell_i^{(B_{\sigma, k})}(\eta_j^{(B_{\sigma', k})})$).

### 2. Omitted transpose on $\mathbf{R}_b$ in Equation (14) (Section 4.2.1) and Section 4.5.2

- **Location**: Section 4.2.1, Equation (14) (`main_draft.tex`, line 619) and Section 4.5.2
  (`main_draft.tex`, line 845).
- **Statement in source**: Line 619 writes the parametric $\mathcal{H}^2$-matrix far-field block as
  $\mathbf{U}_\sigma (\mathbf{L}_b \mathbf{H}_b(\boldsymbol{\theta}) \mathbf{R}_b) \mathbf{U}_\tau^\top$,
  and line 845 writes the $d = 2$ coupling-vector product as
  $\mathbf{C}_b(\bar{\boldsymbol{\theta}})\widehat{\boldsymbol{x}} =
  \mathbf{L}_b \mathbf{H}_b(\bar{\boldsymbol{\theta}}) \mathbf{R}_b \widehat{\boldsymbol{x}}$.
- **Discrepancy and repair**: Since $\mathbf{H}_b(\boldsymbol{\theta}) \in
  \mathbb{R}^{r_{b, d} \times r_{b, d + d_\theta}}$ and
  $\mathbf{R}_b \in \mathbb{R}^{p_s^d \times r_{b, d + d_\theta}}$ (`main_draft.tex`, lines 603,
  833–836, 1768–1771), the coupling matrix is
  $\mathbf{C}_b(\boldsymbol{\theta}) = \mathbf{L}_b \mathbf{H}_b(\boldsymbol{\theta}) \mathbf{R}_b^\top$
  as stated on lines 621, 838, 847, 1785, and 1789. Even when $r_{b, d + d_\theta} = p_s^d$ so
  that the untransposed product $\mathbf{H}_b(\boldsymbol{\theta}) \mathbf{R}_b$ is square and
  conformable, omitting the transpose on $\mathbf{R}_b$ does not agree with
  $\mathbf{S}_b \mathbf{H}_b(\boldsymbol{\theta}) \mathbf{T}_b^\top$ or with
  $\mathbf{C}_b(\bar{\boldsymbol{\theta}})\widehat{\boldsymbol{x}}$.
- **Counterexample and amended theorems**:
  - `Papers.arxiv_2511_03109.errata_ff_h2_approx_untransposed_counterexample`
    (`Papers/arxiv_2511_03109/Witnesses.lean`): on $d = 1$, $d_\theta = 1$, $l_{\max} = 2$,
    $n = 8$, $p_s = 2$, $p_\theta = 1$, $B = [0, 1]$, $B_\theta = [1/4, 1]$, a genuine far-field
    block $b \in A_{\mathcal{T}_{I \times I}}$, and TT rank profile $(1, 2, 2, 1)$ (where
    $\mathbf{R}_b \in \mathbb{R}^{2 \times 2}$), refutes both untransposed products while verifying
    equality with $\mathbf{R}_b^\top$.
  - `Papers.arxiv_2511_03109.offlinePhase3_eq` (`Papers/arxiv_2511_03109/PTTK.lean`),
    `Papers.arxiv_2511_03109.paramH2MatrixOnline_eq_paramHMatrixOnline`
    (`Papers/arxiv_2511_03109/ParametricH2MVM.lean`), and
    `Papers.arxiv_2511_03109.ttmvCoupleMulVec_fin_two`
    (`Papers/arxiv_2511_03109/ModifiedH2MVM.lean`): prove the exact identities with
    $\mathbf{R}_b^\top$ (`pttkRightMatTranspose`).

### 3. Intermediate geometric-sum inequality in the proof of Lemma 2 (Appendix A.5.1)

- **Location**: Appendix A.5.1, proof of Lemma 2 (`main_draft.tex`, line 1878).
- **Statement in source**: To establish the cluster-tree cardinality bound of Lemma 2
  ($\sum_{\sigma \in \mathcal{T}_I} 1 \le 2n / C_{\mathrm{leaf}}$ with
  $C_{\mathrm{leaf}} = n / 2^{d l_{\max}}$), line 1878 writes the chain
  $$\sum_{\sigma \in \mathcal{T}_I} 1
    \le \frac{2^{d(l_{\max} + 1)} - 1}{2^d - 1}
    \le 2^{d(l_{\max} + 1)}
    \le \frac{2n}{C_{\mathrm{leaf}}}.$$
- **Discrepancy and repair**: Because $n / C_{\mathrm{leaf}} = 2^{d l_{\max}}$, one has
  $2^{d(l_{\max} + 1)} = 2^d \cdot 2^{d l_{\max}}$, which exceeds
  $2n / C_{\mathrm{leaf}} = 2 \cdot 2^{d l_{\max}}$ whenever $d \ge 2$ (including the paper's
  standing $d = 3$ complexity setting in Section 5.1). However, Lemma 2's stated cardinality bound
  holds for all $d \ge 1$ and $n \ge 1$ directly from the geometric-series inequality
  $(2^{d(l_{\max} + 1)} - 1) / (2^d - 1) \le 2 \cdot 2^{d l_{\max}}$ since $2^d \ge 2$.
- **Counterexample and amended theorem**:
  - `Papers.arxiv_2511_03109.errata_ct_estimates_proof_step_counterexample`
    (`Papers/arxiv_2511_03109/Witnesses.lean`): for $d = 3$, $l_{\max} = 2$, $n = 64$
    ($C_{\mathrm{leaf}} = 1$), proves $2^{3(2 + 1)} = 512 \not\le 128 = 2n / C_{\mathrm{leaf}}$
    while confirming $|\mathcal{T}_I| = 73 \le 128$.
  - `Papers.arxiv_2511_03109.card_dyadicNode_le` (`Papers/arxiv_2511_03109/Estimates.lean`):
    proves $\sum_{\sigma \in \mathcal{T}_I} 1 \le 2n / C_{\mathrm{leaf}}$ for all $d \ge 1$ and
    $n \ge 1$.

## Source & Attribution

- **Title**: *Parametric Hierarchical Matrix Approximations to Kernel Matrices*
- **Author(s)**: Abraham Khan, Chao Chen, Vishwas Rao, Arvind K. Saibaba
- **Copyright**: Copyright © 2025 Abraham Khan, Chao Chen, Vishwas Rao, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03109 (`arXiv:2511.03109v2`, submitted 2025-11-06); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical content of Sections 1–5 and Appendices A.1–A.7 of
`arXiv:2511.03109v2` inside `namespace Papers.arxiv_2511_03109` under standard Lean axioms:

1. **Parametric kernels, Chebyshev-Lagrange interpolation, and tensor algebra (Sections 1–2)**:
   parametric kernel matrices $\mathbf{K}(X, X; \boldsymbol{\theta})$, isotropic and
   translation-invariant kernels (`IsIsotropicKernel.isTranslationInvariant`), univariate and
   multidimensional first-kind Chebyshev nodes and Lagrange basis polynomials, the three kernel
   interpolants $\phi^{(\sigma \times \tau)}$ (Equation (2)),
   $\varphi^{(\sigma \times \tau)}$ (Equation (3)), and $\psi$ (Equation (4)),
   the tensor Chebyshev norm, general mode-$k$ tensor-matrix products (`tensorModeProduct`), and
   column-major TT-core unfoldings $\mathbf{G}^{\{1\}}$ and $\mathbf{G}^{\{2\}}$.
2. **Cluster trees, nested cluster bases, block cluster trees, and $\mathcal{H}$/$\mathcal{H}^2$
   matrices (Section 3 & Appendices A.1–A.3)**:
   dyadic spatial bisection cluster trees (Definition 1, ConstructClusterTree),
   face-splitting cluster bases $\mathbf{U}_\sigma$, child-to-parent row selection matrices
   $\mathbf{\Gamma}_{\sigma'}$, Kronecker transfer matrices $\mathbf{E}_{\sigma'}$, Lemma 1
   (`lem_transfer`), strong-admissibility block cluster trees (Algorithm 1,
   ConstructBlockClusterTree),
   the Grasedyck–Hackbusch sparsity bound $C_{\mathrm{sp}} \le 3^d \cdot 2^d$
   (`sparsityConstant_le_cube`), standard $\mathcal{H}$- and $\mathcal{H}^2$-matrix block assembly,
   and exact correctness of `FastForward`, `FastBackward`,
   $\mathcal{H}$-MVM, and $\mathcal{H}^2$-MVM.
3. **Parametric $\mathcal{H}$- and $\mathcal{H}^2$-matrices, PTTK, and Modified $\mathcal{H}^2$-MVM
   (Section 4 & Appendices A.4, A.7)**:
   Definitions 2 and 3, far-field $\Delta$-way PTTK tensors
   $\boldsymbol{\mathcal{M}}_b$, online parameter contraction $\mathbf{H}_b(\boldsymbol{\theta})$,
   spatial factors $\mathbf{L}_b$ and $\mathbf{R}_b^\top$ (Appendix A.4),
   Phase 3 offline recurrences (`offlinePhase3_eq`), near-field $(d_\theta + 1)$-way
   parameter-interpolated TT approximations (Equations (19) and (20)),
   full offline/online pipelines (`paramH2MatrixOnline_eq_paramHMatrixOnline`), $\mathcal{H}^2$-HCA
   compressed coupling factorizations, and vec-Kronecker inductive correctness of
   Modified $\mathcal{H}^2$-Matrix MVM (`modifiedH2MVM_eq_mulVec`) for all spatial
   dimensions $d \ge 0$ along with the explicit $d = 2$ expansion (`ttmvCoupleMulVec_fin_two`).
4. **Tree estimates, translation invariance, and complexity analysis (Section 5 & Appendices
   A.5–A.6)**:
   Lemma 2, Lemma 3, translation-invariant far-field
   coupling equivalence (`pttkTensor_eq_of_gridOffset_eq`) and unique-class count bound
   $M_A \le 7^d (l_{\max} + 1) \le 7^d (\log_2(n) + 1)$ (`uniqueFarFieldCouplingCount_le`,
   `uniqueFarFieldCouplingCount_le_logb_two`), and closed-form linear and log-linear upper bounds
   matching Tables 1 and 2.

Empirical Python runtime/error plots in Section 6 and heuristic pivot-selection rules inside
adaptive cross approximation (`TT-cross` / `ACA`) are experimental/heuristic rather than
mathematical theorems; the algebraic TT and ACA factor structures they produce are modeled directly
via `TensorTrain.TTDecomposition`, `HMatrixFactors`, `H2HCAFactors`, `ParamH2OfflineFactors`, and
`ParamHMatrixOfflineFactors`, and instantiated on the three-dimensional Squared-Exponential kernel
from Table 3 as well as a non-scalar two-dimensional rank-2 configuration (`Witnesses.lean`). Minor
index/transpose and intermediate-step discrepancies in the manuscript are documented in
`## Formalization Notes`.

## Module Map

### Shared Foundation Modules (`PaperLib/`)

- `PaperLib/LinearAlgebra/Matrix/FaceSplit.lean`: Row-wise face-splitting products
  ($\ltimes$), iterated face-splitting/Kronecker mixed-product duality, and little-endian
  `reshapeVec`/`flattenMat` vec-Kronecker identities.
- `PaperLib/NumericalAnalysis/LinearAlgebra/ClusterTree.lean`: Abstract `ClusterTree.Tree`
  hierarchy, axis-aligned hyperboxes `ClusterTree.Box` with diameter, distance, and strong
  admissibility, and $2^d$-ary spatial dyadic bisection cluster trees
  `ClusterTree.bisectClusterTree`.

### Paper Modules (`Papers/arxiv_2511_03109/`)

- `Papers/arxiv_2511_03109.lean`: Top-level umbrella module exporting the formalization.
- `Papers/arxiv_2511_03109/Defs.lean`: Parametric kernels, Chebyshev-Lagrange interpolants
  $\phi, \varphi, \psi$, tensor Chebyshev norm, mode-$k$ products, and TT-core unfoldings.
- `Papers/arxiv_2511_03109/ClusterBasis.lean`: Cluster index embeddings, row selection matrices
  $\mathbf{\Gamma}_{\sigma'}$, cluster bases $\mathbf{U}_\sigma$, transfer matrices
  $\mathbf{E}_{\sigma'}$, and Lemma 1 (`lem_transfer`).
- `Papers/arxiv_2511_03109/BlockClusterTree.lean`: Spatial bisection specification, block cluster
  tree $\mathcal{T}_{I \times I}$, far-field/near-field leaf partition, and
  $C_{\mathrm{sp}} \le 3^d \cdot 2^d$.
- `Papers/arxiv_2511_03109/HMatrix.lean`: Standard $\mathcal{H}$- and $\mathcal{H}^2$-matrices,
  coupling matrices $\mathbf{W}_b$, `FastForward`/`FastBackward`, and fast MVM correctness.
- `Papers/arxiv_2511_03109/PTTK.lean`: Parametric $\mathcal{H}$- and $\mathcal{H}^2$-matrix
  definitions, $\Delta$-way PTTK factorization, Phase 3 offline recurrences, and online contraction.
- `Papers/arxiv_2511_03109/NearFieldPTTK.lean`: Near-field $(d_\theta + 1)$-way PTTK tensors and
  compressed TT near-field block evaluation.
- `Papers/arxiv_2511_03109/ParametricH2MVM.lean`: Full offline/online parametric $\mathcal{H}$-
  and $\mathcal{H}^2$-matrix pipelines, parametric $\mathcal{H}$-MVM, and $\mathcal{H}^2$-HCA.
- `Papers/arxiv_2511_03109/ModifiedH2MVM.lean`: Implicit TT-coupling contraction loops and
  correctness of Modified $\mathcal{H}^2$-Matrix MVM.
- `Papers/arxiv_2511_03109/Estimates.lean`: Uniformity leaf bound, Lemmas 2 and 3,
  and translation-invariant coupling count $M_A$.
- `Papers/arxiv_2511_03109/Complexity.lean`: Offline/online FLOPs, storage, kernel-evaluation,
  and MVM complexity bounds (Tables 1 and 2).
- `Papers/arxiv_2511_03109/Witnesses.lean`: Three-dimensional Squared-Exponential configuration
  (`d = 3, lmax = 2, n = 64`) instantiating `HMatrixFactors`, `H2HCAFactors`, and
  `ParamH2OfflineFactors`, non-scalar two-dimensional rank-2 `ParamH2OfflineFactors` witness
  (`d = 2, pₛ = 2, n = 32`), degree-1 Chebyshev-Lagrange witness, and `## Formalization Notes`
  counterexamples.
