# Formalization of `arxiv-2506.01207`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Sharp error bounds for approximate eigenvalues and singular values from subspace
methods*
**Authors**: Irina-Beatrice Haas and Yuji Nakatsukasa (2025, `arXiv:2506.01207v2`)
**Umbrella**: `Papers.arxiv_2506_01207` (`Papers/arxiv-2506.01207.lean`)

## Source & Attribution

- **Title**: *Sharp error bounds for approximate eigenvalues and singular values from subspace methods*
- **Author(s)**: Irina-Beatrice Haas, Yuji Nakatsukasa
- **Copyright**: Copyright © 2025 Irina-Beatrice Haas, Yuji Nakatsukasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01207 (`arXiv:2506.01207v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Architecture

All results are formalized in Lean 4 (`v4.36.0`, `module` system) over arbitrary `RCLike`
scalar fields `𝕜` (covering both `ℝ` and `ℂ`) and arbitrary finite index types, with `0` `sorry`s
under standard Lean axioms.

### Reusable Foundations (`PaperLib/Analysis/Matrix/`)

- `PaperLib/Analysis/Matrix/PencilVariation.lean`:
  - First Hadamard (Hellmann–Feynman) variation over `[RCLike 𝕜]`, simple-eigenvalue sorted
    pencil differentiability (`Matrix.IsHermitian.hasDerivAt_pencil_eigenvalues₀_of_simple`),
    Rayleigh continuity (`Matrix.IsHermitian.continuousOn_re_inner_pencil_of_simple`), and `[0, 1]`
    integral variation (`Matrix.IsHermitian.eigenvalues₀_pencil_one_sub_zero_eq_integral_of_simple`)
    proved without assuming differentiability or continuity of eigenvectors a priori.
  - Unconditional one-sided right-Dini directional slope bounds and global integral/linear variation
    bounds (`Matrix.IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_integral`,
    `Matrix.IsHermitian.abs_eigenvalues₀_pencil_one_sub_zero_le_of_linear_bound`) across eigenvalue
    crossings.
  - Hermitian spectral-gap resolvent coercivity, Krylov–Bogoliubov–Weinstein linear bound,
    Kato–Temple product inequality, and Parlett's quadratic Rayleigh bound
    (`Matrix.IsHermitian.abs_rayleigh_sub_eigenvalues_le_sq_div_gap`), with `Fin 2` crossing and
    attainment witnesses.
- `PaperLib/Analysis/Matrix/JordanWielandtSpectrum.lean`:
  - Complete eigenspace, `ℝ`-spectrum, chiral reversal, positive-threshold multiplicity, and sorted
    `eigenvalues₀` theory for `Matrix.blockDilation X`, together with rectangular and square
    spectral gap transfer (`Matrix.le_abs_sub_eigenvalues_blockDilation`,
    `Matrix.le_abs_sub_eigenvalues_blockDilation_of_card_eq`) and a `2 × 1` witness.

### Paper Modules (`Papers/arxiv-2506.01207/`)

| Module | Scope |
| :--- | :--- |
| `SubspaceReductions.lean` | Unitary block partitions, Rayleigh–Ritz (Eq. (1)), subset Rayleigh–Ritz, Lanczos (`Matrix.IsArnoldiDecomp`), Petrov–Galerkin (Eq. (2)), HMT (`E = 0`), residual norm identities, and `Fin 2`/`Fin 4`/`Fin 5` witnesses |
| `ClusterBounds.lean` | Cluster submatrices/dilations, multiplicity-preserving `t = 0` embedding, Theorem 2 in path-gap, Weyl-gap, `inf'`, interval, singleton, and Rayleigh–Ritz forms, plus `Fin 2`/`Fin 3` witnesses |
| `SeparatedBounds.lean` | Single-column integral variation (Lemma 1 and its tail bounds) and Theorem 1 with multiplicity-1 clopen homotopy, path-gap, Weyl-gap, `inf'`, and global 1-to-1 correspondence |
| `SeparatedApplications.lean` | Asymptotic limit (Eq. (23)), quartic sharpness (Eq. (24)), Rayleigh–Ritz, approximate-gap, and Lanczos corollaries, and graded sharpness witness |
| `SingularValueBounds.lean` | Unitary Jordan–Wielandt Hadamard conjugation, repaired & generalized Theorem 3, square-complement and arbitrary-sign modulus bounds, Petrov–Galerkin and HMT SVD bounds, negative-`θ` counterexamples, and `3 × 2` witness |

## Source Correspondence Summary

| Source item (`main.tex`, `arXiv:2506.01207v2`) | Primary Lean declarations (`Papers.arxiv_2506_01207.*` / `PaperLib`) |
| :--- | :--- |
| Section 1, Eq. (1) (Rayleigh–Ritz structure) & residual norm | `Papers.arxiv_2506_01207.rayleighRitz_block_perturbation`, `eigenvalues₀_rayleighRitz_fromBlocks`, `norm_rayleighRitz_residual_col` |
| Section 1, Eq. (2) (Petrov–Galerkin structure) & PG residuals | `Papers.arxiv_2506_01207.petrovGalerkin_block_perturbation`, `petrovGalerkin_residual_inl_eq_zero`, `singularValues_petrovGalerkin_fromBlocks`, `norm_petrovGalerkin_left_residual_col`, `norm_petrovGalerkin_right_residual_col` |
| Section 1, Eq. (8) (Parlett bound) | `Matrix.IsHermitian.abs_rayleigh_sub_eigenvalues_le_sq_div_gap` (`PaperLib`) |
| Section 2, Lemma 1 & Eq. (12) | `Papers.arxiv_2506_01207.hasDerivAt_pencil_eigenvalues₀_of_simple` (recalling `Matrix.IsHermitian.hasDerivAt_pencil_eigenvalues₀_of_simple`), `Matrix.hadamard_first_variation_linear_rclike` (`PaperLib`) |
| Section 2, Eqs. (13)–(14) (integral tail bounds) | `Papers.arxiv_2506_01207.abs_eigenvalues₀_singleCol_sub_eq_abs_integral_of_simple`, `abs_eigenvalues₀_singleCol_sub_le_two_mul_integral_tail_of_simple`, `abs_eigenvalues₀_singleCol_sub_le_two_mul_integral` |
| Section 3.1, Theorem 1 & Eq. (18) | `Papers.arxiv_2506_01207.abs_eigenvalues₀_sub_le_of_separated_path_gap`, `exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap`, `exists_eigenvalues₀_abs_sub_le_of_separated_inf'`, `exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap`, `exists_embedding_abs_eigenvalues₀_sub_le_of_separated_inf'` |
| Sections 1 & 3.1, Eqs. (11) & (23) (asymptotic limit) | `Papers.arxiv_2506_01207.tendsto_separated_factor_nhds_zero` |
| Section 3.1, Eq. (24) (quartic sharpness) | `Papers.arxiv_2506_01207.abs_eigenvalues₀_sub_sq_div_le_quartic_of_scalar_compl`, `tendsto_separated_error_div_norm_sq_scalar_compl` |
| Section 3.2, Theorem 2 & Eq. (25) | `Papers.arxiv_2506_01207.abs_eigenvalues₀_sub_le_of_cluster_path_gap`, `exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap`, `exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_inf'`, `exists_embedding_abs_eigenvalues₀_sub_le_of_clusterInterval` |
| Section 4, Theorem 3 (SVD bound & repair) | `Papers.arxiv_2506_01207.exists_singularValues_abs_sub_le_of_svd_weyl_gap`, `exists_singularValues_abs_sub_le_of_svd_inf'`, `exists_singularValues_abs_sub_le_of_svd_card_eq`, `exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`, `svd_neg_theta_literal_counterexample`, `svd_neg_theta_modulus_resonance_counterexample` |
| Section 5.1 (RR, approx gap, Lanczos) | `Papers.arxiv_2506_01207.exists_embedding_rayleighRitz_separated_error_le`, `exists_embedding_rayleighRitz_cluster_error_le`, `exists_eigenvalues₀_abs_sub_le_of_approx_ritz_gap`, `exists_eigenvalues₀_lanczos_separated_error_le`, `rayleighRitz_subset_block_perturbation` |
| Section 5.2 (PG & HMT SVD) | `Papers.arxiv_2506_01207.exists_petrovGalerkin_singularValues_abs_sub_le`, `exists_hmt_singularValues_abs_sub_le` |

## Formalization Notes

1. **Omitted Nonnegativity Hypothesis `0 ≤ θ_i` in Theorem 3**:
   In `main.tex` (`arXiv:2506.01207v2`, Section 4, Theorem 3),
   $\widehat{\Sigma} = \mathrm{diag}(\theta_1, \ldots, \theta_k)$ is introduced in Section 1 (Eq. (2))
   via the singular value decomposition $Q_1^* A Q_2 = X \widehat{\Sigma} Y^*$, where
   $\theta_i \ge 0$ holds automatically. However, the standalone statement of Theorem 3 omits
   $\theta_i \ge 0$ while writing $|\theta_i|$ in
   $\delta_i = \min(|\theta_i|, \min_j |\theta_i - \sigma_j(A_2)|) - \sqrt{(\|E_i\|_2^2 + \|F_i\|_2^2)/2}$.
   Without $\theta_i \ge 0$:
   - Every singular value $\sigma \ge 0$ satisfies $|\sigma - \theta_1| \ge |\theta_1| > 0$ when
     $\theta_1 < 0$ and $E = F = 0$, refuting the literal conclusion
     (`Papers.arxiv_2506_01207.svd_neg_theta_literal_counterexample`, $3 \times 2$ block matrix
     with $\theta_1 = -2$, $E = 0$, $F = 0$, $A_2 = (3, 4)^\top$, $\delta_1 = 2$,
     $\delta'_{1,1} = 4$, $d_1 = 1/2$).
   - Even replacing $\theta_i$ by $|\theta_i|$ in the conclusion fails when $\theta_i < 0$ because
     $|\theta_i - \sigma_j(A_2)|$ measures distance to $+\sigma_j(A_2)$ rather than $-\sigma_j(A_2)$
     and misses the resonance $\theta_i = -\sigma_j(A_2)$
     (`Papers.arxiv_2506_01207.svd_neg_theta_modulus_resonance_counterexample`, $3 \times 2$
     real matrix with $\theta_1 = -2$, $E = 0$, $F = (1/5, 0)^\top$, $A_2 = (2, 0)^\top$,
     $|\theta_1 - \sigma_1(A_2)| = 4$, $\delta_1 > 9/5$, $\delta'_{1,1} > 19/5$,
     $d_1 (\|E_1\|_2^2 + \|F_1\|_2^2)/2 < 1/80 < |\sigma_r(A) - |\theta_1||$).
   - Adding `0 ≤ θ i` repairs Theorem 3 and simultaneously removes the unnecessary $m \neq n$
     dimension restriction (`Papers.arxiv_2506_01207.exists_singularValues_abs_sub_le_of_svd_weyl_gap`,
     `Papers.arxiv_2506_01207.exists_singularValues_abs_sub_le_of_svd_inf'`), with all downstream
     Petrov–Galerkin and HMT SVD bounds (`exists_petrovGalerkin_singularValues_abs_sub_le`,
     `exists_hmt_singularValues_abs_sub_le`) proved under standard Lean axioms. For square $A_2$,
     `Papers.arxiv_2506_01207.exists_singularValues_abs_sub_le_of_svd_card_eq` omits the zero-gap
     term, and `Papers.arxiv_2506_01207.exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`
     establishes an unconditional arbitrary-sign bound for $|\sigma_r(A) - |\theta_i||$ using
     $||\theta_i| - \sigma_l(A_2)|$.
2. **Harmless Proof-Exposition Notes**:
   - Proofs of Theorems 1 and 2 (`main.tex`, Sections 3.1 and 3.2): write $A + \widetilde{E} + t F$
     in place of $A_0 + \widetilde{E} + t F$.
   - Proof of Theorem 2 (`main.tex`, Section 3.2): writes
     $2 \|E_{\mathcal{I}}\|_2 |\int_0^1 t \|y(t)\|_2\,dt|$ before the next line uses
     $2 \|E_{\mathcal{I}}\|_2 |\int_0^1 t d_{\mathcal{I}} \|E_{\mathcal{I}}\|_2\,dt| = d_{\mathcal{I}} \|E_{\mathcal{I}}\|_2^2$.
   - Proof of Theorem 3 (`main.tex`, Section 4): with $M = \frac{1}{\sqrt{2}} \begin{pmatrix} I_k & -I_k \\
     I_k & I_k \end{pmatrix}$ and $E_{\mathrm{tot}} = \begin{pmatrix} 0 & F \\ E & 0 \end{pmatrix}$,
     one has $\widetilde{E} = E_{\mathrm{tot}} M^* = \frac{1}{\sqrt{2}} \begin{pmatrix} -F & F \\
     E & E \end{pmatrix}$ rather than $\frac{1}{\sqrt{2}} \begin{pmatrix} F & F \\ E & -E
     \end{pmatrix}$; all column Euclidean norms coincide (`norm_jwPerturbCols_col_inl`,
     `norm_jwPerturbCols_col_inr`).
   - Section 5 numerical experiments (`main.tex`) describe finite-precision MATLAB/LOBPCG/HMT
     plots; the underlying deterministic algebraic and perturbation theorems are formalized in full.
