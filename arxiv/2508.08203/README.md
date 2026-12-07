# A Note on Eigenvalues of Perturbed Hermitian Matrices (`arXiv:2508.08203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Note on Eigenvalues of Perturbed Hermitian Matrices* by Chi-Kwong Li
and Ren-Cang Li (`arXiv:2508.08203v1`).

## Source & Attribution

- **Title**: *A Note on Eigenvalues of Perturbed Hermitian Matrices*
- **Author(s)**: Chi-Kwong Li, Ren-Cang Li
- **Copyright**: Copyright © 2025 Chi-Kwong Li, Ren-Cang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08203 (`arXiv:2508.08203v1`); DOI: https://doi.org/10.1016/j.laa.2004.08.026; *Linear Algebra and its Applications*, 395 (2005), 183–190 (revised August 2025 with Appendix).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md`
  (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

Every sound definition, example, intermediate congruence/interlacing/dilation reduction,
theorem, and appendix result in `arXiv:2508.08203v1` is formalized inside
`namespace Papers.arxiv_2508_08203` over arbitrary `RCLike` scalar fields (`ℝ` or `ℂ`) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` matrix, spectral, operator-norm, Schur-complement,
Jordan–Wielandt, and singular-value carriers (`Matrix.liLiBound`,
`Matrix.IsHermitian.blockEigenGap`, `Matrix.schurComplement`, `Matrix.blockDilation`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four minor statement refinements in the compiled preprint (`arXiv:2508.08203v1`) are formalized in
sharp repaired form alongside explicit counterexamples under `## Formalization Notes` below.

## Formalization Notes

1. **Strict positivity in Section 1, equation `(1.6)` (following Example 1, `arXiv:2508.08203v1`)**:
   Under the standing hypotheses $\alpha > \beta$ and $\epsilon \in \mathbb{R}$, equation `(1.6)`
   writes $0 < \lambda_+ - \alpha = \beta - \lambda_-$. When $\epsilon = 0$, the matrix is
   $\mathrm{diag}(\alpha, \beta)$ and $\lambda_+ - \alpha = \beta - \lambda_- = 0$.
   - *Counterexample*: `Papers.arxiv_2508_08203.twoByTwoHermitian_zero_eps_counterexample`
     (`TwoByTwoExample.lean`, at $\alpha = 2 > 1 = \beta$, $\epsilon = 0$).
   - *Formalized resolution*: Unconditional nonnegativity is proved in
     `Papers.arxiv_2508_08203.twoByTwoHermitian_eigenvalues₀_zero_sub_nonneg` and
     `Papers.arxiv_2508_08203.sub_twoByTwoHermitian_eigenvalues₀_one_nonneg`; strict positivity
     under `hε : ε ≠ 0` is proved in
     `Papers.arxiv_2508_08203.twoByTwoHermitian_eigenvalues₀_zero_sub_pos` and
     `Papers.arxiv_2508_08203.sub_twoByTwoHermitian_eigenvalues₀_one_pos`.

2. **Signed $\epsilon$ bound and $\alpha \to \beta^+$ limit in Section 1, following Example 1 (`arXiv:2508.08203v1`)**:
   The display immediately following equation `(1.6)` states that the gap difference is $\le \epsilon$
   and tends to $\epsilon$ as $\alpha \to \beta^+$ while only assuming $\epsilon \in \mathbb{R}$.
   Since the gap difference is nonnegative and even in $\epsilon$, for $\epsilon < 0$ it is bounded
   by $|\epsilon|$ and tends to $|\epsilon|$.
   - *Counterexample*: `Papers.arxiv_2508_08203.twoByTwoHermitian_neg_eps_counterexample`
     (`TwoByTwoExample.lean`, at $\alpha = 2 > 1 = \beta$, $\epsilon = -1$).
   - *Formalized resolution*: General-$|\epsilon|$ statements are proved in
     `Papers.arxiv_2508_08203.twoByTwoHermitian_eigenvalues₀_zero_sub_le_abs`,
     `Papers.arxiv_2508_08203.sub_twoByTwoHermitian_eigenvalues₀_one_le_abs`,
     `Papers.arxiv_2508_08203.tendsto_twoByTwoHermitian_eigenvalues₀_zero_sub_right`, and
     `Papers.arxiv_2508_08203.tendsto_sub_twoByTwoHermitian_eigenvalues₀_one_right`, together with
     their `..._of_nonneg` counterparts under `0 ≤ ε`.

3. **Equality of the two global singular-value gap expressions in Section 3, Theorem 3, equation `(3.3)` (`arXiv:2508.08203v1`)**:
   Using the padded singular-value sequence $\sigma(X)$ of length $\max\{p, q\}$ defined at the
   start of Section 3, equation `(3.3)` writes
   $\eta := \min_{1 \le i \le \min\{m+n, k+\ell\}} \eta_i =
   \min_{\mu_1 \in \sigma(G_1),\, \mu_2 \in \sigma(G_2)} |\mu_1 - \mu_2|$. When both $G_1$ and
   $G_2$ are strictly tall ($m > k$ and $n > \ell$) or both are strictly wide ($m < k$ and
   $n < \ell$), structural padding zeros force the right-hand spectral minimum to vanish while the
   left-hand index minimum can remain strictly positive.
   - *Counterexamples*: `Papers.arxiv_2508_08203.svd_mineta_rect_mismatch_counterexample`
     ($2 \times 1$ strictly tall) and
     `Papers.arxiv_2508_08203.svd_mineta_wide_mismatch_counterexample` ($1 \times 2$ strictly
     wide) in `SingularValueGapEquality.lean`, where `svdMinEigenGap G₁ G₂ = 2` while
     `svdSpectralMinGap G₁ G₂ = 0`.
   - *Formalized resolution*: Both quantities are defined (`svdMinEigenGap` and
     `svdSpectralMinGap`), `svdSpectralMinGap_le_svdMinEigenGap` proves `svdSpectralMinGap ≤
     svdMinEigenGap` unconditionally, bound `(3.5)` holds for both
     (`Papers.arxiv_2508_08203.svdBlock_abs_singularValues_sub_le_svdMinEigenGap` and
     `Papers.arxiv_2508_08203.svdBlock_abs_singularValues_sub_le_svdSpectralMinGap`), and exact
     equality is proved whenever $G_1, G_2$ are not both strictly tall and not both strictly wide
     (in particular whenever either block is square) in
     `Papers.arxiv_2508_08203.svdMinEigenGap_eq_svdSpectralMinGap` and
     `Papers.arxiv_2508_08203.svdMinEigenGap_eq_svdSpectralMinGap_of_dims`.

4. **Eigenvalue index pairing in Appendix A, equation `(A.5)` (`arXiv:2508.08203v1`)**:
   For $H_1 = X_1^* A X_1 = \mathrm{diag}(\widetilde{\lambda}_{j_1}, \dots, \widetilde{\lambda}_{j_m})$
   and $\widehat{H}_i$ obtained by striking out row and column $i$ of $X^* A X$, equation `(A.5)`
   states the bound for $|\lambda_{j_i} - \widetilde{\lambda}_{j_i}|$. When $m \ge 2$, the
   remaining $m - 1$ columns of $E$ inside $\widehat{H}_i$ can move an eigenvalue of $\widehat{H}_i$
   across $\widetilde{\lambda}_{j_i}$, shifting the sorted position $k_i$ of
   $\widetilde{\lambda}_{j_i}$ in $\mathrm{diag}(\widetilde{\lambda}_{j_i}, \widehat{H}_i)$ relative
   to its position $j_i$ in $\mathrm{diag}(H_1, H_2)$.
   - *Counterexample*: `Papers.arxiv_2508_08203.appendix_bdi_index_mismatch_counterexample`
     (`AppendixColumnBounds.lean`), evaluated at
     $$A = \begin{pmatrix} 10 & 0 & 10 \\ 0 & 5 & 0 \\ 10 & 0 & 6 \end{pmatrix}, \qquad
       X_1 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad
       X_2 = \begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix},$$
     with $m = 2$, $j_1 = 2$ (0-based; 1-based $j_2 = 3$), vanishing column residual
     $\boldsymbol{r}_1 = 0$, and $|\lambda_2(A) - 5| = \sqrt{104} - 3 > 0$ at $j_1 = 2$, while at
     the $1 \oplus (N - 1)$ index $k_1 = 1$ one has $|\lambda_1(A) - 5| = 0 \le 0$.
   - *Formalized resolution*: `Papers.arxiv_2508_08203.liLiBound_offDiagCol_eq_colResidual`
     proves the norm identity, `Papers.arxiv_2508_08203.appendix_column_residual_bound` and
     `Papers.arxiv_2508_08203.appendix_column_residual_exists_index` prove the bound at every
     index $k$ of $\widetilde{\lambda}_{j_i}$ in $\mathrm{diag}(\widetilde{\lambda}_{j_i},
     \widehat{H}_i)$, and `Papers.arxiv_2508_08203.appendix_column_residual_bound_of_card_eq_one`
     ($m = 1$) and `Papers.arxiv_2508_08203.appendix_column_residual_bound_of_sep_gt_norm`
     (strict spectral separation beyond $\|\widehat{E}_i\|$) prove that $k_i = j_i$, recovering
     `(A.5)` at $j_i$.

## Module Map

- `Papers/arxiv_2508_08203.lean`: Top-level umbrella re-exporting all nine modules.
- `Papers/arxiv_2508_08203/TwoByTwoExample.lean`: Section 1 `2 × 2` Hermitian matrix example
  (`twoByTwoHermitian`), closed-form eigenvalues `λ₊, λ₋`, exact gap difference via
  `Matrix.liLiBound`, comparison bounds against `|ε|` and `ε² / (α - β)`, right-hand limit as
  `α → β⁺`, and counterexamples for `ε = 0` and `ε < 0`.
- `Papers/arxiv_2508_08203/HermitianBlockGaps.lean`: Block Hermitian structure
  (`fromBlocks H₁ Eᴴ E H₂`), unitary block conjugation invariance, submatrix `ℓ²` operator-norm
  monotonicity, `spectralDist`, `blockEigenGap_eq_ite_spectralDist`, `spectralMinGap`, and
  `Matrix.liLiBound` asymptotics.
- `Papers/arxiv_2508_08203/HermitianBlockPerturbation.lean`: Sections 1 and 2 block
  Schur-complement congruences via `Matrix.schurComplement`, two-sided index-preserving Cauchy
  interlacing (`hermitian_eigenvalues₀_submatrix_le`, `le_hermitian_eigenvalues₀_submatrix`),
  classical bounds (`|λ_i - λ̃_i| ≤ ‖E‖` and `‖E‖² / η`), and Theorem 2
  (`hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap`,
  `hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap`, and direct `toBlocks` forms).
- `Papers/arxiv_2508_08203/JordanWielandt.lean`: Matrix singular values via Gram eigenvalues
  (`matrix_singularValues_eq_sqrt_eigenvalues₀_larger_gram`), anti-diagonal block `ℓ²` operator
  norm `‖fromBlocks 0 E₂ E₁ᴴ 0‖ = max ‖E₁‖ ‖E₂‖` (`l2_opNorm_fromBlocks_antiDiag`), and the
  Jordan–Wielandt eigenvalue theorem for `Matrix.blockDilation B` (`jordanWielandt_eigenvalues₀`).
- `Papers/arxiv_2508_08203/SingularValueGaps.lean`: Singular value spectrum `svdSpectrum` of
  length `max m n`, nonzero Gram eigenvalue equality, `svdDist`, `svdBlockGap`, `svdMinEigenGap`,
  `svdSpectralMinGap`, and `spectralMinGap_jordanWielandt_eq`.
- `Papers/arxiv_2508_08203/SingularValuePerturbation.lean`: Section 3 singular value perturbation
  bounds (`svdBlock_abs_singularValues_sub_le_svdBlockGap`,
  `svdBlock_abs_singularValues_sub_le_svdMinEigenGap`,
  `svdBlock_abs_singularValues_sub_le_svdSpectralMinGap`,
  `svdBlock_singularValues_eq_zero_of_min_le`), and degenerate column-appended and row-appended
  bounds (`svdFromCols_abs_singularValues_sub_le`, `svdFromCols_abs_singularValues_sub_le_sharp`,
  `svdFromCols_left_abs_singularValues_sub_le`, `svdFromRows_abs_singularValues_sub_le`,
  `svdFromRows_top_abs_singularValues_sub_le`).
- `Papers/arxiv_2508_08203/SingularValueGapEquality.lean`: Conjugate-transpose invariance of
  singular value gaps, sharp dimension characterization for `(3.3)`
  (`svdMinEigenGap_eq_svdSpectralMinGap`, `svdMinEigenGap_eq_svdSpectralMinGap_of_dims`),
  strictly-tall and strictly-wide counterexamples (`svd_mineta_rect_mismatch_counterexample`,
  `svd_mineta_wide_mismatch_counterexample`), and non-square complex witnesses
  (`svdBlock_complex_witness`, `svdBlock_strict_pos_gap_complex_witness`).
- `Papers/arxiv_2508_08203/AppendixResiduals.lean`: Appendix Part 1 Rayleigh-quotient setup
  `H₁ = X₁ᴴ A X₁`, unitary extension `X = [X₁, X₂]`, residual norm identity `‖R‖ = ‖E‖`
  (`l2_opNorm_rayleighResidual_eq_offDiag`), residual forms of Theorem 2 and the Weyl bound, and
  full-subspace equality (`appendix_rayleigh_eigenvalues₀_eq_of_card_eq`).
- `Papers/arxiv_2508_08203/AppendixColumnBounds.lean`: Appendix Part 2 individual column-residual
  bounds (`liLiBound_offDiagCol_eq_colResidual`, `appendix_column_residual_bound`,
  `appendix_column_residual_exists_index`), sufficient conditions preserving `j_i`
  (`appendix_column_residual_bound_of_card_eq_one`,
  `appendix_column_residual_bound_of_sep_gt_norm`), complex non-vacuity witness, and `3 × 3`
  index-shift counterexample (`appendix_bdi_index_mismatch_counterexample`).
