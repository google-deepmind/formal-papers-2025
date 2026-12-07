# Formalization of `arXiv:2510.18045`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Image reconstruction from structured subsampled 2D Fourier data* by Gerlind Plonka and Anahita Riahi (`arXiv:2510.18045v1`, 2025; published in *Journal of Fourier Analysis and Applications*, 2026-01-09).

## Source & Attribution

- **Title**: *Image reconstruction from structured subsampled 2D Fourier data*
- **Author(s)**: Gerlind Plonka, Anahita Riahi
- **Copyright**: Copyright © 2026 Gerlind Plonka, Anahita Riahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18045v1 (`arXiv:2510.18045v1`, 2025); published in *Journal of Fourier Analysis and Applications* (2026-01-09), DOI: https://doi.org/10.1007/s00041-025-10230-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 proofs compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or megatheorem axioms. Every declaration is placed inside `namespace Papers.arxiv_2510_18045` using canonical `Matrix`, `EuclideanSpace`, `WithLp`, `PaperLib.Optimization.FirstOrder.ExtrapolatedChambollePock`, `PaperLib.Analysis.Convex.FenchelRockafellar`, `PaperLib.NumericalAnalysis.MedianFilter.Basic`, and `TauCeti` convex/matrix carriers.

Verified formula and hypothesis discrepancies in `IncompleteFourier_revision.tex` are proved with explicit counterexamples and formalized in their repaired forms; see [Formalization Notes](#formalization-notes). Section 5 empirical PSNR benchmarks, image figures (`tab1`–`tabneu`, `figure2`–`figure5`), MATLAB software links, and the Section 6 conclusion are non-theorem experimental/prose discussion; Section 5's mathematical grid generalizations ($\Lambda_K^{(3)}$, $\Lambda_K^{(4)}$, separable 2D mask of Section 5, and averaged-weight 2D hybrid convergence) are fully formalized.

## Module Structure

- [Papers/arxiv_2510_18045.lean](Papers/arxiv_2510_18045/) — top-level entrypoint re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2510_18045/Defs.lean) — centered index sets (`centeredIdx`, `stridedTwoIdx`, `samplingRowIdx`, `samplingRealRowIdx`, `stridedThreeIdx`, `stridedFourIdx`), centered coordinate bijections (`centerShift`, `uncenterIdx`, `negModIdx`, `halfRowPartner`, `halfColPartner`), centered DFT (`centeredDFT`, `dft2D`, `idft2D`), masks, zero refilling, Dirichlet kernel, Hamming window, PSNR, GRAPPA/SPIRiT operators, Section 3 TV operators/norms/proximals, and Section 4–5 smoothing/MTV/hybrid map definitions.
- [CenteredDFT.lean](Papers/arxiv_2510_18045/CenteredDFT.lean) — symmetry and unitarity of `centeredDFT`, 2D inversion (`idft2D_dft2D`, `dft2D_idft2D`), Plancherel Frobenius-norm identities, Kronecker vectorization (`dft2D_vec`, `idft2D_vec`), and Hermitian symmetry for real images.
- [FourierAnalysis.lean](Papers/arxiv_2510_18045/FourierAnalysis.lean) — Sections 1–2.4:
  - Mask cardinalities (`card_samplingRowIdx_of_even`, `card_samplingRowIdx_of_odd`, `card_samplingRowIdx_43_62_counterexample`, `stridedTwoIdx_eight_not_subset_centeredIdx`) and real/imaginary Fourier separation (`dft2D_rePartMatrix`, `dft2D_imPartMatrix`, `dft2D_imPartMatrix_missing_I_counterexample`, `dft2D_ofRealMatrix_eq_on_samplingRowIdx_of_eq_on_samplingRealRowIdx`).
  - Section 2.1 periodic linear interpolation (`oddRow_sub_identity`, `evenRow_add_identity`, `thm_linear_interpolation` for Theorem 2.1 / eq. (2.3), `remark_even_row_interpolation`).
  - Section 2.2 zero refilling & 1D filtering (`zeroRefill_eq_conjTranspose_mul`, `zeroRefill_col`, `zeroRefill_col_cyclicConv`, `zeroRefill_col_truncatedIDFT`, `zeroRefill_col_error_sq`, `zeroRefill_frobenius_norm_sq`, `rowMaskVec_optimal_col`, `centeredDFT_conjTranspose_mulVec_rowMaskVec_centeredIdx`, `centeredDFT_conjTranspose_mulVec_ones`, and counterexamples for `L467–471` / `L488`).
  - Section 2.3 non-adaptive optimality (`nonAdaptive_frobenius_norm_sq`, `nonAdaptive_frobenius_count_counterexample`, `nonAdaptive_optimal_frobenius`, `nonAdaptive_optimal_spectral`).
  - Section 2.4 low-rank bounds (`rank_zeroRefill_eq`, `rank_zeroRefill_le_filter_card`, `rank_zeroRefill_le_card`, `rank_zeroRefill_le_div`, `rank_zeroRefill_le_of_fourier_eq`, `fourier_ne_of_rank_lt_zeroRefill`).
- [AdaptiveInterp.lean](Papers/arxiv_2510_18045/AdaptiveInterp.lean) — Section 2.5 GRAPPA & SPIRiT (`finite_range_grappaPattern`, `exists_min_grappaCalibError`, `kronecker_diagonal_rowMaskVec_eq`, `spiritObjective_eq_vec`, `isMinOn_spiritObjective_iff_normalEq`, `spirit_normalEq_factor_two_counterexample`, `spiritFixedPointSeq_tendsto_minimizer_of_mul_lt_two`, `spiritFixedPointSeq_tendsto_minimizer`).
- [TotalVariation.lean](Papers/arxiv_2510_18045/TotalVariation.lean) — Section 3:
  - Discrete gradient/adjoint Hilbert-space embedding (`tvGradCLM`, `tvGradCLM_adjoint_apply`, `inner_tvGrad_eq_tvAdj`, `paperClaimedTVAdj_not_adjoint`) and sharp norm bound (`norm_sq_tvGrad_le_sub`, `norm_sq_tvGrad_le_eight`, `norm_sq_tvGrad_lt_eight`, `norm_sq_tvGradCLM_lt_eight`).
  - Convexity, conjugate $H^*$, Fenchel–Moreau biconjugacy $H^{**} = H$, and dual/primal proximal maps (`fenchelConjugate_tvPotential`, `fenchelConjugate_fenchelConjugate_tvPotential`, `proximalOp_fenchelConjugate_tvPotential`, `tvProjBall_not_frobenius_unit_ball`, `paperClaimedDualProj_ne_proximalOp`, `proximalOp_tvFidelityPotential`, `paperClaimedFix2_not_fixedPoint`).
  - Unconditional primal/saddle-point existence (`exists_isMinOn_tvObjective`, `exists_isSaddlePoint_tv`), Algorithm 3.1 step identification (`chambollePockStep_tv_fst`, `chambollePockStep_tv_snd`, `chambollePockStep_tv_eq`), global $\theta = 1$ convergence (`algTV_converges`), and step-size refutation (`paperClaimedStepSize_gt_one`, `paperClaimedStepSize_violates_cp_bound`).
- [HybridConvergence.lean](Papers/arxiv_2510_18045/HybridConvergence.lean) — Sections 4–5:
  - Smoothing filter properties (`smoothColStep_const`, `smoothColStep_mem_Icc`, `sum_smoothColStep`, `sum_smooth2DStep`), `localTV`/`mtv` nonnegativity, and `multisetMedian_eq_oddMedian`.
  - Paired hybrid weight bounds and counterexamples (`pairHybridWeight_mem_Icc` for $0 < \epsilon \le 2/5$, `pairHybridWeight_mem_Icc_general` for $0 < \epsilon < 1$, `unguardedPairHybridWeight_zero_discrepancy`, `pairHybridWeight_exceeds_two_fifths_discrepancy`, `pairHybridWeight_eps_one_discrepancy`).
  - Algorithm 4.1 and Theorem 4.2 (`hybridResidual_vec_succ`, `norm_hybridResidual_succ_le`, `norm_hybridResidual_le`, `tendsto_hybridResidual_zero`, `theo2_hybridIter_converges`, `theo2_hybridIter_converges_rate`, `theo2_hybridIter_converges_real`).
  - Section 5 generalizations (`card_stridedThreeIdx`, `card_stridedFourIdx`, `mask2DMatrix_samplingRowIdx_negModIdx`, `half_hybridStep_add_hybridStep_eq`, `pairHybridWeight_avg_mem_Icc_general`, `theo2_hybrid2D_converges`, `theo2_hybrid2D_converges_real`).

## Formalization Notes

Discrepancies identified between `IncompleteFourier_revision.tex` (`arXiv:2510.18045v1`, 2025; *Image reconstruction from structured subsampled 2D Fourier data*, Gerlind Plonka and Anahita Riahi, *J. Fourier Anal. Appl.*, 2026) and the formalization in `Papers.arxiv_2510_18045`.

### 1. Section 1 (`IncompleteFourier_revision.tex:217`, `506–507`): Mask cardinality for odd $\ell$

- **Stated claim**: For $L = 2\ell + 1$ odd and $K$ even, $\Lambda = \Lambda_L \cup \Lambda_K^{(2)}$ is stated to have cardinality $L + (K - \ell) = \lfloor N/r \rfloor$ (or $\lfloor N/r \rfloor - 1$), and `L506–507` pairs $N = 512$, $r = 6$ ($\lfloor 512 / 6 \rfloor = 85$) with $\Lambda = \Lambda_{43} \cup \Lambda_{62}^{(2)}$ ($\ell = 21$).
- **Discrepancy**: For $\ell < K$, the overlap $\Lambda_L \cap \Lambda_K^{(2)}$ consists of all odd integers in $\{-\ell, \dots, \ell\}$, whose cardinality is $\ell$ when $\ell$ is even and $\ell + 1$ when $\ell$ is odd. Thus $|\Lambda| = L + (K - \ell)$ for even $\ell$, whereas for odd $\ell$, $|\Lambda| = L + (K - \ell - 1)$. At $L = 43, K = 62$ ($\ell = 21$), $|\Lambda| = 83$ rather than $84$ or $85$.
- **Lean witness & repair**:
  - `Papers.arxiv_2510_18045.card_samplingRowIdx_43_62_counterexample`
  - `Papers.arxiv_2510_18045.card_samplingRowIdx`, `Papers.arxiv_2510_18045.card_samplingRowIdx_of_even`, `Papers.arxiv_2510_18045.card_samplingRowIdx_of_odd`

### 2. Section 1 (`IncompleteFourier_revision.tex:266–267`): Missing $\mathrm{i}$ in imaginary-part Fourier separation

- **Stated claim**: For $\mathbf{A} = \mathbf{A}_R + \mathrm{i}\mathbf{A}_I$ with real $\mathbf{A}_R, \mathbf{A}_I$, `L266–267` writes $\frac{1}{2}(\hat{a}_{\boldsymbol{\nu}} - \overline{\hat{a}_{-\boldsymbol{\nu}}}) = \hat{a}_{I,\boldsymbol{\nu}}$ (and writes $\overline{(a_{R,\mathbf{k}} - \mathrm{i} a_{I,\mathbf{k}})}$ in the second sum).
- **Discrepancy**: Since $\overline{\hat{a}_{-\boldsymbol{\nu}}} = \hat{a}_{R,\boldsymbol{\nu}} - \mathrm{i}\hat{a}_{I,\boldsymbol{\nu}}$, the difference $\frac{1}{2}(\hat{a}_{\boldsymbol{\nu}} - \overline{\hat{a}_{-\boldsymbol{\nu}}})$ equals $\mathrm{i}\hat{a}_{I,\boldsymbol{\nu}}$, missing a factor of $\mathrm{i}$ in the denominator; the exact identity is $\frac{1}{2\mathrm{i}}(\hat{a}_{\boldsymbol{\nu}} - \overline{\hat{a}_{-\boldsymbol{\nu}}}) = \hat{a}_{I,\boldsymbol{\nu}}$ (with $-\boldsymbol{\nu}$ wrapped modulo $(N, M)$ in $\Lambda_{N,M}$ via `negModIdx`).
- **Lean witness & repair**:
  - `Papers.arxiv_2510_18045.dft2D_imPartMatrix_missing_I_counterexample`
  - `Papers.arxiv_2510_18045.dft2D_imPartMatrix`, `Papers.arxiv_2510_18045.dft2D_rePartMatrix`

### 3. Section 2.1 (`IncompleteFourier_revision.tex:319–320, 323, 335, 372, 420`): $\Lambda_N^{(2)}$ & index/shape slips

- **Stated claims & discrepancies**:
  - `L319–320` (falsifiable): writes $\Lambda = \Lambda_N^{(2)}$ for $L = 0, r = 2$ ($N = 2n$). Under `L178`, $\Lambda_N^{(2)}$ has $N$ odd elements ranging up to $\pm (N - 1)$ outside $\Lambda_N$, rather than the $n$-element subset $\Lambda_n^{(2)} \subset \Lambda_N$.
  - Notation/dimension slips: `L323` and `L335` write $a_{k_1 + n, k_2}$ for $k_1 \in \{0, \dots, n-1\}$ outside $\Lambda_N = \{-n, \dots, n-1\}$ (whereas `L326` uses $k_1 - n$); `L372` writes $k_2 = m$ instead of $k_2 = -m$; and `L420` at the end of the proof of Theorem 2.1 prints $\check{\mathbf{W}} = \sqrt{Mn}\,\mathbf{F}_N^{-1}\mathbf{W}\mathbf{F}_M$ (incompatible dimensions for $\mathbf{W} \in \mathbb{C}^{n \times M}$) instead of $\sqrt{Mn}\,\mathbf{F}_n^{-1}\mathbf{W}\mathbf{F}_M^{-1}$ as defined at `L343`.
- **Lean witness & repairs**:
  - `Papers.arxiv_2510_18045.stridedTwoIdx_eight_not_subset_centeredIdx`
  - `Papers.arxiv_2510_18045.stridedTwoIdx_subset_centeredIdx_two_mul`, `Papers.arxiv_2510_18045.oddRow_sub_identity`, `Papers.arxiv_2510_18045.evenRow_add_identity`, `Papers.arxiv_2510_18045.thm_linear_interpolation`, `Papers.arxiv_2510_18045.remark_even_row_interpolation`

### 4. Section 2.2 (`IncompleteFourier_revision.tex:467–471, 488`): Spatial convolution & Dirichlet scaling

- **Stated claims & discrepancies**:
  - `L467–469`: Under the unitary DFT $\mathbf{F}_N = \frac{1}{\sqrt{N}}(\omega_N^{jk})$ and unnormalized cyclic convolution $(\mathbf{x} \star \mathbf{y})_k = \sum_{r \in \Lambda_N} x_r y_{(k - r) \bmod N}$, the convolution theorem carries an outer $\frac{1}{\sqrt{N}}$ factor: $\mathbf{F}_N^{-1}(\mathbf{p} \circ \hat{\mathbf{a}}_{k_2}) = \frac{1}{\sqrt{N}}(\mathbf{F}_N^{-1}\mathbf{p} \star \mathbf{F}_N^{-1}\hat{\mathbf{a}}_{k_2})$. Because $\check{\mathbf{p}}^{(\Lambda)} = \mathbf{F}_N^{-1}\mathbf{p}^{(\Lambda)} = \frac{1}{\sqrt{N}}\big(\sum_{\nu_1 \in \Lambda} \omega_N^{-k_1 \nu_1}\big)$ already carries its internal $\frac{1}{\sqrt{N}}$, writing $\mathbf{F}_N^{-1}\mathbf{p}^{(\Lambda)} \star \mathbf{F}_N^{-1}\hat{\mathbf{a}}_{k_2} = \frac{1}{\sqrt{N}}\big(\sum_{\nu_1 \in \Lambda}\omega_N^{-k_1\nu_1}\big) \star \mathbf{a}_{k_2}$ omits the outer $\frac{1}{\sqrt{N}}$ convolution normalization factor.
  - `L471`: Writes spatial entries $a_{\nu_1, k_2}$ instead of the column Fourier coefficients $\hat{a}_{\nu_1, k_2}$ in the truncated inverse DFT sum $\frac{1}{\sqrt{N}}\sum_{\nu_1 \in \Lambda \cap \Lambda_N} \hat{a}_{\nu_1, k_2} \omega_N^{-\nu_1 k_1}$ (along with $n$ instead of $n - 1$ in the superscript bound).
  - `L488`: Writes $\check{\mathbf{p}}^{(\Lambda_L)} = \big(D_\ell(\frac{2\pi k}{N})\big)_{k \in \Lambda_N}$, omitting the unitary factor $\frac{1}{\sqrt{N}}$ present in $\mathbf{F}_N^{-1}\mathbf{p}^{(\Lambda_L)}$.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_18045.zeroRefill_unscaled_cyclicConv_counterexample`
  - `Papers.arxiv_2510_18045.zeroRefill_spatial_coeff_counterexample`
  - `Papers.arxiv_2510_18045.centeredDFT_conjTranspose_mulVec_rowMaskVec_missing_inv_sqrt_counterexample`
  - `Papers.arxiv_2510_18045.zeroRefill_col_cyclicConv`, `Papers.arxiv_2510_18045.zeroRefill_col_truncatedIDFT`, `Papers.arxiv_2510_18045.centeredDFT_conjTranspose_mulVec_rowMaskVec_centeredIdx`, `Papers.arxiv_2510_18045.centeredDFT_conjTranspose_mulVec_ones`

### 5. Section 2.3 (`IncompleteFourier_revision.tex:565–567`): Non-acquired entry count in (2.6)

- **Stated claim**: `L565` writes the constant term for non-acquired Fourier entries in $\|\mathbf{I}_{MN} - \mathbf{Q}\,\mathrm{diag}(\mathrm{vec}(\mathbf{P}^{(\Lambda)}))\|_2^2$ as $NM - |\Lambda|$.
- **Discrepancy**: Since $\Lambda \subset \Lambda_N$ indexes acquired rows and each acquired row spans all $M$ columns of $\Lambda_M$, there are $M|\Lambda \cap \Lambda_N|$ acquired entries and $NM - M|\Lambda \cap \Lambda_N|$ non-acquired entries ($NM - M|\Lambda|$ when $\Lambda \subseteq \Lambda_N$).
- **Lean witness & repair**:
  - `Papers.arxiv_2510_18045.nonAdaptive_frobenius_count_counterexample`
  - `Papers.arxiv_2510_18045.nonAdaptive_frobenius_norm_sq`, `Papers.arxiv_2510_18045.card_filter_centerShift_mem`

### 6. Section 2.5 (`IncompleteFourier_revision.tex:661`): Spurious factor $2$ in SPIRiT normal equation

- **Stated claim**: Taking the gradient of (2.11) (`L652–653`), `L661` writes $((\mathbf{I}_M \otimes \mathrm{diag}(\mathbf{p}^{(\Lambda)})) + \lambda(\mathbf{G} - \mathbf{I}_{MN})^*(\mathbf{G} - \mathbf{I}_{MN}))\mathrm{vec}(\hat{\tilde{\mathbf{A}}}) = 2(\mathbf{I}_M \otimes \mathrm{diag}(\mathbf{p}^{(\Lambda)}))\mathrm{vec}(\hat{\mathbf{A}})$.
- **Discrepancy**: Both terms in (2.11) differentiate with a shared factor $2$, so cancelling $2$ leaves $(\mathbf{I}_M \otimes \mathrm{diag}(\mathbf{p}^{(\Lambda)}))\mathrm{vec}(\hat{\mathbf{A}})$ without the factor $2$ on the right-hand side (matching the paper's fixed-point step at `L665–669`).
- **Lean witness & repair**:
  - `Papers.arxiv_2510_18045.spirit_normalEq_factor_two_counterexample`
  - `Papers.arxiv_2510_18045.isMinOn_spiritObjective_iff_normalEq`, `Papers.arxiv_2510_18045.spiritFixedPointSeq_tendsto_minimizer_of_mul_lt_two`

### 7. Section 3 (`IncompleteFourier_revision.tex:702, 720, 751, 760, 781, 821–854`): TV operators, dual step, and Chambolle–Pock step size

- **Stated claims & discrepancies**:
  - `L702`: $\|\mathbf{A}\|_2 := \sum_{\mathbf{k}} |a_{\mathbf{k}}|^2$ omits the square root ($\|\mathbf{A}\|_2^2$).
  - `L720`: writes $G : \mathbb{R}^{M \times N} \to \mathbb{R}$ instead of $\mathbb{R}^{N \times M} \to \mathbb{R}$.
  - `L751` and `L839`: write $\nabla^*(\mathbf{X}) = \mathbf{D}_N \mathbf{X}_1 + \mathbf{X}_2 \mathbf{D}_M^T$; the true Frobenius adjoint of $\nabla(\mathbf{A}) = (\mathbf{D}_N \mathbf{A}, \mathbf{A}\mathbf{D}_M^T)$ is $\nabla^*(\mathbf{X}) = \mathbf{D}_N^T \mathbf{X}_1 + \mathbf{X}_2 \mathbf{D}_M$.
  - `L760` and `L839`: primal resolvent step (3.8) omits the primal step size $\tau$ before $\nabla^*(\mathbf{X})$ (writing $\tilde{\mathbf{A}} - \nabla^*(\mathbf{X})$ instead of $\tilde{\mathbf{A}} - \tau\nabla^*(\mathbf{X})$).
  - `L781`: describes $(\mathbf{I} + \sigma \partial H^*)^{-1}(\mathbf{X})$ as "the projection of $\mathbf{X}$ onto the unit ball in $\mathbb{R}^{2N \times M}$ with respect to the Frobenius norm", whereas `L779` and `L783–784` project onto the unit $\|\cdot\|_\infty$ ball (`tvNormInf ≤ 1`, whose outputs can have Frobenius norm strictly greater than $1$).
  - `L821, 823, 829, 843`: Algorithm 3.1 prints $\mathbf{F}_M$ for $\mathbf{F}_M^{-1}$ (`L821`), $\mathbf{A}^{(j)}\mathbf{D}_M$ for $\mathbf{A}^{(j)}\mathbf{D}_M^T$ (`L823, 829`), and in Step 3 (`L843`) overwrites $\mathbf{A}^{(j+1)}$ in place rather than distinguishing the extrapolated iterate $\bar{\mathbf{A}}^{(j+1)}$ used in the dual step.
  - `L832`: Algorithm 3.1 Step 1 normalizes globally by $\max\{1, \|\mathbf{X}^{(j)} + \sigma\nabla(\mathbf{A}^{(j)})\|_\infty\}$ rather than pixelwise by $\max\{1, \sqrt{x_{\mathbf{k},1}^2 + x_{\mathbf{k},2}^2}\}$ (as derived at `L783–784`).
  - `L853–854` (and `L1085, 1137, 1213, 1267, 1320`): `L853` states the convergence condition $8\tau\sigma < 1$, yet `L854` chooses $\sigma = 0.01 + \frac{1}{8\tau}$, giving $8\tau\sigma = 0.08\tau + 1 > 1$ for every $\tau > 0$ and violating $\tau\sigma\|\nabla\|^2 < 1$ on $4 \times 4$ grids at $\tau = 10$.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_18045.paperClaimedTVAdj_not_adjoint`, `Papers.arxiv_2510_18045.inner_tvGrad_eq_tvAdj`, `Papers.arxiv_2510_18045.tvGradCLM_adjoint_apply`
  - `Papers.arxiv_2510_18045.paperClaimedFix2_not_fixedPoint`, `Papers.arxiv_2510_18045.chambollePockStep_tv_fst`
  - `Papers.arxiv_2510_18045.tvProjBall_not_frobenius_unit_ball`, `Papers.arxiv_2510_18045.paperClaimedDualProj_ne_proximalOp`, `Papers.arxiv_2510_18045.proximalOp_fenchelConjugate_tvPotential`
  - `Papers.arxiv_2510_18045.paperClaimedStepSize_gt_one`, `Papers.arxiv_2510_18045.paperClaimedStepSize_violates_cp_bound`, `Papers.arxiv_2510_18045.norm_sq_tvGradCLM_lt_eight`, `Papers.arxiv_2510_18045.algTV_converges`

### 8. Sections 4–5 (`IncompleteFourier_revision.tex:907, 928, 991, 1087, 1216, 1320`): Hybrid weight domain and bounds

- **Stated claims & discrepancies**:
  - `L907`, eq. (4.3): When $\mathrm{MTV}(k_1, k_2) = \mathrm{MTV}(k_1 \pm n, k_2) = 0$ (e.g., on locally constant image patches), both strict inequality branches fail and the third branch has zero denominator. `pairHybridWeight` resolves this symmetric tie to $1/2$ (preserving weights in $[\epsilon, 1 - \epsilon]$), while `unguardedPairHybridWeight` records the unguarded expression.
  - `L928` & `L991`: Algorithm 4.1 specifies only $\epsilon > 0$, while the proof of Theorem 4.2 (`L991`) asserts $w_{k_1, k_2} \in [\epsilon, 1 - \epsilon]$. When $\epsilon = 1$, $[\epsilon, 1 - \epsilon] = \emptyset$ and the hybrid residual fails to converge to $0$. Even for $\epsilon \in (2/5, 1/2)$ (e.g. $\epsilon = 9/20$), balanced values ($\mathrm{MTV}_1 = 2, \mathrm{MTV}_2 = 3$) produce $w_{k_1, k_2} = 2/5 < \epsilon$. Thus $w_{k_1, k_2} \in [\epsilon, 1 - \epsilon]$ holds exactly for $0 < \epsilon \le 2/5$ (yielding contraction rate $1 - \epsilon$), while convergence holds for all $0 < \epsilon < 1$ with effective contraction factor $1 - \min(\epsilon, 1 - \epsilon, 2/5)$.
  - `L1087, 1216, 1320`: Section 5 writes $\gamma_1 = \gamma_3 = 3$ for the window sizes $(\gamma_1, \gamma_2)$ (`L927, 1141`).
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2510_18045.pairHybridWeight_eps_one_discrepancy`
  - `Papers.arxiv_2510_18045.pairHybridWeight_exceeds_two_fifths_discrepancy`
  - `Papers.arxiv_2510_18045.unguardedPairHybridWeight_zero_discrepancy`
  - `Papers.arxiv_2510_18045.pairHybridWeight_mem_Icc`, `Papers.arxiv_2510_18045.pairHybridWeight_mem_Icc_general`, `Papers.arxiv_2510_18045.theo2_hybridIter_converges`, `Papers.arxiv_2510_18045.theo2_hybridIter_converges_rate`
