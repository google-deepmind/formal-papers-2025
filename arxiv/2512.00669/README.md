# Projected Iterated Tikhonov Regularization in Low Precision

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Chelsea Drum, James G. Nagy, and Lucas Onisk
- **Source**: `arXiv:2512.00669v1` (staged 2025-11-29, `LowPrecPIT_paper.tex`)
- **Umbrella module**: `Papers/arxiv_2512_00669.lean` (`namespace Papers.arxiv_2512_00669`)

## Source & Attribution

- **Title**: *Projected iterated Tikhonov regularization in low precision*
- **Author(s)**: Chelsea Drum, James. G. Nagy, Lucas Onisk
- **Copyright**: Copyright © 2025 Chelsea Drum, James. G. Nagy, Lucas Onisk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00669 (`arXiv:2512.00669v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, iterative algorithms, SVD filter-factor derivations, parameter-update rules, discrepancy stopping criteria, Kronecker-structured operators, and floating-point / orthogonality-sensitivity bounds of *Projected iterated Tikhonov regularization in low precision* (`arXiv:2512.00669v1`, staged 2025-11-29) in Lean 4.

- **Empirical experiments out of scope**: Section 5.3 reports empirical MATLAB, **chop**, and Julia simulations on a synthetic 1D X-ray spectrum and $256 \times 256$ Hubble space telescope images with random Gaussian noise realizations (Figures 1–4 and the numerical entries of Tables 2–3). Those empirical simulations and plots are outside the scope of deductive formalization. All mathematical definitions and structural properties introduced in Section 5 — IEEE-754 `fp64`/`fp32`/`fp16` precision parameters and unit-roundoff enclosures (Table 1), effective filter-factor recovery and floating-point rounding error bounds (Section 5.1), the 1D *Spectra* symmetric Toeplitz Gaussian blur matrix, the 2D *Gauss* Kronecker compact SVD and *Defocus* Kronecker-sum matrix-vector action with entrywise `flMatMul` rounding bounds, the Pythagorean projection decomposition of Relative Reconstructive Error (`RRE`), small-subspace discrepancy obstructions, and residual-norm sensitivity to loss of Golub–Kahan basis orthogonality — are formalized.

## Module Architecture

| Module | Paper sections | Mathematical contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_00669/LandweberFiltering.lean` | Sections 1–2 | Linear least-squares, minimum-norm noise-free solution, SVD-filtered solutions, discrete Landweber iteration and filter factors, right-preconditioned Landweber, equivalence with iterated Tikhonov, and SVD Tikhonov preconditioner `M = D Vᵀ` (including the `LowPrecPIT_paper.tex:150` transpose counterexample `exists_transpose_precond_sq_ne_tikhonovNormal`, repaired identity, and Section 2 non-vacuity witness). |
| `Papers/arxiv_2512_00669/KroneckerPrecision.lean` | Section 5 | IEEE-754 `fp64`, `fp32`, and `fp16` significand precisions and unit roundoffs, `flDot` and quotient rounding bounds, effective filter factors, stationary and recursive nonstationary filter factors, 1D *Spectra* Toeplitz Gaussian blur matrix, 2D *Gauss* Kronecker SVD and *Defocus* Kronecker-sum action with `flMatMul` error bounds, and Relative Reconstructive Error (`relReconstError`) orthogonal decomposition. |
| `Papers/arxiv_2512_00669/GolubKahanPIT.lean` | Section 3 | `p`-step Golub–Kahan lower bidiagonalization (`IsGKBDecomp`), equivalence with `Matrix.IsGolubKahanBidiag`, Krylov subspace identity $\mathcal{R}(V_p) = \mathbb{K}_p(A^T A, A^T b)$, full column rank and positive singular values of $B_p$, exact residual-norm preservation $\|b - A V_p y\| = \|\tilde{b} - B_p y\|$, stationary PIT filtered representation (Proposition 1), and sharp characterization + counterexample for the `LowPrecPIT_paper.tex:271` Landweber filter comparison. |
| `Papers/arxiv_2512_00669/NonstationaryPIT.lean` | Sections 4.2, 4.3 & 5.1 | Nonstationary PIT projected and full-space recurrences, filter-factor bounds, monotonicity, and $O(\hat{\sigma}_i^2 / [\alpha^{(k)}]^2)$ increment bound (`LowPrecPIT_paper.tex:492–494`), recursive SVD filtered representation (Proposition 2), collapse to stationary PIT for constant $\alpha$ (Corollary 1), and exact + rounded effective filter-factor recovery. |
| `Papers/arxiv_2512_00669/SecantDiscrepancy.lean` | Section 4.1 & Section 5.3 | Projected and full-space discrepancy principle, $(η + 1)\varepsilon$ noise-free residual bound, linear discrepancy root and stabilized secant ratio, Algorithm 1 (`secantAlgTriple`), pseudoinverse optimality $\gamma^{(k+1)} < \phi^{(k+1)}$ and parameter positivity under GKB, and spectral-norm sensitivity of the monitored residual to loss of $U_p$ column orthogonality. |
| `Papers/arxiv_2512_00669/MainAlgorithm.lean` | Section 4.2 Algorithm 2 & Section 5.3 | Coupled Algorithm 2 state (`alg2AlphaSeq`, `alg2ProjIterate`, `alg2Iterate`), exact coupling to Algorithm 1 (`alg2ProjIterate_eq_secantRegIterate`) and Proposition 2 (`alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp`), discrepancy breakout and bounded-iteration stopping (`IsAlg2Breakout`, `alg2StopIndex`, `alg2BoundedOutput`), SVD squared-residual decomposition and small-subspace breakout obstruction, Kronecker *Gauss*/*Defocus* and RRE bridges, and concrete rational `p = 1` and `p = 2` Golub–Kahan witnesses. |

## Key Formalized Results

- **Minimum-norm least-squares and Landweber filtering (`LandweberFiltering.lean`)**:
  - `existsUnique_trueMinProb_eq_svdFilteredSol`
  - `landweberIterate_eq_svdFilteredSol`, `landweberFilter_mem_Icc`
  - `toEuclideanLin_precondLandweberIterate`, `precondLandweberIterate_eq_iteratedTikhonovIterate`, `transpose_tikhonovPrecond_mul_self`, `exists_section2_compactSVD_landweber_witness`
- **Golub–Kahan bidiagonalization and stationary PIT (`GolubKahanPIT.lean`)**:
  - `IsGKBDecomp.range_V_eq_krylovSubspace`, `IsGKBDecomp.fullSVD_singularValues_pos`, `IsGKBDecomp.norm_sub_toEuclideanLin_V_eq`
  - `stationaryPitProjIterate_eq_svdFilteredSol`, `stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp`, `stationaryPitIterate_eq_sum_V` (**Proposition 1**)
  - `stationaryFilterFactor_complement_lt_landweber_iff`, `exists_gkb_pit_filter_not_lt_landweber` (Section 3.3, `LowPrecPIT_paper.tex:271`)
- **Secant discrepancy update and nonstationary PIT (`SecantDiscrepancy.lean`, `NonstationaryPIT.lean`, `MainAlgorithm.lean`)**:
  - `IsGKBDecomp.satisfiesDiscrepancy_iff_full`, `discrepancy_true_residual_le`
  - `secant_linear_approx_root`, `secantGamma_lt_secantPhi_of_isGKBDecomp`, `secantAlphaSeq_pos_of_isGKBDecomp` (**Algorithm 1**)
  - `nonstationaryPitProjIterate_eq_svdFilteredSol`, `nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp` (**Proposition 2**)
  - `nonstationaryFilterFactor_eq_stationaryFilterFactor`, `nonstationaryPitProjIterate_const_eq_stationary_filtered` (**Corollary 1**)
  - `alg2ProjIterate_eq_secantRegIterate`, `alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp`, `IsGKBDecomp.isAlg2Breakout_iff_full`, `alg2BoundedOutput_true_residual_le_of_breakout`, `not_satisfiesDiscrepancy_of_lt_pinv_residual` (**Algorithm 2**)
- **Low-precision preliminaries, effective filter factors, and Kronecker operators (`KroneckerPrecision.lean`, `SecantDiscrepancy.lean`, `MainAlgorithm.lean`)**:
  - `binary64Precision_eq`, `binary32UnitRoundoff_bounds`, `binary16UnitRoundoff_bounds`, `unitRoundoff_strictAnti` (**Table 1**)
  - `effectiveFilterFactor_nonstationaryPit`, `effectiveFilterFactor_alg2`, `abs_effectiveFilterFactor_alg2_sub_fl_le`
  - `spectraMatrix_isSymm`, `spectraMatrix_toeplitz`, `spectraMatrix_pos`
  - `isCompactSVD_kroneckerCompactSVD`, `sum_kronecker_mulVec_vec`, `entryAbs_mul_mul_transpose_sub_flMatMul_le`, `defocus_kronecker_sum_residual_eq`, `gauss_kronecker_svdFilteredSol_eq_trueMinProb` (Section 5.3 *Gauss* & *Defocus*)
  - `relReconstError_alg2_sq`, `abs_norm_sub_toEuclideanLin_sub_norm_projected_le_l2OpNorm`, `abs_discrepancy_sub_alg2_le_l2OpNorm` (Section 5.3 RRE & orthogonality sensitivity)

## Formalization Notes

Two compiled claims in `arXiv:2512.00669v1` (`LowPrecPIT_paper.tex`) do not hold as stated under all standing hypotheses and are accompanied by verified counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), sharp repaired statements, and proofs of all downstream results:

1. **Transpose placement in the Tikhonov preconditioner identity (`LowPrecPIT_paper.tex:150`, `arXiv:2512.00669v1`)**:
   - Using $A = U \Sigma V^T$ with orthogonal $U \in \mathbb{R}^{m \times m}$, $V \in \mathbb{R}^{n \times n}$ and $M = D V^T$ where $D^2 = \Sigma^T \Sigma + \alpha^2 I$, `LowPrecPIT_paper.tex:150` writes $M^T M = (A^T A + \alpha^2 I) = (V^T \Sigma^T \Sigma V + \alpha^2 I) = V^T D^2 V$. Since $A^T A = V \Sigma^T \Sigma V^T$, the factors $V$ and $V^T$ are transposed; the true identity is $M^T M = V D^2 V^T = A^T A + \alpha^2 I$, matching the projected counterpart $\hat{V}(\hat{\Sigma}^2 + \alpha^2 I)\hat{V}^T = \hat{V}\hat{D}^2\hat{V}^T$ at `LowPrecPIT_paper.tex:206`.
   - **Counterexample (`Papers/arxiv_2512_00669/LandweberFiltering.lean`)**: `Papers.arxiv_2512_00669.exists_transpose_precond_sq_ne_tikhonovNormal` constructs a concrete non-zero $2 \times 2$ matrix $A$ with $\|A\|_2 = 1$, positive singular values $1, 1/2$, full SVD $D$ (`D.U = 1`, `D.V = Matrix.givensFinTwo`), $\alpha = 1 > 0$, and invertible $M = D_{\mathrm{diag}} V^T$ such that $V^T D_{\mathrm{diag}}^2 V \neq A^T A + \alpha^2 I$ while $M^T M = V D_{\mathrm{diag}}^2 V^T = A^T A + \alpha^2 I$.
   - **Sharp repair and downstream proofs**: `Papers.arxiv_2512_00669.transpose_tikhonovPrecond_mul_self` establishes $M^T M = V D_{\mathrm{diag}}^2 V^T = A^T A + \alpha^2 I$, and `Papers.arxiv_2512_00669.precondLandweberIterate_tikhonovPrecond_eq_iteratedTikhonovIterate` together with all downstream stationary and nonstationary PIT filtered-solution theorems are proved on the repaired identity.

2. **Stationary PIT vs. Landweber filter-factor comparison (`LowPrecPIT_paper.tex:271`, `arXiv:2512.00669v1`)**:
   - Following Proposition 1, `LowPrecPIT_paper.tex:271` asserts that $(\alpha^2 / (\hat{\sigma}_i^2 + \alpha^2))^k < (1 - \hat{\sigma}_i^2)^k$ holds for all $\alpha > 0$. Because $(1 - \hat{\sigma}_i^2)(\hat{\sigma}_i^2 + \alpha^2) - \alpha^2 = \hat{\sigma}_i^2(1 - (\hat{\sigma}_i^2 + \alpha^2))$, for $0 < \hat{\sigma}_i < 1$, $\alpha > 0$, and $k \ge 1$ the inequality holds if and only if $\hat{\sigma}_i^2 + \alpha^2 < 1$, and strictly reverses whenever $\hat{\sigma}_i^2 + \alpha^2 > 1$ (for example at $\alpha = 1$).
   - **Counterexample (`Papers/arxiv_2512_00669/GolubKahanPIT.lean`)**: `Papers.arxiv_2512_00669.exists_gkb_pit_filter_not_lt_landweber` constructs $A = \mathrm{diag}(1, 1/2)$ with $\|A\|_2 = 1$, $b = (1, 1)^T$, a $1$-step Golub–Kahan decomposition `IsGKBDecomp A b U_1 V_1 B_1` with $B_1(0,0) \neq 0$, singular value $\hat{\sigma}_0 = \sqrt{17/20} \in (0, 1)$, $\alpha = 1 > 0$, and $k = 1$ satisfying $(1 - \hat{\sigma}_0^2)^k = 3/20 < 20/37 = (\alpha^2 / (\hat{\sigma}_0^2 + \alpha^2))^k$ and $\psi_0^{(1)} < \phi_0^{(1)}$.
   - **Sharp repair**: `Papers.arxiv_2512_00669.stationaryFilterFactor_complement_lt_landweber_iff` and `Papers.arxiv_2512_00669.landweberFilter_lt_stationaryFilterFactor_iff` prove the exact equivalence with $\hat{\sigma}^2 + \alpha^2 < 1$.
