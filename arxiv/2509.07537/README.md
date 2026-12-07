# Formalization of `arXiv:2509.07537v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Krzysztof
Burnecki, and Diego Krapf, *"Two-dimensional fractional Brownian motion: Analysis in time and
frequency domains"* (`arXiv:2509.07537v2`, DOI `10.1088/1751-8121/ae59d1`).

## Source & Attribution

- **Title**: *Two-dimensional fractional Brownian motion: Analysis in time and frequency domains*
- **Author(s)**: Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Krzysztof Burnecki,
  Diego Krapf
- **Copyright**: Copyright © 2025 Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska,
  Krzysztof Burnecki, Diego Krapf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07537v2 (`arXiv:2509.07537v2`); DOI:
  https://doi.org/10.1088/1751-8121/ae59d1; arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all analytical definitions, theorems, remarks, and appendix proofs of the
compiled v2 source (`mainJPA.tex`, `arXiv:2509.07537v2`) for both **causal** and
**well-balanced** two-dimensional fractional Brownian motion (2D fBm) across the full parameter
range $H_1, H_2 \in (0, 1)$, $|\rho| \le 1$, $\sigma_1, \sigma_2 \in \mathbb{R}$, including the
logarithmic boundary case $H_1 + H_2 = 1$.

- All stochastic processes are constructed on canonical `Mathlib` / `TauCeti` / `PaperLib`
  carriers (`ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.IsTwoSidedFBM`,
  `ProbabilityTheory.IsTwoSidedFBM.twoSidedWienerL2`, `MeasureTheory.Lp.bochnerPlancherelEquivReal`,
  `TauCeti.covariance_congr_ae`).
- A reusable two-sided Wiener integral isometry on $L^2(\mathbb{R})$ was added in
  `PaperLib/Probability/StochasticIntegration/WienerIntegral/TwoSided.lean`.
- Ten minor formula discrepancies in `mainJPA.tex` (`arXiv:2509.07537v2`)—kernel sign,
  normalization time typo, $\eta_{12}$ sign and $H_1+H_2=1$ pole, merged $\rho_{12}$ formula,
  stray $\rho_{jk}$ in increment covariance, off-diagonal $1/4$ factor in $C_{\mathrm{wb}}$,
  imaginary-part sign in trajectory PSD, missing $+1$ in $\Gamma(H_j+H_k+1)$, and erroneous
  $2/\tilde{\omega}^2$ imaginary asymptotic term (which also propagate into Remark 9)—are formally
  witnessed on genuine continuous 2D fBm processes and repaired throughout; see
  [Formalization Notes](#formalization-notes).
- Section 5 (*Numerical simulations*, Wood–Chan circulant embedding, Figs. 1–7) consists of
  numerical experiments/plots illustrating the analytical formulas and is outside the scope of
  formal theorem proving.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_07537.lean` | Root umbrella re-exporting all 12 modules |
| `Papers/arxiv_2509_07537/Kernels.lean` | Causal (`fPlus`), anti-causal (`fMinus`), well-balanced (`wbDiffKernel`) kernels in `L²(ℝ)` and their Fourier transforms |
| `Papers/arxiv_2509_07537/Parameters.lean` | Constants `causalConst`, `wbConst`, `rho12Causal`, `rho12WB`, `eta12Causal`, `wParam`, and spectral matrices `cCausal`, `cWB` |
| `Papers/arxiv_2509_07537/SpectralParams.lean` | Gamma/trigonometric bridges between time-domain parameters and `cCausal`, `cWB` |
| `Papers/arxiv_2509_07537/FourierIntegrals.lean` | Plancherel inner products and oscillatory Riesz/Mellin integrals |
| `Papers/arxiv_2509_07537/Model.lean` | Correlated Brownian motions, causal/well-balanced 2D fBm (`L²` and continuous modifications), 1D well-balanced fBm, and planar rotation laws |
| `Papers/arxiv_2509_07537/TimeDomainIntegrals.lean` | Closed-form kernel inner products for all $H_1, H_2 \in (0, 1)$, including $H_1 + H_2 = 1$ |
| `Papers/arxiv_2509_07537/MatrixFactorization.lean` | 1D well-balanced normalization (Appendix B Theorem 6) and spectral matrix factorizations `A A* = C` |
| `Papers/arxiv_2509_07537/Covariance.lean` | Auto- and cross-covariance theorems (Theorem 1, Remarks 1–5) |
| `Papers/arxiv_2509_07537/Increments.lean` | Increment covariance structure (Theorem 2) and time-domain errata witnesses (Errata 1–6) |
| `Papers/arxiv_2509_07537/SpectralIncrements.lean` | Increment PSD matrix, spectral moment representation, low-frequency asymptotics (Theorem 3, Remarks 6–7), and Erratum 7 witness |
| `Papers/arxiv_2509_07537/SpectralTrajectory.lean` | Exact finite-horizon trajectory PSD in derivative and derivative-free forms (Theorem 4, Remark 8), and Erratum 8 witness |
| `Papers/arxiv_2509_07537/SpectralAsymptotics.lean` | Uniform $O(\tilde{\omega}^{-4})$ asymptotics of $\mathcal{C}_{jk}, \mathcal{S}_{jk}$, high-frequency PSD (Theorem 5), long-horizon $T \to \infty$ dichotomy (Remark 9), and Errata 9–11 witnesses |

## Paper-to-Lean Result Index

Every declaration below lives in `namespace Papers.arxiv_2509_07537`.

- **Definition 1 (`mainJPA.tex:250–273`)**: `causal2DFbmL2`,
  `exists_continuous_causal2DFbm`, `causalConst`, `causal2DFbmL2_eq_matrix` (`Model.lean`,
  `Parameters.lean`).
- **Remark 1 (`mainJPA.tex:275–281`)**: `isTwoSidedFBM_normalized_marginal`,
  `covariance_causal2DFbmCont_diag` (`Covariance.lean`).
- **Definition 2 (`mainJPA.tex:284–315`)**: `wb2DFbmL2`,
  `exists_continuous_wb2DFbm`, `wbConst` (`Model.lean`, `Parameters.lean`; repaired kernel
  $f_+ - f_-$ per Erratum 1, witnessed by `erratum_wb2DFbmLiteral_var_ne_one`).
- **Theorem 1 (`mainJPA.tex:325–395`)**: `covariance_causal2DFbmCont_eq`,
  `covariance_wb2DFbmCont_eq`, `covariance_causal2DFbmL2_eq`, `covariance_wb2DFbmL2_eq`
  (`Covariance.lean`; repairs Errata 3–5, witnessed by `erratum_eta12Paper_sign`,
  `erratum_eta12Paper_sum_one`, `erratum_rho12_wb_vs_causal`).
- **Remark 2 (`mainJPA.tex:397–402`)**: `covariance_wb2DFbmCont_eq`, `crossCov_asymm_and_wb_symm`
  (`Covariance.lean`).
- **Remark 3 (`mainJPA.tex:404–408`)**:
  `causal2DFbmCont_law_eq_wb2DFbmCont_of_hurst_eq`, `causal2DFbmL2_eq_wb2DFbmL2_half_ae`
  (`Covariance.lean`, `Model.lean`).
- **Remark 4 (`mainJPA.tex:410–416`)**: `unit_time_correlation_eq` (`Covariance.lean`).
- **Remark 5 (`mainJPA.tex:434–435`)**: `exists_continuous_causal2DFbm`,
  `exists_continuous_wb2DFbm`, `rho12_sq_le_sq` (`Model.lean`, `Covariance.lean`).
- **Theorem 2 (`mainJPA.tex:445–455`)**: `covariance_inc_causal2DFbmCont`,
  `covariance_inc_wb2DFbmCont`, `covariance_inc_diag` (`Increments.lean`; repairs Erratum 6,
  witnessed by `erratum_eq16_stray_rho`).
- **Theorem 3 (`mainJPA.tex:531–577`)**: `spectralInc`, `spectralIncMatrix`,
  `spectralIncMatrix_entry_eq_spectralInc`, `spectral_moment_causal2DFbmCont`,
  `spectral_moment_wb2DFbmCont`, `tendsto_spectralInc_div_rpow_zero_right`,
  `tendsto_spectralInc_div_rpow_zero_left`, `tendsto_spectralIncMatrix_scale_zero_right`
  (`SpectralIncrements.lean`; repairs Erratum 7, witnessed by `erratum_cWBPaper_spectral_moment`).
- **Remark 6 (`mainJPA.tex:579–581`)**: `spectralInc_cCausal_diag_real_nonneg`,
  `spectralInc_cWB_diag_real_nonneg`, `spectralInc_cCausal_hermitian`,
  `spectralInc_cWB_hermitian` (`SpectralIncrements.lean`).
- **Remark 7 (`mainJPA.tex:582–584`)**: `aMatrixCausal_mul_conjTranspose`,
  `aMatrixWB_mul_conjTranspose` (`MatrixFactorization.lean`).
- **Theorem 4 (`mainJPA.tex:631–650`) & Remark 8 (`mainJPA.tex:652–664`)**:
  `trajPSD`, `specCosInt`, `specSinInt`, `deriv_specSinInt`, `deriv_specCosInt`,
  `integral_trajPSD_causal_eq`, `integral_trajPSD_wb_eq` (`SpectralTrajectory.lean`; repairs
  Erratum 8, witnessed by `erratum_thm_spectral_vfbm_im_sign`).
- **Theorem 5 (`mainJPA.tex:666–684`)**: `specCosInt_asymp`,
  `specSinInt_asymp`, `psd_asymp_causal_omegaTilde`, `psd_asymp_wb_omegaTilde`,
  `psd_asymp_causal_freq`, `psd_asymp_wb_freq` (`SpectralAsymptotics.lean`; repairs Errata 9–10,
  witnessed by `erratum_thm_psd_asymptotics_re_const`, `erratum_thm_psd_asymptotics_im_order`).
- **Remark 9 (`mainJPA.tex:687–699`)**: `psd_long_horizon_gt_one_causal`,
  `psd_long_horizon_gt_one_wb`, `psd_long_horizon_lt_one_causal`, `psd_long_horizon_lt_one_wb`,
  `psd_long_horizon_im_causal` (`SpectralAsymptotics.lean`; see Erratum 11 for reconciliation with
  `mainJPA.tex` v2 and propagated Errata 9–10).
- **Appendix B Definition 3 (`mainJPA.tex:950–957`) & Theorem 6 (`mainJPA.tex:961–1006`)**:
  `wb1DFbmL2`, `covariance_wb1DFbmL2`, `variance_wb1DFbmL2`, `variance_wb1DFbmL2_one`
  (`Model.lean`, `MatrixFactorization.lean`; repairs Erratum 2, witnessed by
  `erratum_thm_well_balanced_constant_ne_one`).

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`mainJPA.tex` of Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomańska, Krzysztof Burnecki,
and Diego Krapf, *"Two-dimensional fractional Brownian motion: Analysis in time and frequency
domains"* (`arXiv:2509.07537v2`, DOI `10.1088/1751-8121/ae59d1`).

Every item below is a repairable formula discrepancy witnessed by a public zero-`sorry` theorem
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on a genuine continuous
2D (or 1D) fractional Brownian motion, together with the repaired theorem proved for all
downstream results.

---

### Erratum 1: Well-balanced kernel sign (Definition 2, `mainJPA.tex:306`; Appendix B Definition 3, `mainJPA.tex:954`)

- **Source text**: Definition 2 (`mainJPA.tex:306`) and Appendix B Definition 3 (`mainJPA.tex:954`)
  write the well-balanced kernel as $f_+(s; t, H - \tfrac{1}{2}) + f_-(s; t, H - \tfrac{1}{2})$
  (with $f_\pm(x; t, \beta) = (t-x)_\pm^\beta - (-x)_\pm^\beta$).
- **Discrepancy**: Because $f_+(x; t, 0) = \mathbf{1}_{(0, t)}(x)$ and $f_-(x; t, 0) =
  -\mathbf{1}_{(0, t)}(x)$, the sum $f_+ + f_-$ vanishes identically in $L^2(\mathbb{R})$ at
  $H = \tfrac{1}{2}$ (and has Fourier transform proportional to $2i\sin(\frac{\pi D}{2})$, not
  $2\cos(\frac{\pi D}{2})$ as needed for $a^*_H$).
- **Witness**: `Papers.arxiv_2509_07537.erratum_wb2DFbmLiteral_var_ne_one` (`Increments.lean`)
  proves that at $H_1 = H_2 = \tfrac{1}{2}$, $\sigma_1 = \sigma_2 = 1$, the literal sum process
  has $\mathrm{Var}[X^{*,\mathrm{lit}}_1(1)] = 0 \ne 1$.
- **Repair**: Use the difference kernel $f_+ - f_-$ (`wbDiffKernel` / `wb2DFbmL2` / `wb1DFbmL2`),
  whose Fourier transform gives the factor $2\cos(\frac{\pi(H - 1/2)}{2})$ matching Definition 2's
  $a^{*2}_H$ formula and Theorem 6 across all $H \in (0, 1)$, and coincides with the causal 2D
  Brownian motion at $H_1 = H_2 = \tfrac{1}{2}$ (`causal2DFbmL2_eq_wb2DFbmL2_half`).

---

### Erratum 2: Time index in normalization condition (Appendix B Theorem 6, `mainJPA.tex:963`)

- **Source text**: Appendix B Theorem 6 (`mainJPA.tex:963`) states that $a^*_H$ is chosen so that
  "$\langle X^{*2}(t) \rangle = 1$ for the well-balanced 1D fBm" (for general $t$).
- **Discrepancy**: By self-similarity, $\mathrm{Var}[X^*(t)] = |t|^{2H}$, which equals $1$ if and
  only if $|t| = 1$ (as used in the proof of Theorem 6 when setting $t = s = 1$).
- **Witness**: `Papers.arxiv_2509_07537.erratum_thm_well_balanced_constant_ne_one`
  (`Increments.lean`) proves that at $H = \tfrac{1}{4}$ and $t = 2$,
  $\mathrm{Var}[X^*(2)] = \sqrt{2} \ne 1$.
- **Repair**: `variance_wb1DFbmL2` proves $\mathrm{Var}[X^*(t)] = |t|^{2H}$ for all $t \in
  \mathbb{R}$, and `variance_wb1DFbmL2_one` proves $\mathrm{Var}[X^*(1)] = 1$
  (`MatrixFactorization.lean`).

---

### Erratum 3: Sign of the asymmetry parameter $\eta_{12}$ (Theorem 1, `mainJPA.tex:348`)

- **Source text**: Theorem 1 (`mainJPA.tex:348`) gives
  $$\eta_{12} = \rho \frac{\sqrt{\Gamma(2H_1+1)\Gamma(2H_2+1)\sin(H_1\pi)\sin(H_2\pi)}}{\Gamma(H_1+H_2+1)\cos\left(\frac{H_1+H_2}{2}\pi\right)} \sin\left[\frac{(H_2-H_1)\pi}{2}\right]$$
  for $w_{jk}(u) = \rho_{jk} - \eta_{jk} \operatorname{sign}(u)$ (`mainJPA.tex:336`).
- **Discrepancy**: With the convention $w_{jk}(u) = \rho_{jk} - \eta_{jk}\operatorname{sign}(u)$,
  evaluating the causal Plancherel integral yields the opposite sign on $\eta_{12}$ for
  $H_1 + H_2 \ne 1$.
- **Witness**: `Papers.arxiv_2509_07537.erratum_eta12Paper_sign` (`Increments.lean`) proves
  that on a genuine continuous causal 2D fBm at $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{1}{2}$,
  $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, $t = 1$, $s = 2$, $\mathrm{Cov}(Z_1(1), Z_2(2))$ strictly
  disagrees with Theorem 1 evaluated with the printed $\eta_{12}$.
- **Repair**: Define `eta12Causal` with the negated sign for $H_1 + H_2 \ne 1$; Theorem 1 holds
  identically (`covariance_causal2DFbmCont_eq`, `Covariance.lean`).

---

### Erratum 4: Boundary value of $\eta_{12}$ at $H_1 + H_2 = 1$ (Theorem 1, `mainJPA.tex:336, 348`)

- **Source text**: Theorem 1 (`mainJPA.tex:336–337`) includes the case $H_1 + H_2 = 1$ with
  $w_{12}(u) = \rho_{12} - \eta_{12}\operatorname{sign}(u)\log|u|$, while the formula for
  $\eta_{12}$ (`mainJPA.tex:348`) divides by $\cos\left(\frac{H_1+H_2}{2}\pi\right) = \cos(\pi/2) = 0$.
- **Discrepancy**: The printed $\eta_{12}$ formula has a $0$-denominator at $H_1 + H_2 = 1$ (and
  does not provide the finite coefficient of the $\operatorname{sign}(u)\log|u|$ term).
- **Witness**: `Papers.arxiv_2509_07537.erratum_eta12Paper_sum_one` (`Increments.lean`) proves
  that at $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{3}{4}$, $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, the
  printed formula totalizes to $0$ whereas a genuine continuous causal 2D fBm has strictly
  asymmetric cross-covariance $\mathrm{Cov}(Z_1(1), Z_2(2)) \ne \mathrm{Cov}(Z_1(2), Z_2(1))$.
- **Repair**: At $H_1 + H_2 = 1$, the exact coefficient is
  $$\eta_{12} = -\frac{2\rho}{\pi}\sqrt{\Gamma(2H_1+1)\Gamma(2H_2+1)\sin(H_1\pi)\sin(H_2\pi)}\sin\left(\frac{(H_2-H_1)\pi}{2}\right),$$
  formalized in `eta12Causal` (`Parameters.lean`) and proved in `covariance_causal2DFbmCont_eq`
  (`Covariance.lean`).

---

### Erratum 5: Distinct $\rho_{12}$ formulas for causal vs. well-balanced 2D fBm (Theorem 1, `mainJPA.tex:339–344`)

- **Source text**: Theorem 1 (`mainJPA.tex:339–344`) assigns the same $\rho_{12}$ formula
  (containing the factor $\cos\left[\frac{(H_2-H_1)\pi}{2}\right]$) to both the causal and
  well-balanced 2D fBm.
- **Discrepancy**: Because the well-balanced kernel is purely real-phased in Fourier space, its
  cross-correlation parameter $\rho_{12}^{\mathrm{wb}}$ omits the causal phase factor
  $\cos\left[\frac{(H_2-H_1)\pi}{2}\right]$ (matching Appendix C); hence $\rho_{12}^{\mathrm{c}} =
  \rho_{12}^{\mathrm{wb}} \cos\left[\frac{(H_2-H_1)\pi}{2}\right] \ne \rho_{12}^{\mathrm{wb}}$
  whenever $\rho \ne 0$ and $H_1 \ne H_2$.
- **Witness**: `Papers.arxiv_2509_07537.erratum_rho12_wb_vs_causal` (`Increments.lean`) proves
  that on a genuine continuous well-balanced 2D fBm at $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{3}{4}$,
  $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, $\mathrm{Cov}(Z_1^*(1), Z_2^*(1)) =
  \rho_{12}^{\mathrm{wb}} \ne \rho_{12}^{\mathrm{c}}$.
- **Repair**: Separate `rho12Causal` and `rho12WB` (`Parameters.lean`) and prove exact covariance
  theorems for each (`covariance_causal2DFbmCont_eq`, `covariance_wb2DFbmCont_eq`,
  `Covariance.lean`).

---

### Erratum 6: Stray outer factor $\rho_{jk}$ in increment covariance (Theorem 2, `mainJPA.tex:445–447`)

- **Source text**: Theorem 2 (`mainJPA.tex:445–447`) prints an overall prefactor
  $\frac{\sigma_j\sigma_k\rho_{jk}}{2}$ outside the bracket containing $w_{jk}$ (which already
  includes $\rho_{jk}$ inside $w_{jk}(u) = \rho_{jk} - \eta_{jk}\operatorname{sign}(u)$).
- **Discrepancy**: The stray outer $\rho_{jk}$ squares $\rho_{jk}$ in the symmetric part and
  multiplies $\eta_{jk}$ by $\rho_{jk}$.
- **Witness**: `Papers.arxiv_2509_07537.erratum_eq16_stray_rho` (`Increments.lean`) proves that
  on a genuine continuous causal 2D fBm at $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{3}{4}$,
  $\sigma_1 = \sigma_2 = 1$, $\rho = \tfrac{1}{2}$, $\delta = 1$, $t = s = 0$, the true increment
  cross-covariance is $\rho_{12}^{\mathrm{c}}$ whereas the printed formula gives
  $(\rho_{12}^{\mathrm{c}})^2 \ne \rho_{12}^{\mathrm{c}}$.
- **Repair**: Remove the stray outer $\rho_{jk}$ (`covariance_inc_causal2DFbmCont`,
  `covariance_inc_wb2DFbmCont`, `Increments.lean`).

---

### Erratum 7: Missing factor of $4$ in off-diagonal $c^{\mathrm{wb}}_{jk}$ (Theorem 3, `mainJPA.tex:540`)

- **Source text**: Theorem 3 (`mainJPA.tex:538, 540`) writes diagonal entries $c^{\mathrm{wb}}_{jj}$
  with prefactor $\frac{2}{\pi}$ but off-diagonal entries $c^{\mathrm{wb}}_{jk}$ ($j \ne k$) with
  prefactor $\frac{1}{2\pi}$.
- **Discrepancy**: The correct off-diagonal prefactor is also $\frac{2}{\pi}$ (four times larger
  than $\frac{1}{2\pi}$), as matches the Hermitian factorization $C_{\mathrm{wb}} =
  A_{\mathrm{wb}} A_{\mathrm{wb}}^*$ and the spectral moment identity.
- **Witness**: `Papers.arxiv_2509_07537.erratum_cWBPaper_spectral_moment`
  (`SpectralIncrements.lean`) proves that on a genuine continuous well-balanced 2D fBm at
  $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{3}{4}$, $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, integrating
  the increment PSD formed with the printed `cWBPaper` over $(-\pi, \pi)$ yields $\tfrac{1}{4}$ of
  the true increment cross-covariance $\mathrm{Cov}(\Delta^1 Z_1^*(0), \Delta^1 Z_2^*(0)) \ne 0$.
- **Repair**: Use prefactor $\frac{2}{\pi}$ for all entries of `cWB` (`Parameters.lean`),
  recovering both the Hermitian factorization (`aMatrixWB_mul_conjTranspose`) and the exact spectral
  moment identity (`spectral_moment_wb2DFbmCont`, `SpectralIncrements.lean`).

---

### Erratum 8: Imaginary-part sign errors in trajectory PSD (Theorem 4, `mainJPA.tex:637`, and Remark 8, `mainJPA.tex:661`)

- **Source text**: Theorem 4 (`mainJPA.tex:637`) prints the imaginary bracket multiplying
  $i \eta_{jk}$ as
  $$\frac{1-\cos\tilde{\omega}}{\tilde{\omega}}\mathcal{C}_{jk} - \left(1 + \frac{\sin\tilde{\omega}}{\tilde{\omega}}\right)\mathcal{S}_{jk} - \frac{\mathrm{d}}{\mathrm{d}\tilde{\omega}}\mathcal{C}_{jk},$$
  and Remark 8 (`mainJPA.tex:661`) prints the corresponding derivative-free bracket with
  $\frac{1-\cos\tilde{\omega}+H_j+H_k+1}{\tilde{\omega}}\mathcal{C}_{jk} - \left(1+\frac{\sin\tilde{\omega}}{\tilde{\omega}}\right)\mathcal{S}_{jk} - \frac{\cos\tilde{\omega}}{\tilde{\omega}}$.
- **Discrepancy**: Evaluating the double integral on $[0, 1]^2$ yields
  $$\frac{1-\cos\tilde{\omega}}{\tilde{\omega}}\mathcal{C}_{jk} + \left(1 - \frac{\sin\tilde{\omega}}{\tilde{\omega}}\right)\mathcal{S}_{jk} + \frac{\mathrm{d}}{\mathrm{d}\tilde{\omega}}\mathcal{C}_{jk} = \frac{1-\cos\tilde{\omega}-(H_j+H_k+1)}{\tilde{\omega}}\mathcal{C}_{jk} + \left(1 - \frac{\sin\tilde{\omega}}{\tilde{\omega}}\right)\mathcal{S}_{jk} + \frac{\cos\tilde{\omega}}{\tilde{\omega}}.$$
- **Witness**: `Papers.arxiv_2509_07537.erratum_thm_spectral_vfbm_im_sign`
  (`SpectralTrajectory.lean`) proves that on a genuine continuous causal 2D fBm at
  $H_1 = \tfrac{1}{4}$, $H_2 = \tfrac{1}{2}$, $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, $T = 1$,
  $f = \pi$, the true $\Im\langle S_{12}(\pi, 1)\rangle$ strictly disagrees with both printed
  formulas.
- **Repair**: Proved in both derivative and derivative-free forms in `integral_trajPSD_causal_eq`
  (`SpectralTrajectory.lean`).

---

### Erratum 9: Missing $+1$ in $\Gamma(H_j+H_k+1)$ for $a_{jk}$ (Theorem 5, `mainJPA.tex:680`)

- **Source text**: Theorem 5 (`mainJPA.tex:680`) defines the asymptotic coefficient as
  $a_{jk} = \Gamma(H_j + H_k)\sin\left(\frac{\pi}{2}(H_j + H_k)\right)$.
- **Discrepancy**: From the Mellin/incomplete-Gamma expansion of $\int_0^1 e^{i\tilde{\omega} x}
  x^\alpha\,\mathrm{d}x$ ($\alpha = H_j + H_k$), the true constant is
  $\Gamma(H_j + H_k + 1)\sin\left(\frac{\pi}{2}(H_j + H_k)\right)$ (differing by a factor of
  $H_j + H_k$ whenever $H_j + H_k \ne 1$).
- **Witness**: `Papers.arxiv_2509_07537.erratum_thm_psd_asymptotics_re_const`
  (`SpectralAsymptotics.lean`) proves that on a genuine continuous causal 2D fBm with
  $H_1 = H_2 = \tfrac{1}{4}$ ($\alpha = \tfrac{1}{2}$), $\sigma_1 = \sigma_2 = 1$, $\rho = 0$,
  $T = 1$, $\tilde{\omega}^{3/2}\Re\langle S_{11}(\tilde{\omega}, 1)\rangle \to
  \Gamma(\tfrac{3}{2})\sin(\tfrac{\pi}{4}) \ne \Gamma(\tfrac{1}{2})\sin(\tfrac{\pi}{4})$.
- **Repair**: Define `psdAsympConst α = Γ(α + 1) * sin(π * α / 2)` and prove the uniform
  $O(\tilde{\omega}^{-4})$ expansion in `psd_asymp_causal_omegaTilde` and
  `psd_asymp_wb_omegaTilde` (`SpectralAsymptotics.lean`).

---

### Erratum 10: Imaginary-part high-frequency asymptotic expansion (Theorem 5, `mainJPA.tex:676–677`)

- **Source text**: Theorem 5 (`mainJPA.tex:676–677`) claims that the bracket multiplying
  $T^{H_j+H_k+1}\sigma_j\sigma_k\eta_{jk}$ in $\Im\langle S_{jk}(\tilde{\omega}, T)\rangle$ has
  integer-power terms $\frac{2}{\tilde{\omega}^2} - \frac{3-\cos\tilde{\omega}}{\tilde{\omega}^3}
  + O(\tilde{\omega}^{-4})$ and negated fractional terms starting with
  $-a_{jk}\cot(\frac{\pi}{2}(H_j+H_k))\tilde{\omega}^{-(H_j+H_k+1)}$.
- **Discrepancy**: In the true imaginary bracket (repaired per Erratum 8), the
  $\tilde{\omega}^{-2}$ term cancels identically to $0$, leaving
  $-\frac{\alpha(1+\cos\tilde{\omega})}{\tilde{\omega}^3} +
  \Gamma(\alpha+1)\sin(\tfrac{\pi\alpha}{2})\left[\frac{\cot(\frac{\pi\alpha}{2})}{\tilde{\omega}^{\alpha+1}}
  + \frac{\alpha + \cos\tilde{\omega} - \sin\tilde{\omega}\cot(\frac{\pi\alpha}{2})}{\tilde{\omega}^{\alpha+2}}\right]
  + O(\tilde{\omega}^{-4})$.
- **Witness**: `Papers.arxiv_2509_07537.erratum_thm_psd_asymptotics_im_order`
  (`SpectralAsymptotics.lean`) proves that on a genuine continuous causal 2D fBm with
  $H_1 = \tfrac{1}{2}$, $H_2 = \tfrac{3}{4}$ ($\alpha = \tfrac{5}{4} > 1$),
  $\sigma_1 = \sigma_2 = 1$, $\rho = 1$, $T = 1$,
  $\tilde{\omega}^2 \Im\langle S_{12}(\tilde{\omega}, 1)\rangle \to 0$ as
  $\tilde{\omega} \to \infty$, whereas the printed leading term predicts $2\eta_{12} \ne 0$.
- **Repair**: Proved with exact $O(\tilde{\omega}^{-4})$ remainder in `psd_asymp_causal_omegaTilde`
  and `psd_asymp_causal_freq` (`SpectralAsymptotics.lean`).

---

### Erratum 11: Long-horizon $T \to \infty$ asymptotics (Remark 9, `mainJPA.tex:688–693`)

- **Source text (`arXiv:2509.07537v2`)**: In `mainJPA.tex:688–693`, Remark 9 already factors out
  $\rho_{jk}$ and includes $a_{jk}$ (as well as the $1/(f^2 T^{1-H_j-H_k})$ subleading term for
  $H_j + H_k < 1$):
  - for $H_j + H_k > 1$:
    $\Re\langle S_{jk}(f, T)\rangle \sim \sigma_j\sigma_k\rho_{jk}\left[\frac{1}{f^2}T^{H_j+H_k-1} + \frac{a_{jk}}{f^{H_j+H_k+1}} + o(1)\right]$
    and
    $\Im\langle S_{jk}(f, T)\rangle \sim \sigma_j\sigma_k\eta_{jk}\left[\frac{2}{f^2}T^{H_j+H_k-1} - \frac{a_{jk}\cot(\frac{\pi}{2}(H_j+H_k))}{f^{H_j+H_k+1}} + o(1)\right]$;
  - for $H_j + H_k < 1$:
    $\Re\langle S_{jk}(f, T)\rangle \sim \sigma_j\sigma_k\rho_{jk}\left[\frac{a_{jk}}{f^{H_j+H_k+1}} + \frac{1}{f^2 T^{1-H_j-H_k}} + o(T^{H_j+H_k-1})\right]$
    and
    $\Im\langle S_{jk}(f, T)\rangle \sim \sigma_j\sigma_k\eta_{jk}\left[\frac{-a_{jk}\cot(\frac{\pi}{2}(H_j+H_k))}{f^{H_j+H_k+1}} + \frac{2}{f^2 T^{1-H_j-H_k}} + o(T^{H_j+H_k-1})\right]$.
- **Discrepancy**: While v2 (`mainJPA.tex`) corrects earlier v1 omissions of $\rho_{jk}$ and
  $a_{jk}$ in the real part, Remark 9 still inherits Errata 9 and 10 from Theorem 5:
  (i) $a_{jk}$ is defined in Theorem 5 (`mainJPA.tex:680`) without the $+1$ in
  $\Gamma(H_j + H_k + 1)$, making the $a_{jk}/f^{H_j+H_k+1}$ terms off by a factor of $H_j + H_k$
  for $H_j + H_k \ne 1$; and (ii) in $\Im\langle S_{jk}(f, T)\rangle$, the $\frac{2}{f^2}T^{H_j+H_k-1}$
  and $\frac{2}{f^2 T^{1-H_j-H_k}}$ terms cancel identically and the $\cot$ term has the opposite
  sign, so $\Im\langle S_{jk}(f, T)\rangle \to \sigma_j\sigma_k\eta_{jk} \frac{\Gamma(H_j+H_k+1)\cos(\frac{\pi}{2}(H_j+H_k))}{f^{H_j+H_k+1}}$
  as $T \to \infty$.
- **Witness**: `Papers.arxiv_2509_07537.erratum_remark_long_horizon_lt_one`
  (`SpectralAsymptotics.lean`) additionally witnesses the v1 real-part omissions on genuine
  continuous causal 2D fBm processes: (a) at $H_1 = H_2 = \tfrac{1}{4}$, $\sigma_1 = \sigma_2 = 1$,
  $f = 1$, $\Re\langle S_{11}(1, T)\rangle \to \Gamma(\tfrac{3}{2})\sin(\tfrac{\pi}{4}) \ne 1$;
  and (b) at $H_1 = \tfrac{1}{2}$, $H_2 = \tfrac{3}{4}$, $\sigma_1 = \sigma_2 = 1$, $\rho = 0$,
  $f = 1$, $\Re\langle S_{12}(1, T)\rangle = 0$ identically for all $T > 0$. The v2 inherited
  discrepancies are witnessed by `erratum_thm_psd_asymptotics_re_const` and
  `erratum_thm_psd_asymptotics_im_order`.
- **Repair**: Proved for both causal and well-balanced 2D fBm (including the imaginary-part limit)
  in `psd_long_horizon_gt_one_causal`, `psd_long_horizon_gt_one_wb`,
  `psd_long_horizon_lt_one_causal`, `psd_long_horizon_lt_one_wb`, and
  `psd_long_horizon_im_causal` (`SpectralAsymptotics.lean`).
