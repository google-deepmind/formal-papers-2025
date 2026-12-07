# Formalization of *An etude on a renormalization* (`arXiv:2504.12818`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Aleksandr V. Ivanov's paper *An etude on a renormalization* (`arXiv:2504.12818v1`, DOI `10.1142/S0219025725500092`, compiled source `34_eng.tex`). All compiled definitions, constructions, examples, lemmas, theorems, and comparative remarks across Sections 2–3 are proved in `namespace Papers.arxiv_2504_12818`, with formal counterexamples and sharp repairs for minor source discrepancies recorded in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *An etude on a renormalization*
- **Author(s)**: Aleksandr V. Ivanov
- **Copyright**: Copyright © 2025 Aleksandr V. Ivanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12818 (`arXiv:2504.12818v1`); DOI: https://doi.org/10.1142/S0219025725500092; Published (math-ph, DOI 10.1142/S0219025725500092)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Axioms**: Every theorem and lemma is verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Source remarks & conclusion**: Prose-only motivation and open discussion in Section 1 (`34_eng.tex:79-90`), Borel-summation remark (Remark 9, `34_eng.tex:459-460`), and future-work discussion (Section 4, `34_eng.tex:651-670`) introduce no additional formal claims beyond the Section 2–3 results formalized below; Remark 11 (`34_eng.tex:592-608`) is the comparative summary table of `tendsto_phiFin_iff_inBClass1`, `zLim_eq_zero_of_pos`, `RegularizingData.tendsto_r_atTop`, and `wickOp_invRegBeta_X`.
- **Discrepancies & repairs**: Five local statement/formula slips in `34_eng.tex` (Lemma 4 `Z(1, β) = 1` vs `Z(0, β) = 1`; Theorem 2 missing `λ` in `β_r(Λ)`/`N(Λ)` and `(π λ)^{-1/2}` vs `(4 π λ)^{-1/2}`; Example 2 discontinuous indicator profile and Definition 7 `s ≠ 0` guard; Example 1 missing closing cyclic factor `G(x_k, x_1)`; Remark 2 sign of `Im(s)`) are formally refuted and repaired in `Papers.arxiv_2504_12818.Errata` and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`34_eng.tex`) | Main Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2504_12818`](Papers/arxiv_2504_12818/) | Root export | Re-exports all modules below |
| [`Defs`](Papers/arxiv_2504_12818/Defs.lean) | Defs 1–8; Rem 1 | `seqProj`, `InBClass`, `bSum`, `specMin`, `harmonicSpectrum`, `pSpectrum`, `actionQuad`, `actionNormSq`, `gaussianProductMeasure`, `phiFin`, `phiFinC`, `fFin`, `gFin`, `phiLim`, `RegularizingData`, `IsAdmissibleRenormShift`, `IsRenormalizablePhi`, `zFin`, `zFinC`, `zLim`, `zLimC` |
| [`DirichletBallGreen`](Papers/arxiv_2504_12818/DirichletBallGreen.lean) | Ex 1 (Green kernel, asymptotics, HS) | `unitBallOpens`, `euclidFin2EquivComplex`, `unitBallGreenKernel`, `unitBallGreenKernel_two_near_diag_tendsto`, `unitBallGreenKernel_ge_three_near_diag_tendsto`, `tendsto_unitBallGreenKernel_atTop`, `unitBallGreenOp`, `unitBallGreenOp_eq_dirichletSolutionOperator`, `unitBallGreenKernel_memLp_two_prod` |
| [`DirichletBallSpectrum`](Papers/arxiv_2504_12818/DirichletBallSpectrum.lean) | Ex 1 (spectrum, `b_1 = ∞`, `B_2`, trace) | `unitBallEigenbasis`, `unitBallEigenvalues`, `isDirichletEigenvalue_iff_unitBallEigenvalues`, `unitBallGreenOp_eigenmode`, `hasSum_unitBallGreenKernelLp`, `unitBallEigenvalues_inBClass2`, `unitBallEigenvalues_not_inBClass1`, `unitBall_cyclic_trace_eq_bSum`, `unitBall_unclosed_green_integral_pos` |
| [`MathApproach`](Papers/arxiv_2504_12818/MathApproach.lean) | Lemmas 1–3; Ex 2; Rems 2–7; Thm 1 | `phiFin_eq_integral_gaussianProductMeasure`, `phiFin_eq_fFin_mul_cexp_gFin`, `fLim_memLp`, `tendsto_phiFin_iff_inBClass1`, `canonicalRegularizingData`, `tendsto_tsum_invRegBeta_of_inBClass1`, `gRenorm`, `phiRenorm`, `tendsto_phiInvLim_renorm`, `isRenormalizablePhi_of_inBClass2`, `phiRenorm_eq_phiLim_of_inBClass1` |
| [`QuarticVanishing`](Papers/arxiv_2504_12818/QuarticVanishing.lean) | Lemma 4 (eq. (11) and proof estimates) | `zFin_zero_lam`, `zLim_zero_lam`, `zFin_eq_hubbard_stratonovich`, `abs_deriv_fFin_le`, `abs_deriv_phase_le`, `norm_deriv_hAux_le`, `zFin_eq_ibp`, `abs_zFin_le`, `tendsto_zFin_eq_zero_of_pos`, `zLim_eq_zero_of_pos`, `zLim_one_ne_one` |
| [`QuarticRenorm`](Papers/arxiv_2504_12818/QuarticRenorm.lean) | Theorem 2; Rem 8 (eqs. (12)–(16)) | `tendsto_zFin_regBeta`, `zLim_regBeta_eq_integral`, `shifted_quartic_fin_integral_eq`, `betaRenorm`, `renormMult`, `zFinC_betaRenorm_mul_renormMultFin_eq`, `tendsto_zFinC_betaRenorm`, `zLimC_betaRenorm_mul_renormMult_eq`, `zRenorm`, `zRenormC`, `tendsto_zRenormPre`, `analyticOnNhd_zRenormC`, `exists_zRenorm_ne_zero`, `ae_zRenorm_ne_zero`, `betaRenorm_ne_unscaled`, `zRenorm_ne_uncorrected_prefactor` |
| [`WickDiagrams`](Papers/arxiv_2504_12818/WickDiagrams.lean) | Exs 3–7; Defs 9–11; Lemma 5 | `coordLaplacian`, `integral_exp_linear_gaussian`, `integral_actionNormSq_pow_eq_laplacian_exp`, `hasSum_integral_gaussian_std_even_pow`, `propagator`, `diagramQuad`, `cycleDiagramVal_eq`, `allPairings`, `allNoTadpolePairings`, `pairingDiagramVal_eq_prod_cycle`, `wickOp`, `wickOpNoTadpole`, `wickOp_X_pow_eq_sum_wickOpNoTadpole` |
| [`FormalSeriesRenorm`](Papers/arxiv_2504_12818/FormalSeriesRenorm.lean) | Defs 12–13; Exs 3, 8; Rems 10–12; Thm 3 | `physFunctionalSeries`, `physPhiSeries`, `physZSeries`, `wickOp_singleOne_X_pow`, `hasSum_physPhiSeries_singleOne_of_abs_lt_one`, `hubbardStratonovich_coeff_physPhiSeries`, `wickOp_sub_C_pow`, `renormPhysPhiSeries`, `renormPhysZSeries`, `actionQuad_add_const_tsum`, `wickNoTadpoleLimit`, `tendsto_coeff_renormPhysPhiSeries`, `tendsto_coeff_renormPhysZSeries`, `isAdmissibleRenormShift_physPhi`, `isAdmissibleRenormShift_physZ` |
| [`Errata`](Papers/arxiv_2504_12818/Errata.lean) | Exs 1–2; Rem 2; Def 7; Lemma 4; Thm 2 | `lemma_4_inconsistent`, `lemma_4_harmonic_witness`, `renormMult_ne_unscaled`, `theorem_2_harmonic_witness`, `example_2_indicator_not_regularizing`, `example_2_canonical_harmonic_nonempty`, `def_7_shift_at_zero_contradiction`, `remark_2_sign_counterexample`, `phiFinC_shift_im`, `example_1_B3_unclosed_integral`, `example_1_B3_bSum_two_le`, `example_1_unclosed_counterexample`, `example_1_cyclic_trace_repair` |

## Canonical Shared Infrastructure

- Gaussian integrals, MGF derivatives, Fourier inversion, `L²` / Sobolev analysis, and analytic isolated-zeros theorem from `Mathlib` (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.mgf`, `MeasureTheory.Measure.infinitePi`, `AnalyticOnNhd`, `Polynomial ℂ`, `PowerSeries ℂ`, `HilbertBasis`).
- Weak Dirichlet problem, `W^{1,2}_0` Dirichlet-Laplacian spectral theorem, and unit-ball Green's kernels from `TauCeti` (`TauCeti.W1p`, `TauCeti.W1p0`, `TauCeti.PDE.IsWeakSolutionDirichlet`, `TauCeti.PDE.dirichletSolutionOperator`, `TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone`, `TauCeti.planarGreenKernel`, `TauCeti.ballGreenKernel`).
- Pair partitions (`Finpartition.IsPairing`) and double-factorial perfect matching enumeration (`TauCeti.card_perfectMatching`) from `TauCeti`.
- Unit-ball Green's kernel `L²` operator and test-function approximation helpers from `PaperLib` (`PaperLib.Analysis.PDE.DirichletGreen`).

## Build & Verification

Run from repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_12818
lake exe axioms --module Papers.arxiv_2504_12818
```

## Formalization Notes

All findings below refer strictly to the compiled source `34_eng.tex` of Aleksandr V. Ivanov, *An etude on a renormalization* (`arXiv:2504.12818v1`, DOI `10.1142/S0219025725500092`). Each item records a local statement or typographical discrepancy together with a formal counterexample and sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma 4 (Section 2, `34_eng.tex:319,358`): `Z(1, β) = 1` vs `Z(0, β) = 1`

- **Source statement**: Lemma 4 (`34_eng.tex:319`) states that for `\beta \in \mathcal{B}_2 \setminus \mathcal{B}_1`, `Z(\lambda, \beta) = 0` for all `\lambda > 0`, and immediately adds "At the same time `Z(1, \beta) = 1`" (repeated in the proof at `34_eng.tex:358`).
- **Discrepancy**: At `\lambda = 1 > 0`, the first sentence gives `Z(1, \beta) = 0 \neq 1`; substituting the zero coupling `\lambda = 0` into eq. (10) (Definition 8) yields `Z_n(0, \beta) = 1` and `Z(0, \beta) = 1`.
- **Formal witness & repair**:
  - Disproof: `Papers.arxiv_2504_12818.zLim_one_ne_one`, `Papers.arxiv_2504_12818.lemma_4_inconsistent`, and concrete witness `Papers.arxiv_2504_12818.lemma_4_harmonic_witness` on `harmonicSpectrum ∈ B_2 \ B_1`.
  - Repair: `Papers.arxiv_2504_12818.zFin_zero_lam` and `Papers.arxiv_2504_12818.zLim_zero_lam` (`Z(0, \beta) = 1`).

### 2. Theorem 2 (Section 2, `34_eng.tex:377,379,381-382`): coupling factor `λ` and prefactor `(4 π λ)^{-1/2}`

- **Source statement**: In the theorem text (`34_eng.tex:377,379`), eq. (13) defines `N(\Lambda) = e^{-(r(\Lambda)+\theta)^2/4} \prod_{j=1}^{+\infty} \sqrt{\beta(\Lambda)/\beta_{\mathrm{r}}(\Lambda)}` and `34_eng.tex:379` writes `\beta_{\mathrm{r}}(\Lambda) = \{\beta_j(\Lambda) - r(\Lambda) - \theta\}_{j=1}^{+\infty}`; eq. (14) (`34_eng.tex:381-382`) states `Z(\lambda, \beta, \theta) = (\pi \lambda)^{-1/2} \int_{\mathbb{R}} \mathrm{d}s\, e^{-s^2/(4\lambda)} f(s) \cos(s\theta/2 + g_{\mathrm{r}}(s)/2)`.
- **Discrepancy**: Comparing with the paper's own proof (`34_eng.tex:405-410`), completing the square in `S_0[a, \beta(\Lambda)] + \lambda (S_1[a] - r(\Lambda)/2 - \theta/2)^2` requires `\lambda` in both places: `\beta_{\mathrm{r},j}(\Lambda) = \beta_j(\Lambda) - \lambda(r(\Lambda) + \theta)` and `N(\Lambda) = \exp(-\lambda(r(\Lambda) + \theta)^2 / 4) \prod_j (\beta_j(\Lambda) / \beta_{\mathrm{r},j}(\Lambda))^{1/2}`. Moreover, the integral transform `\mathrm{T}` carries the Gaussian normalization `(4 \pi \lambda)^{-1/2}` (`34_eng.tex:388,400,419`) and `f(s) \exp(-i(s\theta + g_{\mathrm{r}}(s))/2)` has real part `f(s) \cos(s\theta/2 + g_{\mathrm{r}}(s)/2)` with no factor of `2` absorbed from the prefactor, so the true prefactor in eq. (14) is `(4 \pi \lambda)^{-1/2}` (not `(\pi \lambda)^{-1/2}`).
- **Formal witness & repair**:
  - Counterexamples: `Papers.arxiv_2504_12818.betaRenorm_ne_unscaled`, `Papers.arxiv_2504_12818.renormMult_ne_unscaled`, `Papers.arxiv_2504_12818.zRenorm_ne_uncorrected_prefactor`, and concrete witness `Papers.arxiv_2504_12818.theorem_2_harmonic_witness`.
  - Repair: `Papers.arxiv_2504_12818.betaRenorm`, `Papers.arxiv_2504_12818.renormMult`, `Papers.arxiv_2504_12818.zFinC_betaRenorm_mul_renormMultFin_eq`, `Papers.arxiv_2504_12818.zLimC_betaRenorm_mul_renormMult_eq`, and `Papers.arxiv_2504_12818.tendsto_zRenormPre`.

### 3. Example 2 (`34_eng.tex:246`) & Definition 7 (`34_eng.tex:261`): continuity of `ρ` and `s ≠ 0` guard

- **Source statement**: Definition 5 (`34_eng.tex:237`) requires `\rho \in C(\mathbb{R}_+, [0, 1])` with `\rho(0) = 1`; Example 2 (`34_eng.tex:246`) suggests the indicator function `\chi_{[0, a]}` for `a > 0`. In Definition 7 (`34_eng.tex:261`), the real shift functions `h_i(\Lambda, s, \beta)` are required to "diverge when removing the regularization for all fixed values of `s` and should tend to zero at `s \to 0` for each fixed value of `\Lambda`".
- **Discrepancy**: For any `a \ge 0`, `\chi_{[0, a]}` is discontinuous at `a` on `[0, \infty)`. For `h(\Lambda, \cdot)` continuous at `0`, `h(\Lambda, s) \to 0` as `s \to 0` forces `h(\Lambda, 0) = 0`, so nonzero divergence as `\Lambda \to +\infty` holds only for `s \neq 0`.
- **Formal witness & repair**:
  - Counterexamples: `Papers.arxiv_2504_12818.indicator_Icc_not_continuousOn`, `Papers.arxiv_2504_12818.example_2_indicator_not_regularizing`, and `Papers.arxiv_2504_12818.def_7_shift_at_zero_contradiction`.
  - Repair: `Papers.arxiv_2504_12818.canonicalRegularizingData` uses the positive continuous cutoff `\rho(x) = (1 + x^2)^{-1}` (`Papers.arxiv_2504_12818.example_2_canonical_harmonic_nonempty`), and `Papers.arxiv_2504_12818.IsAdmissibleRenormShift` imposes divergence for fixed `s \neq 0`.

### 4. Example 1 (`34_eng.tex:140-141`): missing closing cyclic factor `G(x_k, x_1)`

- **Source statement**: Example 1 writes `b_k(\beta) = \int_{\mathbf{B}} \mathrm{d}^n x_1 \cdots \int_{\mathbf{B}} \mathrm{d}^n x_k\, G(x_1, x_2) \cdots G(x_{k-1}, x_k)` (`34_eng.tex:140-141`).
- **Discrepancy**: Because the Dirichlet eigenfunctions `\{\phi_j\}` are `L^2(\mathbf{B})`-orthonormal rather than integrating to `1` over `\mathbf{B}`, the unclosed product omits the closing factor `G(x_k, x_1)` needed for `\mathrm{Tr}(G^k) = b_k(\beta)`. For the actual Dirichlet Green's kernel `G` of `-\Delta` on the unit ball `\mathbf{B} \subset \mathbb{R}^n` (`n \ge 2`), `G(x, y) > 0` on `\mathrm{int}(\mathbf{B}) \times \mathrm{int}(\mathbf{B}) \setminus \Delta`, so the unclosed double integral is strictly positive rather than zero; specifically, on `\mathbf{B}^3` (`n = 3, k = 2`), solving `-\Delta w = 1` (`w(x) = (1 - |x|^2)/6`) yields `\int_{\mathbf{B}^3} \int_{\mathbf{B}^3} G(x, y) = 4\pi / 45 > 7 / 36 \ge b_2(\beta)`.
- **Formal witness & repair**:
  - Counterexample: `Papers.arxiv_2504_12818.unitBall_unclosed_green_integral_pos` establishes `0 < \int_{\mathbf{B}^n} \int_{\mathbf{B}^n} G(x, y)` for all `n \ge 2`; `Papers.arxiv_2504_12818.example_1_B3_unclosed_integral` computes `\int_{\mathbf{B}^3} \int_{\mathbf{B}^3} G(x, y) = 4\pi / 45`; `Papers.arxiv_2504_12818.example_1_B3_bSum_two_le` bounds `b_2(\beta) \le 7 / 36`; and `Papers.arxiv_2504_12818.example_1_unclosed_counterexample` refutes equality on `\mathbf{B}^3`.
  - Repair: `Papers.arxiv_2504_12818.unitBall_cyclic_trace_eq_bSum` and `Papers.arxiv_2504_12818.example_1_cyclic_trace_repair` prove `\int_{\mathbf{B}^k} \prod_{m=0}^{k-1} G(x_m, x_{m+1 \bmod k}) = b_k(\beta)` for `n \in \{2, 3\}` and all `k \ge 2`.

### 5. Remark 2 (`34_eng.tex:120-122`): sign of `Im(s)` in spectral shift

- **Source statement**: Remark 2 (`34_eng.tex:121`) states that for `s \in \mathbb{C}` with `\mathrm{Im}(s) > -\mu(\beta)`, reducing to `\mathrm{Im}(s) = 0` corresponds to redefining `\tilde{\beta}_j = \beta_j - \mathrm{Im}(s)`.
- **Discrepancy**: Writing `s = \mathrm{Re}(s) + i\,\mathrm{Im}(s)`, the integrand in eq. (1) (Definition 3) is `\exp(-\beta_j a_j^2 + i s a_j^2) = \exp(-(\beta_j + \mathrm{Im}(s)) a_j^2 + i\,\mathrm{Re}(s) a_j^2)`. Thus `\mathrm{Im}(s) > -\mu(\beta)` makes `\tilde{\beta}_j = \beta_j + \mathrm{Im}(s) > 0` (whereas `\beta_j - \mathrm{Im}(s)` can be negative when `\mathrm{Im}(s) \ge \mu(\beta)`).
- **Formal witness & repair**:
  - Counterexample: `Papers.arxiv_2504_12818.remark_2_sign_counterexample` (`\beta = \text{harmonicSpectrum}`, `s = 2i`).
  - Repair: `Papers.arxiv_2504_12818.phiFinC_shift_im` proves `\Phi_n(s, \beta) = \bigl(\prod_{j=0}^{n-1} \sqrt{\beta_j / (\beta_j + \mathrm{Im}(s))}\bigr) \Phi_n(\mathrm{Re}(s), \beta + \mathrm{Im}(s))` for all `s \in \mathbb{C}` with `\mathrm{Im}(s) > -\mu(\beta)`.

### 6. Minor typographical variable slips

- Example 3 (`34_eng.tex:446`): the quadratic exponent reads `\frac{1}{4}\sum_{j=1}^n c_j^2 / b_j` instead of `\beta_j` (formalized with `\beta_j` in `Papers.arxiv_2504_12818.integral_exp_linear_gaussian` and `integral_actionNormSq_pow_eq_laplacian_exp`).
- Remark 12 (`34_eng.tex:612`): the uniform-shift remark writes `a_j = \alpha \in \mathbb{R}` instead of `\alpha_j = \alpha \in \mathbb{R}` (formalized in `Papers.arxiv_2504_12818.actionQuad_add_const_seqProj` and `actionQuad_add_const_tsum`).
- Remark 3 (`34_eng.tex:249`): notes `r(\Lambda) = 0` on `\mathcal{B}_1` (formalized asymptotically as `\sum_j \beta_j(\Lambda)^{-1} \to b_1(\beta)` as `\Lambda \to +\infty` in `Papers.arxiv_2504_12818.tendsto_tsum_invRegBeta_of_inBClass1`).
