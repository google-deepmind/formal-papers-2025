# Formalization of `arXiv:2509.24470v1` — *A Source Identification Problem for the Bi-Parabolic Equation Containing a Poly-harmonic Operator*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical notes found while formalizing `DDT-source_bulletin-Duy-04-09-20h30.tex` (*A Source Identification Problem for the Bi-Parabolic Equation Containing a Poly-harmonic Operator*, Dang Duc Trong, Bui Thanh Duy, and Nguyen Dang Minh, `arXiv:2509.24470v1`).

---

### 1. Strict vs. non-strict outer sublevel inequality in Lemma 5.2(a) (Section 5, lines 781, 796, 814)

1. **Source location**: `DDT-source_bulletin-Duy-04-09-20h30.tex` (`arXiv:2509.24470v1`), Section 5, Lemma 5.2(a), definition line 781, statement line 796, and proof line 814.
2. **Discrepancy explanation**: Line 781 defines the outer frequency sublevel set using a non-strict inequality,
   $$C_\psi(\rho) = \{\mathbf{z} \in \mathbb{R}^d : |H_\psi(|\mathbf{z}|^{2\sigma})| \le \rho,\; |\mathbf{z}|^{2\sigma} > h_0\},$$
   while the lemma statement on line 796 writes a strict radial lower bound
   $$C_\psi(\rho) \subset \{\mathbf{z} \in \mathbb{R}^d : |\mathbf{z}| > C_1 \rho^{-\frac{1}{2\sigma(2-\theta)}}\}.$$
   In the proof, line 812 writes $H_\psi(|\mathbf{z}|^{2\sigma}) < \rho$ even though membership in $C_\psi(\rho)$ only gives $|H_\psi(|\mathbf{z}|^{2\sigma})| \le \rho$, and line 814 concludes with the non-strict bound $|\mathbf{z}| \ge C_1 \rho^{-\frac{1}{2\sigma(2-\theta)}}$. When both the defining lower kernel bound $\frac{1}{2}\nu^{\theta-2}|p_T \Gamma(2-\theta)| \le |H_\psi(\nu)|$ and the level condition $|H_\psi(\nu)| \le \rho$ attain equality at some $\nu_1 > h_0$, one has $|\mathbf{z}| = C_1 \rho^{-\frac{1}{2\sigma(2-\theta)}}$ for $|\mathbf{z}|^{2\sigma} = \nu_1$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2509.24470/SublevelOuter.lean`):
   - `Papers.arxiv_2509_24470.exists_counterexample_outerSublevelSet_strict_gt` constructs an explicit smooth/integrable profile $\psi(s) = 1 - c_* \mathbf{1}_{(31/32,\, 63/64)}(s)$ on $(0, 1)$ with $d = 1$, $T = 1$, $\sigma = 1$, $\theta = 0$, $p_T = 1$, $P = 5$, and $h_0 = 2$ satisfying every integrability, positive-measure support, endpoint limit, uniform boundedness, and two-sided kernel hypothesis of Lemma 5.2 while exhibiting a frequency $z \in C_\psi(\rho)$ that attains equality $\|z\| = C_1 \rho^{-1/4}$.
4. **Amended statements** (`Papers/arxiv-2509.24470/SublevelOuter.lean`):
   - `Papers.arxiv_2509_24470.outerSublevelSet_subset` proves the sharp non-strict inclusion $C_\psi(\rho) \subseteq \{z : C_1 \rho^{-\frac{1}{2\sigma(2-\theta)}} \le \|z\|\}$.
   - `Papers.arxiv_2509_24470.outerCutoffConst_mul_rpow_lt_norm` proves the strict inequality $C_1 \rho^{-\frac{1}{2\sigma(2-\theta)}} < \|z\|$ under the strict level condition $|H_\psi(\|z\|^{2\sigma})| < \rho$ (which holds in Section 5's application $C_{\widetilde{\psi}}(\alpha) \subseteq C_\psi(\alpha + \varepsilon T)$ whenever $\varepsilon T > 0$).

---

### 2. Omitted $2\sigma$ factor in Theorem 5.1's convergence-rate exponent (Section 5, lines 747, 880–890, 938)

1. **Source location**: `DDT-source_bulletin-Duy-04-09-20h30.tex` (`arXiv:2509.24470v1`), Remark 5.1(ii) (line 747) vs. Theorem 5.1 (lines 880–890) and proof (line 938, also lines 940, 950–951, 956, 959, 961).
2. **Discrepancy explanation**: In Remark 5.1(ii) (line 747), the authors correctly note that Lemma 5.1 yields the high-frequency upper bound ($|\mathbf{z}|^a |H_\psi(|\mathbf{z}|^{2\sigma})| \le 2\lambda_0$) with exponent
   $$a = 2\sigma(2 - \theta).$$
   Substituting this value of $a$ into the $I_3$ estimate in Theorem 4.1 (line 726) gives $I_3 \le C \varepsilon^2 \alpha^{-2(1 + s / (2\sigma(2-\theta)))}$, and balancing with $(\alpha + \varepsilon T)^{2b}$ yields
   $$\alpha(\varepsilon) = \varepsilon^{\frac{1}{1 + \frac{s}{2\sigma(2 - \theta)} + b}}, \qquad \|f - f_{\alpha(\varepsilon), \widetilde{\psi}, \widetilde{h}}\|_{H^s(\mathbb{R}^d)}^2 \le C \varepsilon^{\frac{2b}{1 + \frac{s}{2\sigma(2 - \theta)} + b}}.$$
   However, line 938 writes $a = 2 - \theta$ instead of $a = 2\sigma(2 - \theta)$, omitting the factor $2\sigma$ in the denominator of $s / (2\sigma(2 - \theta))$ in lines 883, 886, and 940–961.
   - When $\sigma \ge \frac{1}{2}$ or $s = 0$ (including the standard bi-Laplacian $\sigma = 1$), $\frac{s}{2\sigma(2-\theta)} \le \frac{s}{2-\theta}$, so the literal formula in lines 883 and 886 still yields a valid upper bound (albeit with a slower rate for $\sigma > \frac{1}{2}, s > 0$).
   - When $0 < \sigma < \frac{1}{2}$ (within the standing regime $0 < \sigma \le 1$ of Section 1, line 96) and $0 < s \le \gamma$, the literal choice $\alpha_{\mathrm{paper}}(\varepsilon) = \varepsilon^{\frac{1}{1 + \frac{s}{2-\theta} + b}}$ decays too slowly to match the $H^s$ stability exponent, and the claimed bound fails on admissible data.
3. **Compiling Lean counterexample** (`Papers/arxiv-2509.24470/ConvergenceRate.lean`):
   - `Papers.arxiv_2509_24470.exists_counterexample_paper_rate` constructs admissible data at $d = 1$, $\sigma = \frac{1}{4} \in (0, 1]$, $T = 1$, $\psi \equiv 1$ ($\theta = 0$, $p_T = 1$, $P = 1$), $p = \frac{3}{2}$ ($q = 3$), $\gamma = 3$, $s = 2 \in [0, \gamma]$, nonzero compactly supported smooth source $f \in L^{3/2}(\mathbb{R}) \cap H^3(\mathbb{R})$, unperturbed $\widetilde{\psi}_\varepsilon = \psi$, and frequency-shell perturbation $\widetilde{h}_\varepsilon = h - \delta h_\varepsilon$ with $\|\delta h_\varepsilon\|_{L^2} \le \varepsilon$, proving that for every $\beta > 0$ satisfying Lemma 5.2(b) (in particular $\beta = 1$, giving $b = \frac{1}{6}$ and $\alpha_{\mathrm{paper}}(\varepsilon) = \varepsilon^{6/13}$), the $H^2(\mathbb{R})$ error grows at least like $c\,\varepsilon^2 \alpha_{\mathrm{paper}}(\varepsilon)^{-6} = c\,\varepsilon^{-10/13} \to +\infty$ as $\varepsilon \to 0^+$ and cannot satisfy $\le C \varepsilon^{2b / (1 + s/(2-\theta) + b)}$.
4. **Amended theorems & valid $\sigma \ge \frac{1}{2}$ specialization** (`Papers/arxiv-2509.24470/ConvergenceRate.lean`):
   - `Papers.arxiv_2509_24470.exists_rate_under_endpoint_asymptotics` (and `exists_rate_of_sublevel_bounds`) proves the sharp $H^s(\mathbb{R}^d)$ rate for all $\sigma > 0$ and $s \in [0, \gamma]$ with `rateAlpha` using $a = 2\sigma(2-\theta)$.
   - `Papers.arxiv_2509_24470.exists_paper_rate_under_endpoint_asymptotics` (and `exists_paper_rate_of_sublevel_bounds`) confirms the literal `paperRateAlpha` rate under the extra condition $\frac{1}{2} \le \sigma \lor s = 0$.

---

### 3. Minor Domain & Typographical Notes (Non-Blocking; Corrected in Statement Translation)

- **Temporal domain typo in Theorem 3.1 (line 483)**: Line 483 writes $\vartheta_n, \vartheta \in L^1(\mathbb{R}^d)$ alongside $\vartheta_n, \vartheta \not\equiv 0$ in $L^1(0, T)$, whereas lines 474–475 and 488 specify $\vartheta_n, \vartheta \in L^1(0, T)$. The formalization (`TruncatedOperator.lean`, `tendsto_truncRegOp`) uses the intended temporal space $L^1(0, T)$, and does not require $\vartheta_n, \vartheta \not\equiv 0$ for joint continuity of $R_{\alpha, \vartheta}$ at fixed $\alpha > 0$.
- **Exponent typo in Theorem 4.1 proof (line 656)**: Line 656 writes $\varepsilon / [\alpha(\varepsilon)]^{1 + s/a}$ with an unbound $a$ before $a$ is introduced in Step 3 (line 700); the Theorem 4.1 statement (line 549) uses $1 + s/(2\sigma)$, matching $a = 2\sigma$ on line 711. Both the general-$a$ theorem (`tendsto_sobolevNorm_sub_truncRegOp_zero_of_rpow_bound`) and the unconditional $a = 2\sigma$ theorem (`tendsto_sobolevNorm_sub_truncRegOp_zero`) are formalized in `QualitativeConvergence.lean`.
- **Cross-reference label & typo in Theorem 5.1 / Lemma 5.2(b)**: Line 863 of Theorem 5.1 cites "Lemma 5.2(c)" for $\beta > 0$ (which is part (b) of Lemma 5.2), line 849 writes $2 m_s$ in the denominator of $\beta$ for $2 p_k$, and line 840 writes $m_d[B_\psi(R)]$ for $m_d[B_\psi(\rho)]$ using Euclidean balls of radius $\nu_k \pm \delta_k$ in place of $\nu_k^{1/(2\sigma)}$. `ZeroSetEstimates.lean` proves Lemma 5.2(b) in full generality for all $d \ge 1$ and $\sigma > 0$ via spherical shell volumes in $\mathbb{R}^d$.
- **Grid summation typo in Section 6 (lines 1010, 1017–1019)**: Equations for $E_{\mathrm{abs}}$ and $E_{\mathrm{rel}}$ write summation index $i = 1 \dots L$ (and $i = 1 \dots n$ in the denominator of $E_{\mathrm{rel}}$) while indexing $x_j$ inside the summand. `Benchmarks.lean` writes the discrete quadrature sums uniformly over `j : Fin L`.

## Source & Attribution

- **Title**: *A Source Identification Problem for the Bi-Parabolic Equation Containing a Poly-harmonic Operator*
- **Author(s)**: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang Minh
- **Copyright**: Copyright © 2025 Dang Duc Trong, Bui Thanh Duy, Nguyen Dang Minh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24470 (`arXiv:2509.24470v1`); DOI: https://doi.org/10.1016/j.bulsci.2025.103736; Bulletin des Sciences Mathématiques
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

- **Root module**: `Papers/arxiv-2509.24470.lean` (`Papers.arxiv_2509_24470`, all declarations inside `namespace Papers.arxiv_2509_24470`).
- **Source file**: `DDT-source_bulletin-Duy-04-09-20h30.tex` (`arXiv:2509.24470v1`, compiled lines 1–1045).
- **Axioms**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.
- **Canonical carriers**: Built directly over `EuclideanSpace ℝ (Fin d)`, `Lp ℂ 2 volume` and `Lp ℂ ∞ volume`, `MeasureTheory.Lp.fourierTransformₗᵢ`, `MeasureTheory.Measure.dilateLp`, `TemperedDistribution.MemSobolev`, `BesselPotentialSpace` (`H^{s}(E, F)`), and `Real.Gamma` from `Mathlib` and `TauCeti`.
- **Scope**: Formalizes all mathematical definitions, PDE reductions, theorems, lemmas, and remarks in Sections 1–5 (with the Section 5 statement discrepancies repaired and accompanied by compiling counterexamples documented in `## Formalization Notes`), together with the analytical 1D Gaussian source benchmark, space-time Duhamel solution, uniform grid, noisy sampling model, discrete quadrature $L^2$ error definitions, and intended-domain sign-changing zero-crossing instantiation ($\mathcal{Z}_\psi \neq \emptyset$) in Section 6. The floating-point DFT experiments, plotted curves (Figures 1 and 2), and experimental summary table of Section 6 (lines 971–1006, 1022–1035) are empirical numerical illustrations rather than mathematical theorems and are outside formal proof scope.

## Source-to-Lean Correspondence

| Paper Item (`DDT-source_bulletin-Duy-04-09-20h30.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, unitary Fourier transform & $H^s(\mathbb{R}^d)$ (lines 144–157); Sec. 5 Hausdorff–Young (lines 910–916) | `FourierMultiplier.lean`, `FourierSobolev.lean` | `unitaryFourier`, `unitaryFourierInv`, `freqMultiplierLpCLM`, `eLpNorm_unitaryFourier_le`, `lpNorm_unitaryFourier_le_of_mem_Ioo`, `esobolevNorm`, `MemSobolevHs`, `sobolevNorm`, `SobolevHs`, `memSobolevHs_iff_memSobolev`, `memSobolevHs_iff_exists_besselPotentialSpace` |
| Sec. 1–2, $\mathfrak{A} = (-\Delta)^\sigma$ on dense domain $D(\mathfrak{A})$ (lines 86, 96, 162) | `PolyharmonicOp.lean` | `fracLaplacianDom`, `mem_fracLaplacianDom_iff_memSobolevHs`, `dense_fracLaplacianDom`, `fracLaplacian`, `inner_fracLaplacian`, `toTemperedDistribution_fracLaplacian_one` |
| Sec. 1–2, kernel $H_\psi(\nu)$, $N_\psi$, moment injectivity, countable zeros (lines 108–113, 217–279) | `KernelAnalytic.lean` | `supportTimeSet`, `l1DistOnIoo`, `biParabolicKernel`, `biParabolicKernelComplex`, `hasFPowerSeriesOnBall_biParabolicKernelComplex`, `analyticOnNhd_biParabolicKernel`, `measure_supportTimeSet_eq_zero_of_forall_biParabolicKernel_eq_zero`, `countable_biParabolicKernel_zero_set` |
| Sec. 2–4, decay, $\pm\alpha$ level sets, kernel Lipschitz & upper bounds (lines 300–318, 521–525, 637–648, 700–711); Sec. 5 Lemma 5.1 & Remark 5.1 (lines 738–768) | `KernelAsymptotics.lean` | `tendsto_biParabolicKernel_atTop_zero`, `countable_abs_biParabolicKernel_eq_set`, `abs_biParabolicKernel_sub_le`, `mul_abs_biParabolicKernel_le`, `tendsto_rpow_mul_biParabolicKernel_atTop`, `exists_two_sided_biParabolicKernel_bound`, `modelPsi`, `integrableOn_modelPsi`, `measure_supportTimeSet_modelPsi_pos`, `exists_rpow_mul_abs_biParabolicKernel_le` |
| Sec. 3, $\omega_\psi(\alpha)$, $R_{\alpha,\widetilde{\psi}}$, Theorem 3.1 (lines 458–532); Sec. 4 $I_3$ stability in Theorem 4.1 (lines 700–727) | `TruncatedOperator.lean` | `truncFreqSet`, `truncRegOp`, `unitaryFourier_truncRegOp`, `norm_truncRegOp_le`, `tendsto_truncRegOp`, `memSobolevHs_truncRegOp`, `sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound`, `sobolevNorm_truncRegOp_sub_sq_le` |
| Sec. 2, $\mathbf{K}_\psi$, $\mathcal{Z}_\psi$, $\pi_\psi(\beta)$ (lines 170–279); Sec. 4 error decomposition in Theorem 4.1 (lines 594–670) | `ErrorDecomposition.lean` | `freqZeroSet`, `volume_freqZeroSet_eq_zero`, `ae_biParabolicKernel_ne_zero`, `freqSublevelSet`, `forwardOp`, `unitaryFourier_forwardOp`, `sobolevNorm_sub_truncRegOp_exact_sq_eq`, `sobolevNorm_sub_truncRegOp_sq_le_three_terms` |
| Sec. 1–2, bi-parabolic PDE, Fourier reduction, Hadamard instability & Theorem 2.1 (lines 80–96, 160–430) | `IllPosedness.lean` | `fracBiLaplacianDom`, `fracBiLaplacian`, `duhamelCurve`, `IsBiParabolicSolution`, `forwardOp_eq_of_isBiParabolicSolution`, `isBiParabolicSolution_duhamelCurve`, `IsHadamardUnstable`, `exactSourceFreq`, `exists_forwardOp_eq_iff`, `ae_unitaryFourier_eq_div_of_isBiParabolicSolution`, `forwardOp_injective`, `volume_freqSublevelSet_pos`, `injective_and_isHadamardUnstable_forwardOp` |
| Sec. 4, Theorem 4.1 & Remark 4.1 (lines 538–729) | `QualitativeConvergence.lean` | `tendsto_setIntegral_freqSublevelSet_zero`, `tendsto_setIntegral_noisy_freqSublevelSet_zero`, `tendsto_sobolevNorm_sub_truncRegOp_zero_of_rpow_bound`, `tendsto_sobolevNorm_sub_truncRegOp_zero`, `tendsto_truncRegOp_sobolevHs`, `tendsto_norm_sub_truncRegOp_zero`, `isTheta_add_mul_self`, `isTheta_sub_mul_self`, `exists_admissible_truncRegOp_convergence` |
| Sec. 5, sublevel sets $B_\psi(\rho), C_\psi(\rho)$, Lemma 5.2(a)–(b), perturbation inclusions (lines 770–856, 918–929) | `SublevelOuter.lean`, `ZeroSetEstimates.lean` | `innerSublevelSet`, `outerSublevelSet`, `outerCutoffConst`, `innerSublevelSet_subset_of_l1DistOnIoo_le`, `outerSublevelSet_subset_of_l1DistOnIoo_le`, `outerSublevelSet_subset`, `exists_counterexample_outerSublevelSet_strict_gt`, `exists_volume_innerSublevelSet_le` |
| Sec. 5, Theorem 5.1 (lines 858–962) | `ConvergenceRate.lean` | `rateExponent`, `rateAlpha`, `paperRateAlpha`, `setIntegral_innerSublevelSet_le`, `setIntegral_outerSublevelSet_le`, `exists_rate_of_sublevel_bounds`, `exists_rate_under_endpoint_asymptotics`, `exists_paper_rate_under_endpoint_asymptotics`, `exists_counterexample_paper_rate` |
| Sec. 6, analytical Gaussian benchmark, discrete grid/errors (lines 964–971, 1008–1021), and sign-changing zero-crossing witness (`𝒵_ψ ≠ ∅`, Sec. 1 lines 135–138) | `Benchmarks.lean` | `benchmarkSource`, `benchmarkTrajectoryFun`, `benchmarkFinalData`, `coeFn_duhamelCurve_benchmarkSource`, `forwardOp_benchmarkSource`, `isBiParabolicSolution_benchmark`, `gridStep`, `uniformGridPoint`, `noisyGridSample`, `discreteAbsL2Error`, `discreteRelL2Error`, `discreteRelL2Error_eq_sqrt_div_sqrt`, `signChangingPsi`, `nonempty_freqZeroSet_signChangingPsi`, `joint_signChanging_benchmark_convergence` |

## Module Map

| Module | Lines | Description |
|:--- | ---: |:--- |
| `Papers/arxiv-2509.24470.lean` | — | Root module exporting the full formalization |
| `Papers/arxiv-2509.24470/FourierMultiplier.lean` | 612 | Unitary Fourier transform, `L²` Fourier multipliers, Hausdorff–Young inequality |
| `Papers/arxiv-2509.24470/FourierSobolev.lean` | 683 | Fractional Sobolev spaces `H^s(ℝ^d)` and bridges to `MemSobolev` / `BesselPotentialSpace` |
| `Papers/arxiv-2509.24470/PolyharmonicOp.lean` | 346 | Poly-harmonic operator `(-Δ)^σ`, dense domain, and distributional `-Δ` bridge |
| `Papers/arxiv-2509.24470/KernelAnalytic.lean` | 777 | Time support, `L¹(0, T)` distance, entire analyticity, moment injectivity |
| `Papers/arxiv-2509.24470/KernelAsymptotics.lean` | 615 | Decay at infinity, Lipschitz bounds, Gamma asymptotics, `modelPsi` |
| `Papers/arxiv-2509.24470/SublevelOuter.lean` | 771 | Inner/outer sublevel sets, perturbation inclusions, Lemma 5.2(a) repair & counterexample |
| `Papers/arxiv-2509.24470/ZeroSetEstimates.lean` | 355 | Analytic zero factorization and inner sublevel measure estimate Lemma 5.2(b) |
| `Papers/arxiv-2509.24470/TruncatedOperator.lean` | 530 | Truncated regularization `R_{α,ϑ}`, joint continuity, and `I₃` stability |
| `Papers/arxiv-2509.24470/ErrorDecomposition.lean` | 462 | Forward operator `𝐊_ψ`, zero/sublevel sets, three-term `H^s` error split |
| `Papers/arxiv-2509.24470/IllPosedness.lean` | 778 | Iterated `𝔄²`, Duhamel trajectory, PDE equivalence, Hadamard ill-posedness |
| `Papers/arxiv-2509.24470/QualitativeConvergence.lean` | 498 | Qualitative `H^s` and `L²` convergence and small-parameter remarks |
| `Papers/arxiv-2509.24470/ConvergenceRate.lean` | 727 | Quantitative convergence rate repair, `1 / 2 ≤ σ` corollary, `σ < 1 / 2` counterexample |
| `Papers/arxiv-2509.24470/Benchmarks.lean` | 825 | Section 6 analytical Gaussian benchmark, discrete quadrature errors, `𝒵_ψ ≠ ∅` witness |
