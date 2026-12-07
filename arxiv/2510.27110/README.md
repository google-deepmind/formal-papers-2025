# Unlimited Sampling of Multiband Signals: Single-Channel Acquisition and Recovery

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gal Shtendel and Ayush Bhandari**, *"Unlimited Sampling of Multiband Signals: Single-Channel Acquisition and Recovery"*, `arXiv:2510.27110v1` (*IEEE Signal Processing Letters*, 2025).

## Formalization Notes

The notes below record a typographical discrepancy in the printed filter-order denominator of Theorem 1 (Equation (14)) in `arXiv:2510.27110v1`, together with its formal Lean counterexample in `Papers/arxiv-2510.27110/Examples.lean` and the repaired and sub-regime theorem statements proved in `Papers/arxiv-2510.27110/Recovery.lean`.

### 1. Theorem 1, Equation (14) (`camera_ready.tex`, lines 228–254, `\label{th:1}`, `\label{eq:th_rate}`)

#### Source Statement and Proof Step

In Theorem 1 (`arXiv:2510.27110v1`, `camera_ready.tex`, lines 233–237, Eq. (14)), the sampling period $T_{\mathsf{S}}$ and filter order $N$ are constrained by
$$T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}, \qquad N \ge \left\lceil \frac{\log(\lambda) - \log(P \beta)}{\log\bigl(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e\bigr)} \right\rceil.$$
In Step 2 of the proof of Theorem 1 (`camera_ready.tex`, lines 250–254, Eq. (15)), the authors apply Lemma 1 (Eq. (7)) to deduce
$$\|\Psi^N \ast x\|_\infty \le P \bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)^N \|\varphi\|_\infty \le \lambda.$$

#### Discrepancy Analysis

In Lemma 1 (Eq. (7)) and Eq. (15), the factor $P$ stands outside the $N$-th power $\bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)^N$ and is already accounted for by the numerator term $-\log(P \beta)$ when taking logarithms of $P \bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)^N \beta \le \lambda$:
$$N \log\bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr) \le \log(\lambda) - \log(P \beta).$$
For $T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$, the base $T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e$ lies in $(0, 1)$, so $\log\bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr) < 0$, and dividing by this negative logarithm yields the threshold
$$N \ge \left\lceil \frac{\log(\lambda) - \log(P \beta)}{\log\bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)} \right\rceil.$$

In the printed display (14), an extra factor of $P$ appears inside the logarithm in the denominator, $\log\bigl(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e\bigr)$. Whenever $P \ge 2$ and
$$\frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e} < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$$
(which satisfies the sampling-rate hypothesis $T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$ of Eq. (14)), one has $T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e > 1$ and hence $\log\bigl(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e\bigr) > 0$. Because $\lambda < P \beta$ implies $\log(\lambda) - \log(P \beta) < 0$, the printed fraction is negative, so $N = 1$ satisfies the printed lower bound while $P \bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)^N M > \lambda$ violates Eq. (15), the actual filtered-signal norm exceeds $\lambda$, and the unfolding decoder fails to recover the signal.

#### Lean Counterexample and Amended Theorems

- **Counterexample (`Papers.arxiv_2510_27110.errata_theorem1_eq14_printed_denominator_counterexample` in `Papers/arxiv-2510.27110/Examples.lean`)**:
  Constructs a concrete 2-band multiband signal ($P = 2$, $\Omega_{\mathsf{B}} = 1$, carrier frequencies $\omega_0 = 0, \omega_1 = 2$ with $|\omega_0 - \omega_1| = 2 > \Omega_{\mathsf{B}}$) whose baseband components are $\varphi_0(t) = 20000\,\mathrm{sinc}(t - m_0 T_{\mathsf{S}}) \in \mathcal{B}_1$ and $\varphi_1(t) = 0$ with amplitude bound $M = \beta = 20000 \in 2\lambda\mathbb{Z}$, modulo threshold $\lambda = 1$, sampling period $T_{\mathsf{S}} = \frac{3}{8e} < \frac{1}{2^{2-1}\Omega_{\mathsf{B}} e} = \frac{1}{2e}$, filter order $N = 1 > 0$, and first modulo fold index $k_0 > N P + 1 = 3$ ($r[k] = 0$ for all $k < k_0$, $r[k_0] \ne 0$). For these parameters, $T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e = \frac{3}{2} > 1$ (so $\log(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e) > 0$ is strictly nonzero), and the printed ceiling in Eq. (14) evaluates to $0 \le N = 1$, yet:
  1. the Equation (15) bound fails: $P \bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)^1 M = 30000 > 1 = \lambda$;
  2. the actual filtered signal norm violates $\|(\Psi^N \ast x)[k]\| \le \lambda$ at $k = m_0$: $\operatorname{Im}((\Psi^1 \ast x)[m_0]) > 1$, so $\|(\Psi^1 \ast x)[m_0]\| > \lambda$; and
  3. the blind unfolding decoder (`Papers.arxiv_2510_27110.multibandRecoverSeq`) fails to recover the samples of $x$.
- **Amended Theorem 1 over the full sampling-rate regime (`Papers.arxiv_2510_27110.theorem1_multiband_unfolding` in `Papers/arxiv-2510.27110/Recovery.lean`)**:
  Replaces the denominator in Eq. (14) by $\log\bigl(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\bigr)$ matching Lemma 1 and Eq. (15), and proves exact sample recovery $\forall k \in \mathbb{Z}$ by the blind decoder `multibandRecoverSeq` across the full sampling-rate regime $0 < T_{\mathsf{S}} < \frac{1}{2^{P-1} \Omega_{\mathsf{B}} e}$ under the paper's exact amplitude hypothesis $M \le \beta \in 2\lambda\mathbb{Z}$ and fold-onset bound $k_0 > N P + 1$ (using the strict Cauchy–Bernstein bound `lemma1_multiband_filter_bound_lt` for $N \ge 1$).
- **Theorem 1 under the printed denominator in the sub-regime $T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$ (`Papers.arxiv_2510_27110.theorem1_multiband_unfolding_printed_rate` in `Papers/arxiv-2510.27110/Recovery.lean`)**:
  Proves that whenever $0 < T_{\mathsf{S}} < \frac{1}{P 2^{P-1} \Omega_{\mathsf{B}} e}$ (so $\log\bigl(T_{\mathsf{S}} P 2^{P-1} \Omega_{\mathsf{B}} e\bigr) < 0$), the printed lower bound on $N$ in Eq. (14) dominates the amended threshold and guarantees exact sample recovery $\forall k \in \mathbb{Z}$ under exact $M \le \beta \in 2\lambda\mathbb{Z}$ and $k_0 > N P + 1$.
- **Algorithm 1 (`Papers.arxiv_2510_27110.algorithm1_multiband_unfolding` in `Papers/arxiv-2510.27110/Recovery.lean`)**:
  Proves exact recovery by the verbatim Algorithm 1 operator `multibandUnfoldAlg` (starting at $k > 2 N P$) whenever $k_0 \ge 2 N P + 1$.

## Source & Attribution

- **Title**: *Unlimited Sampling of Multiband Signals: Single-Channel Acquisition and Recovery*
- **Author(s)**: Gal Shtendel, Ayush Bhandari
- **Copyright**: Copyright © 2025 Gal Shtendel, Ayush Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27110 (`arXiv:2510.27110v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations, lemmas, theorems, algorithms, and supplementary-material proofs of `arXiv:2510.27110v1` (Section II, Subsections II-A and II-B, and Section V Supplementary Material) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section III reports numerical simulations and hardware experiments and contains no additional mathematical theorems. A minor typographical discrepancy in the printed filter-order denominator of Theorem 1 (Equation (14)) is documented in `## Formalization Notes`, together with a formal counterexample and both the repaired full-regime theorem and the printed-denominator sub-regime theorem.

Baseband signals $\varphi_p \in \mathcal{B}_{\Omega_{\mathsf{B}}}$ are modeled on the canonical Fourier-analytic band-limited carrier `MeasureTheory.IsBandLimited` from `PaperLib.Analysis.Fourier.BandLimited`, and real centered modulo folding reuses `Real.centeredModulo` / `Real.moduloResidue` from `PaperLib.Analysis.Fourier.ModuloSampling`. The external Paley–Wiener–Bernstein finite-difference shrinkage estimate $\|\Delta^N \ast \varphi_p\|_\infty \le (T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N \|\varphi_p\|_\infty$ cited from Bhandari, Krahmer, and Raskar (*IEEE Trans. Signal Process.* 69 (2020), 3827–3839) is proved under standard Lean axioms in `PaperLib.Analysis.Fourier.BandLimitedBernstein` via Phragmén–Lindelöf exponential-type propagation on the half-plane, Cauchy's derivative inequality on disks of radius $N / \Omega_{\mathsf{B}}$, and the mean-value theorem for iterated backward differences. A strict Cauchy–Bernstein refinement for $N \ge 1$ in `Papers/arxiv-2510.27110/FilterBound.lean` establishes strict shrinkage $\|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\| < \lambda$ directly under the paper's exact amplitude bound $M \le \beta \in 2\lambda\mathbb{Z}$.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2510.27110v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2510_27110`) |
|:--- |:--- |:--- |
| Prerequisite: Paley–Wiener Phragmén–Lindelöf, Cauchy–Bernstein derivative bound, and iterated finite-difference shrinkage | `PaperLib/Analysis/Fourier/BandLimitedBernstein.lean` | `Complex.norm_le_mul_exp_of_exp_type`, `Complex.norm_iteratedDeriv_le_of_exp_type`, `MeasureTheory.IsBandLimited.norm_iteratedDeriv_le`, `MeasureTheory.bwdDiff`, `MeasureTheory.IsBandLimited.norm_iteratedBwdDiff_le`, `MeasureTheory.IsBandLimited.norm_sum_choose_sample_le` |
| §II Signal Model (Eq. (1), `\label{eq:MBsig}`) & Uniform Sampling | `Papers/arxiv-2510.27110/Defs.lean` | `multibandSignal`, `IsMultibandBaseband`, `HasDisjointBands`, `HasDisjointBands.injective`, `IsMultibandSignal`, `sampleSeq`, `modulatedBasebandSeq`, `sampleSeq_multibandSignal_eq_sum_modulatedBasebandSeq` |
| §II Problem Formulation & Centered Modulo Decomposition (Eqs. (2)–(3), `\label{eq:fwd}`, `\label{eq:decomp}`) | `Papers/arxiv-2510.27110/Defs.lean` (on `PaperLib/Analysis/Fourier/ModuloSampling.lean`) | `Real.centeredModulo`, `Real.moduloResidue`, `centeredModulo_eq_arg_exp`, `centeredModulo_eq_arg_exp_of_ne_neg`, `centeredModComplex`, `modResidualComplex`, `IsTwoLambdaGaussianInt`, `centeredModComplex_eq_sub_modResidualComplex`, `isTwoLambdaGaussianInt_modResidualComplex`, `centeredModComplex_sub_self_eq_residual_of_norm_lt` |
| §II Finite-Difference Filter $\Delta^N$ & Single-Band Modulated Filter $\psi^N$ (Eqs. (4)–(5), `\label{eq:psi_delta}`) | `Papers/arxiv-2510.27110/Defs.lean` | `filterConv`, `seqConv`, `filterPow`, `filterL1Norm`, `norm_seqConv_le_filterL1Norm_mul`, `deltaFilter`, `seqConv_filterPow_deltaFilter_apply`, `twistFilter`, `singleBandFilter`, `filterPow_singleBandFilter_apply`, `seqConv_filterPow_singleBandFilter` |
| §II-A & §V (Supplementary Material): Multiband Annihilating Filter $\Psi_{\Omega_{\mathsf{C}}}^N$, Elementary Symmetric Polynomials (Eq. (S3), `\label{eq:Psi_elem_a}`), and Composition Vectors $\mathcal{V}(N, k)$ (Eq. (10) / (S5), `\label{eq:Psi_Na}`) | `Papers/arxiv-2510.27110/FilterBound.lean` | `multibandFilter`, `fullMultibandFilter`, `puncturedMultibandFilter`, `freqElemSymm`, `freqElemSymm_eq_esymm`, `freqElemSymm_eq_add_erase`, `multibandFilter_natCast`, `norm_freqElemSymm_le_choose`, `multibandFilter_freqResponse`, `compVectors`, `filterPow_multibandFilter_natCast`, `filterPow_multibandFilter_zero`, `norm_filterPow_multibandFilter_top` |
| §II-A & §V (Supplementary Material): Inductive Demodulation Identity (Eq. (8) / (S2), `\label{eq:Psi_vphi}`, `\label{eq:Psi_vphi_a}`), Vandermonde Identity, Filter $\ell^1$ Bound (Eqs. (9), (11), `\label{eq:normPsiPhi}`, `\label{eq:psiN_mag}`), **Lemma 1** (`\label{lem:1}`, Eq. (7), `\label{eq:psi_bound}`), and Rate Regimes (Eq. (12), `\label{eq:bp}`) | `Papers/arxiv-2510.27110/FilterBound.lean` | `seqConv_multibandFilter_modulatedBasebandSeq`, `seqConv_filterPow_succ_multibandFilter_modulatedBasebandSeq`, `seqConv_filterPow_fullMultibandFilter_modulatedBasebandSeq`, `norm_seqConv_fullMultibandFilter_modulatedBasebandSeq_le`, `sum_compVectors_prod_choose`, `filterL1Norm_filterPow_puncturedMultibandFilter_le`, `lemma1_multiband_filter_bound`, `lemma1_multiband_filter_bound_lt`, `IsMultibandSignal.norm_seqConv_fullMultibandFilter_le`, `lemma1_one_band_bound`, `IsUsfBandpassSamplingPeriod`, `IsUsfBandpassSamplingPeriod.lemma1_two_band_bound`, `lemma1_two_band_bound_of_usf_rate`, `lemma1_multiband_bound_of_half_rate` |
| §II-B Recovery Algorithm, Filtered Decomposition (Eq. (13), `\label{eq:filt_decomp}`), Residual Isolation (Eqs. (14)–(17), `\label{eq:th_rate}`, `\label{eq:deconvG}`, `\label{eq:deconvR}`), **Algorithm 1** (`\label{alg:1}`), and **Theorem 1** (`\label{th:1}`) | `Papers/arxiv-2510.27110/Recovery.lean` | `moduloSampleSeq`, `residualSampleSeq`, `seqConv_moduloSampleSeq_eq_sub`, `shiftedMultibandFilter`, `seqConv_shiftedMultibandFilter_eq_at_first_fold`, `residualSampleSeq_eq_at_first_fold`, `nat_ceil_div_log_pos_of_two_mul_lam_int`, `norm_seqConv_fullMultibandFilter_lt_lam_of_log_order`, `correctedModuloSeq`, `recoveredStepResidual`, `multibandRecoverFrom`, `multibandRecoverSeq`, `multibandUnfoldAlg`, `theorem1_multiband_unfolding`, `theorem1_multiband_unfolding_printed_rate`, `algorithm1_multiband_unfolding` |
| Formalization notes Counterexample (`## Formalization Notes`) and Intended-Domain Non-Vacuity Witness | `Papers/arxiv-2510.27110/Examples.lean` | `isBandLimited_comp_sub_right`, `errata_theorem1_eq14_printed_denominator_counterexample`, `exists_multiband_signal_with_genuine_fold_and_exact_recovery` |
