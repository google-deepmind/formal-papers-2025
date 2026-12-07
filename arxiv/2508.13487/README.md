# Formalization of *The Lévy flight foraging hypothesis: comparison between stationary distributions and anomalous diffusion* (`arXiv:2508.13487v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Lévy flight foraging hypothesis: comparison between stationary distributions and anomalous diffusion*
- **Author(s)**: Serena Dipierro, Giovanni Giacomin, Enrico Valdinoci
- **Copyright**: Copyright © 2023, 2025 Serena Dipierro, Giovanni Giacomin, Enrico Valdinoci (`arXiv:2508.13487v1`, deposited 2025 under CC BY 4.0; originally published 2023).
- **Source**: https://arxiv.org/abs/2508.13487v1 (`arXiv:2508.13487v1`, deposited 2025; originally published in *Journal of Physics A: Mathematical and Theoretical* 56.48 (2023))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical results of `STATIONARY_REVISED.tex` (`arXiv:2508.13487v1`) inside namespace `Papers.arxiv_2508_13487`, verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and analytic identities from Section 3, Section 4, Appendix A, and Appendix B are proved directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `FractionalEvolution.fractionalHeatKernel`, `ProbabilityTheory.isotropicStableKernel`, `TauCeti.heatKernel`, `Lp ℂ 2 volume`, `Real.fourierIntegral`, `StrictConvex`, `Real.sinc`). In particular, Herz's annular Fourier energy bound for convex bodies (`Theorem 2 in [MR142978]`) is proved directly from Plancherel's identity, coordinate finite differences, and 1D `OrdConnected` slicing.

Two compiled statement discrepancies in `arXiv:2508.13487v1` are accompanied by both explicit counterexamples refuting the literal source formulations and full proofs of the sharp repaired statements (see [Formalization Notes](#formalization-notes)):
- **Corollary 3.3 (Eq. (3.12))**: the fixed-dilation quantifier order ($\exists r_\Omega \in (0, 1)$ independent of $T$) is false on $\Omega = (-1, 1)$ (`not_corollary33_fixed_r`) and is repaired by choosing $r_{\Omega, T} \in (0, 1)$ after $T$ (`exists_globalMinOn_uniformDiffusiveEfficiency_dilate`).
- **Appendix A renormalized scaling identities & Corollary 3.4 (Eq. (3.15))**: these identities omit the density normalization factor $|\Omega|^{-2}$; the exact factor $|\Omega|^{-2}$ is restored throughout, and the literal unscaled limit in Eq. (3.15) is refuted on $\Omega = (-1, 1)$ (`not_tendsto_mul_uniformDiffusiveEfficiency_unscaled`).

## Formalization Scope and Notes

- **Standing non-degeneracy hypotheses**: When passing to normalized densities $p_\Omega = \chi_\Omega / |\Omega|$ and differentiating/strictly comparing efficiency in $s$, the theorems explicitly assume $0 < n$ (so spheres and $\{0\}$ have measure zero; note that in dimension $n = 0$ the $s > 0$ diffusive evolution on $\mathbb{R}^0$ is constant in $s$) and $0 < |\Omega| < \infty$ (`0 < volume Ω`, boundedness).
- **Theorem 3.2(2) small-$x$ regime**: In Appendix A (`STATIONARY_REVISED.tex`, line 1229), the lower bound $\theta(x) \ge c / x$ is applied uniformly without tracking the small-$x$ transition when $T > 0$ is small and $s \to 0^+$. The proof in `DomainScaling.lean` bridges both regimes ($x \ge 3$ and $0 < x \le 3$) uniformly via `half_inv_le_theta` and `half_mul_exp_neg_le_theta`.
- **Analytic notes on Figure 1 and Appendix B**:
  - In Figure 1 (`STATIONARY_REVISED.tex`, line 673), the complex inverse Fourier transform of $\chi_{(-1/2, 1/2)}(\xi - a)$ equals $e^{2\pi i a x}\frac{\sin(\pi x)}{\pi x}$ (`fourierInv_Ioo_half_sub`), while the plotted real expression $\frac{\cos(2\pi a x)\sin(\pi x)}{\pi x}$ is its real part (`re_fourierInv_Ioo_half_sub`) and the exact inverse Fourier transform of the symmetrized shift (`fourierInv_Ioo_half_symm_avg`).
  - In Appendix B (the $g'(0)$ integral calculation at `STATIONARY_REVISED.tex`, line 1379), the intermediate constant $-\frac{1}{\pi^2}(-1 + \gamma + \ln 2)$ contains a typographical $1/\pi^2$ factor (the true integral equals $-(-1 + \gamma + \ln 2)$); Corollary 3.4 uses only positivity $g'(0) > 0$, which is proved directly by elementary integral comparison (`infTimeGDeriv_zero_pos`).
- **Numerical plots (Figures 1–6)**: Numerical plots in Section 3 and Section 4 illustrate the explicitly stated analytic formulas, which are formalized directly; raw figure plots are not reproduced as data tables.

## Module Map

| Module | Contents & Main Declarations |
| :--- | :--- |
| [FractionalHeat.lean](Papers/arxiv_2508_13487/FractionalHeat.lean) | Kernel bridge (`fractionalHeatKernel_eq_isotropicStableKernel`, `fractionalHeatKernel_one_eq_heatKernel`, `fractionalHeatKernel_pos`, `fourier_fractionalHeatKernel`), $L^2$ fractional heat semigroup `fractionalHeatEvolution`, PDE derivatives (`hasDerivAt_fractionalHeatEvolution`, `hasDerivAt_fractionalHeatEvolution_zero`, `hasDerivAt_fractionalHeatKernel_one`), and `diffusiveForager` agreement (`coeFn_fractionalHeatEvolution_eq_diffusiveForager`). |
| [Efficiency.lean](Papers/arxiv_2508_13487/Efficiency.lean) | Normalized densities `uniformDensity`, dilations `dilateSet`, efficiency functionals (`efficiency`, `stationaryEfficiency`, `uniformDiffusiveEfficiency`, `l2Efficiency`, `renormEfficiency`), auxiliary profiles `sigma`, `sigmaDeriv`, and `theta` with sharp bounds, Plancherel identity `l2Efficiency_eq_plancherel`, bridge `l2Efficiency_eq_efficiency`, repaired scaling `uniformDiffusiveEfficiency_dilate_eq_renormEfficiency`, and `uniformDiffusiveEfficiency_dilate`. |
| [StationaryOptimality.lean](Papers/arxiv_2508_13487/StationaryOptimality.lean) | **Theorem 3.1** (`stationaryEfficiency_uniform_eq`, `efficiency_diffusiveForager_le_stationaryEfficiency`, `efficiency_diffusiveForager_lt_stationaryEfficiency`), **Theorem 3.5** (`continuousOn_l2Efficiency`, `hasDerivAt_l2Efficiency`, `strictMonoOn_l2Efficiency_of_fourier_ball`, `strictAntiOn_l2Efficiency_of_fourier_compl`), **Remark 4.1** (`modulateLp`, `exists_criticalPoint_l2Efficiency_modulate`, `example_ball_one_third_pi`), and **Figure 1 / Eq. (3.25)** formulas (`fourier_Ioo_symm`, `fourierInv_Ioo_half_sub`, `re_fourierInv_Ioo_half_sub`, `fourierInv_Ioo_half_symm_avg`). |
| [ConvexFourier.lean](Papers/arxiv_2508_13487/ConvexFourier.lean) | Indicator $L^2$/$L^\infty$ bounds (`integral_norm_sq_fourier_indicator`, `norm_fourier_indicator_le`), elementary Herz convex Fourier energy bound (`exists_setIntegral_ball_norm_sq_fourier_indicator_le`), log-weighted integrability (`integrable_abs_log_mul_fourier_indicator`), dyadic tail bound (`exists_dyadic_tail_bound`), Paley–Wiener annulus positivity (`setIntegral_annulus_fourier_indicator_pos`, `exists_annulus_weighted_pos`), and `hasDerivAt_renormEfficiency` with `renormSplitI` / `renormSplitII`. |
| [InfiniteTimeLimit.lean](Papers/arxiv_2508_13487/InfiniteTimeLimit.lean) | **Corollary 3.4**: `infTimeEfficiency`, repaired long-time limit `tendsto_mul_uniformDiffusiveEfficiency_dilate` and literal counterexample `not_tendsto_mul_uniformDiffusiveEfficiency_unscaled`, $C^2$ calculus and blowup of `infTimeG` (`contDiffOn_infTimeG`, `infTimeGDeriv_zero_pos`, `tendsto_infTimeG_nhdsLT`), large-dilation monotonicity `exists_strictMonoOn_infTimeEfficiency`, sharp threshold `sharpThreshold`, `tendsto_sharpThreshold`, `strictAntiOn_infTimeEfficiency_of_lt_threshold`, and `not_antitoneOn_infTimeEfficiency_of_gt_threshold`. |
| [DomainScaling.lean](Papers/arxiv_2508_13487/DomainScaling.lean) | **Theorem 3.2** (`strictMonoOn_uniformDiffusiveEfficiency_dilate_large`, `strictAntiOn_uniformDiffusiveEfficiency_dilate_small`, `strictMonoOn_uniformDiffusiveEfficiency_dilate_one_dim`), repaired **Corollary 3.3** (`exists_globalMinOn_uniformDiffusiveEfficiency_dilate`), literal fixed-$r_\Omega$ disproof `not_corollary33_fixed_r` on `unitSymmInterval`, and joint non-vacuity witness `nonvacuity_theorem32`. |

## Formalization Notes

Reference source: Serena Dipierro, Giovanni Giacomin, and Enrico Valdinoci, *The Lévy flight foraging hypothesis: comparison between stationary distributions and anomalous diffusion*, `arXiv:2508.13487v1` (deposited 2025; originally published in *Journal of Physics A: Mathematical and Theoretical* 56.48 (2023)), compiled source file `STATIONARY_REVISED.tex`.

Both items below are localized, repairable statement discrepancies. For each item, the Lean formalization establishes an explicit counterexample to the literal source formulation under standard Lean axioms together with a complete proof of the sharp repaired statement.

### 1. Fixed-$r_\Omega$ Quantifier Order in Corollary 3.3

* **Source location**: Section 3, Corollary 3.3 (Eqs. (3.12)–(3.13); `STATIONARY_REVISED.tex`, lines 564–575) and its proof in Section 4 (`STATIONARY_REVISED.tex`, lines 857–889, specifically lines 881–882).
* **Literal claim**: For $n = 1$ and a bounded interval $\Omega \subset \mathbb{R}$, the statement asserts that there exist $T_\Omega > 1$ and $r_\Omega \in (0, 1)$ such that for every $r \in (0, r_\Omega)$ and every $T > T_\Omega$, $\mathcal{J}^{\Omega_r}(\cdot, T)$ attains a global minimum on $[0, 1]$ within $[1/2, \sigma_T]$.
* **Discrepancy**: In the proof (line 881), monotonicity on $(0, 1/2]$ is invoked via Theorem 3.2 (Eq. (3.10)), whose small-dilation upper threshold $r_{\Omega, T}$ depends on $T$. Fixing $r \in (0, r_\Omega)$ independently of $T$ fails as $T \to +\infty$: for $\Omega = (-1, 1)$ and any fixed $r \in (0, 1)$, $T \mathcal{J}^{\Omega_r}(1/4, T)$ converges to a finite limit (`tendsto_mul_uniformDiffusiveEfficiency_dilate`), whereas on $[1/2, 1]$ the frequency region $r / (2\pi \sqrt{T}) < \xi < r / (4\pi)$ forces
  $$T \mathcal{J}^{\Omega_r}(s, T) \ge c_0 \ln\!\left(\frac{\sqrt{T}}{2}\right) \xrightarrow{T \to +\infty} +\infty$$
  uniformly for $s \in [1/2, 1]$, placing the global minimum strictly below $1/2$ once $T$ is sufficiently large.
* **Counterexample**: `Papers.arxiv_2508_13487.not_corollary33_fixed_r` in [DomainScaling.lean](Papers/arxiv_2508_13487/DomainScaling.lean) (proved on `unitSymmInterval` under standard Lean axioms).
* **Repaired statement**: `Papers.arxiv_2508_13487.exists_globalMinOn_uniformDiffusiveEfficiency_dilate` in [DomainScaling.lean](Papers/arxiv_2508_13487/DomainScaling.lean) proves the intended quantifier order where $r_{\Omega, T} \in (0, 1)$ depends on $T > T_\Omega$, preserving $\sigma(T) \in [1/2, 1)$ and $\lim_{T \to +\infty} \sigma(T) = 1/2$.

### 2. Missing $|\Omega|^{-2}$ Normalization Factor in Appendix A and Corollary 3.4 (Eq. (3.15))

* **Source location**: Section 3, Corollary 3.4 (Eq. (3.15); `STATIONARY_REVISED.tex`, lines 587–591) and the renormalized scaling identities in Appendix A (`STATIONARY_REVISED.tex`, lines 1061–1078).
* **Literal claim**: Appendix A writes $\mathcal{J}^{\Omega_r}(s, T) = r^{-n} g(s, r, T)$ without $|\Omega|^{-2}$, and Eq. (3.15) asserts $\lim_{T \to +\infty} T \mathcal{J}^{\Omega_r}(s, T) = \mathcal{J}_\infty^\Omega(r, s)$ (where $\mathcal{J}_\infty^\Omega$ is defined in Eq. (3.14)).
* **Discrepancy**: In Eqs. (3.7)–(3.8), both the initial forager density and the stationary prey density are normalized probability densities $p_\Omega = \chi_\Omega / |\Omega|$, so passing from $p_\Omega$ to $\chi_\Omega$ introduces a factor $|\Omega|^{-2}$ (the preceding Plancherel identity in Appendix A at line 1043 already carries $|\Omega|^{-2}$ explicitly, which is inadvertently dropped at lines 1062 and 1070). Consequently,
  $$\mathcal{J}^{\Omega_r}(s, T) = r^{-n} |\Omega|^{-2} g(s, r, T) \qquad \text{and} \qquad \lim_{T \to +\infty} T \mathcal{J}^{\Omega_r}(s, T) = |\Omega|^{-2} \mathcal{J}_\infty^\Omega(r, s),$$
  differing from the stated formula whenever $|\Omega| \ne 1$ (e.g. a factor of $4$ when $\Omega = (-1, 1)$).
* **Counterexample**: `Papers.arxiv_2508_13487.not_tendsto_mul_uniformDiffusiveEfficiency_unscaled` in [InfiniteTimeLimit.lean](Papers/arxiv_2508_13487/InfiniteTimeLimit.lean) refutes the literal limit in Eq. (3.15) on $\Omega = (-1, 1)$ with $r = 1$ and $s = 1/4$ (where $|\Omega| = 2$ and $\mathcal{J}_\infty^\Omega(1, 1/4) > 0$) under standard Lean axioms.
* **Repaired statements**: `Papers.arxiv_2508_13487.uniformDiffusiveEfficiency_dilate_eq_renormEfficiency` in [Efficiency.lean](Papers/arxiv_2508_13487/Efficiency.lean) and `Papers.arxiv_2508_13487.tendsto_mul_uniformDiffusiveEfficiency_dilate` in [InfiniteTimeLimit.lean](Papers/arxiv_2508_13487/InfiniteTimeLimit.lean) establish the exact identities with $|\Omega|^{-2}$; all remaining parts of Corollary 3.4 (Eqs. (3.16)–(3.19)) hold verbatim.
