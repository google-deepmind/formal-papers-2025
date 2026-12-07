# Formalization of *Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in Fabry-Perot resonators* (`arXiv:2502.02136v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four minor typographical sign or coefficient discrepancies were observed in the compiled source `article_1.tex` of `arXiv:2502.02136v2` (*Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in Fabry-Perot resonators*). Each item has been verified with a compiling Lean 4 counterexample on genuine mathematical objects in `Papers/arxiv_2502_02136/Errata.lean` and paired with the corresponding exact formalization.

---

### 1. Proposition 3 (`prop:1443`, `article_1.tex:572`): Intermediate Threshold Signs for $\beta > 0$

- **Source location**: `article_1.tex`, lines 564–580 (`arXiv:2502.02136v2`).
- **Note**: By Remark 1 (`rem:1853`, `article_1.tex:336, 565`), the FP-LLE ($\sigma = 1$) reduces to the ring-shaped LLE ($\sigma = 0$) with shifted detuning $\alpha_{RS} = \alpha - \frac{1}{\pi}\|\psi\|^2$, where Proposition 1 (`prop:2218`) gives $0 \le \frac{1}{\pi}\|\psi\|^2 \le 2F^2$. For $\beta > 0$ (where $\mathrm{sign}(-\beta) = -1$ and $\alpha_{0\star} < 0 < \alpha_0^\star$), the ring-shaped condition $\mathrm{sign}(-\beta)\left(\alpha - \frac{1}{\pi}\|\psi\|^2\right) \notin [\alpha_{0\star}, \alpha_0^\star]$ holds across all such $\psi$ whenever $\alpha < -\alpha_0^\star$ or $\alpha > 2F^2 - \alpha_{0\star}$ (matching the merged thresholds $\alpha_{1\star} = \alpha_{0\star} - 2F^2$ and $\alpha_1^\star = \alpha_0^\star$ at lines 579–580). Line 572 swaps the signs/indices of $\alpha_{0\star}$ and $\alpha_0^\star$ and prints the intermediate condition as
  $$\alpha < -\alpha_{0\star} \quad \text{or} \quad \alpha > 2F^2 - \alpha_0^\star.$$
- **Counterexample & repair (`erratum1_prop1443_intermediate_counterexample`, `erratum1_prop1443_intermediate_fp_witness`, `erratum1_prop1443_intermediate_repaired`)**: For any $\beta > 0$, $F > 0$, and $\alpha_{0\star} < 0 < \alpha_0^\star$, taking $\alpha = 0$ and $e = \min(F^2, \alpha_0^\star) \in (0, 2F^2]$ satisfies $\alpha < -\alpha_{0\star}$ while $\mathrm{sign}(-\beta)(\alpha - e) = e \in [\alpha_{0\star}, \alpha_0^\star]$ (realized concretely at $\beta = 1$, $\sigma = 1$, $F = \sqrt{13/8}$, $\alpha = 0$, $\psi(\theta) = \mathrm{flatSolutionOfIntensity}(0, 1, F, 1/2)$ with $\frac{1}{\pi}\|\psi\|^2 = 1$ whenever $\alpha_0^\star \ge 1$), and taking $\alpha = 2F^2$ and $e = 2F^2 \in (0, 2F^2]$ satisfies $\alpha > 2F^2 - \alpha_0^\star$ while $\mathrm{sign}(-\beta)(\alpha - e) = 0 \in [\alpha_{0\star}, \alpha_0^\star]$. Under the repaired condition $\alpha < -\alpha_0^\star$ or $\alpha > 2F^2 - \alpha_{0\star}$, `erratum1_prop1443_intermediate_repaired` proves $\mathrm{sign}(-\beta)(\alpha - e) \notin [\alpha_{0\star}, \alpha_0^\star]$ for all $e \in [0, 2F^2]$.
- **Amended formalization**: `exists_triviality_thresholds_outside_band` and `exists_triviality_thresholds_outside_band_fp` in `Papers/arxiv_2502_02136/TrivialityBand.lean` establish Proposition 3 (`prop:1443`) unconditionally for $\alpha < -\alpha_0^\star$ or $\alpha > 2\sigma F^2 - \alpha_{0\star}$ when $\beta > 0$ (i.e., $-\alpha \notin [\alpha_{0\star} - 2\sigma F^2, \alpha_0^\star]$).

---

### 2. Symmetric Split-Step Forced Linear Zero-Mode (`article_1.tex:664`)

- **Source location**: `article_1.tex`, line 664 (`arXiv:2502.02136v2`).
- **Note**: On the linear substep $\partial_t \psi = -(1 + i\alpha)\psi - i\frac{\beta}{2}\partial_\theta^2\psi + F$ of duration $h_k$, the $n = 0$ Fourier mode satisfies $y'(t) = -(1 + i\alpha)y(t) + F$, whose exact solution from $y(0) = 0$ is
  $$y(h_k) = \frac{1 - e^{-h_k(1 + i\alpha)}}{1 + i\alpha} F.$$
  Line 664 prints a positive exponent $\frac{e^{h_k(1 + i\alpha)} - 1}{1 + i\alpha} F$.
- **Counterexample (`erratum2_splitStep_zero_mode_counterexample`)**: At $h_k = 1$, $\alpha = 0$, and $F = 1$ ($\mu_0 = 0, t_k = 0, t = 1$), the exact zero-mode response (`splitStepForcedZeroMode 0 1 0 0 1`) equals $1 - e^{-1}$, whereas the printed expression evaluates to $e^1 - 1 \ne 1 - e^{-1}$.
- **Amended formalization**: `splitStepForcedZeroMode` and `deriv_splitStepForcedZeroMode` in `Papers/arxiv_2502_02136/NumericalMethods.lean`.

---

### 3. $\alpha$-Continuation Bifurcation Quartic (`\eqref{eq:1657}`, `article_1.tex:924, 927`)

- **Source location**: `article_1.tex`, lines 924 and 927, equation `\eqref{eq:1657}` (`arXiv:2502.02136v2`).
- **Note**: Substituting $\alpha = (1 + 2\sigma)\rho_\bullet \pm |r|$ with $\rho_\bullet = \frac{F^2}{1 + r^2}$ into the continuous flat-branch dispersion relation $\left(\alpha - 2\rho_\bullet(\sigma + 1) - \beta\frac{k^2}{2}\right)^2 = \rho_\bullet^2 - 1$ yields
  $$4 X^4 \mp 4\beta k^2 X^3 + (\beta^2 k^4 + 8) X^2 \mp (4\beta k^2 + 8 F^2) X + (\beta^2 k^4 + 4\beta k^2 F^2 + 4) = 0$$
  at $X = |r|$: the $+$ branch $\alpha = (1 + 2\sigma)\rho_\bullet + |r|$ gives a root $|r|$ of $P_-(X)$ (`bpAlphaQuarticMinus`, with $-4\beta k^2 X^3$), and the $-$ branch $\alpha = (1 + 2\sigma)\rho_\bullet - |r|$ gives a root $|r|$ of $P_+(X)$ (`bpAlphaQuarticPlus`, with $+4\beta k^2 X^3$). Thus `article_1.tex:924` prints $k^3$ instead of $k^2$ in the cubic coefficient $\pm 4\beta k^3 X^3$, and `article_1.tex:927` reverses the correspondence between $P_+/P_-$ and the $\pm$ branches in `\eqref{eq:1509}`.
- **Counterexample (`erratum3_alpha_quartic_counterexample`)**: At $\beta = 1$, $\sigma = 0$, $F = \sqrt{10}$, $k = 2$, $r = 3$, $\rho_\bullet = 1$, and $\alpha = 4 = (1 + 2\sigma)\rho_\bullet + |r|$, `dispersionRelCont 1 4 0 1 2` holds and `bpAlphaQuarticMinus 1 F 2` vanishes at $X = 3$, whereas the printed quartic (`printedAlphaQuartic 1 F s 2 3`) evaluates to $1872 \ne 0$ for $s = 1$ and $-432 \ne 0$ for $s = -1$.
- **Amended formalization**: `bpAlphaQuarticPlus`, `bpAlphaQuarticMinus`, and `dispersionRelCont_alpha_iff_quartic` in `Papers/arxiv_2502_02136/NumericalMethods.lean`.

---

### 4. Discrete Flat Jacobian Similarity Coefficient (`\eqref{eq:MN+JN+KN}`, `article_1.tex:1375, 1400`)

- **Source location**: `article_1.tex`, lines 1375 and 1400, equation `\eqref{eq:MN+JN+KN}` (`arXiv:2502.02136v2`).
- **Note**: Substituting $h = \frac{2\pi}{N}$ into the discrete nonlocal derivative $\frac{\sigma h}{\pi}(2 U U^\top)$ gives the prefactor $\frac{\sigma (2\pi / N)}{\pi} \cdot 2 = \frac{4\sigma}{N}$. Lines 1375 and 1400 print $\frac{2\sigma}{N}$ in front of the rank-one $K_N$ block, whereas the subsequent diagonalized $2 \times 2$ block `\eqref{eq:LNk}` at line 1427 uses the exact $k = 0$ entry $4\sigma\rho_\bullet \delta_{0k}$.
- **Counterexample (`erratum4_discrete_similarity_counterexample`)**: At $\beta = 1$, $\alpha = 0$, $\sigma = 1$, $\rho_\bullet = 1$, $h = 1$, and $N = 4$, the first component of the similarity-transformed discrete Jacobian `discSimilarityTarget 1 0 1 1 1 4` acting on the $k = 0$ mode `(circulantCosVec 4 0, 0)` equals $\frac{1}{2}\omega_{4,0} + 9$, matching `\eqref{eq:LNk}` (`article_1.tex:1427`, $4\sigma\rho_\bullet \delta_{0k}$), whereas replacing $\frac{4\sigma}{N}$ by $\frac{2\sigma}{N}$ shifts the $k = 0$ action by $-2\sigma\rho_\bullet = -2$ to $\frac{1}{2}\omega_{4,0} + 7 \ne \frac{1}{2}\omega_{4,0} + 9$.
- **Amended formalization**: `discSimilarityTarget`, `fdContinuationJacobian_flat_mul_similarity`, and `discSimilarityTarget_mulVec_cos` in `Papers/arxiv_2502_02136/BifurcationSpectrum.lean`.

## Source & Attribution

- **Title**: *Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in Fabry-Perot resonators*
- **Author(s)**: Mouhamad Al Sayed Ali, Stéphane Balac, Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice Mahé
- **Copyright**: Copyright © 2025 Mouhamad Al Sayed Ali, Stéphane Balac, Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice Mahé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02136 (`arXiv:2502.02136v2`); arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical definitions, symmetries, a priori energy and uniform bounds, flat-state classification, triviality bands, numerical discretization schemes, and continuous/discrete bifurcation spectral reductions of the generalized Fabry–Perot Lugiato–Lefever equation (FP-LLE)

$$\partial_t \psi = -(1 + i\alpha)\psi - i\frac{\beta}{2}\partial_\theta^2\psi + i\left(|\psi|^2 + \frac{\sigma}{\pi}\int_{-\pi}^{\pi}|\psi(\theta')|^2\,d\theta'\right)\psi + F$$

from `article_1.tex` (`arXiv:2502.02136v2`).

All proved theorems in `Papers.arxiv_2502_02136` are verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional $L^\infty$ Bounds (Proposition 2, `prop:2219`) and Triviality Bands (Proposition 3, `prop:1443`)**: In `MandelReichelTail.lean` and `LinftyBound.lean`, the Mandel–Reichel (2017) uniform-in-$\alpha_{RS}$ $L^\infty$ bound $\|\psi\|_\infty \le F + \frac{24\pi^2}{|\beta|} F^3$ (`rs_linfty_bound_mandel_reichel`, `steady_state_linfty_bound`, `steady_state_linfty_sSup_bound`, `steady_state_linfty_sSup_Icc_bound`) is proved unconditionally from first principles under standard Lean axioms. Likewise, in `UniformLinftyBound.lean` (`uniform_rs_linfty_bound`) and `TrivialityBand.lean` (`rs_lle_triviality_outside_band`, `exists_triviality_thresholds_outside_band`, `exists_triviality_thresholds_outside_band_fp`), the uniform $L^\infty$ bound and Proposition 3 (`prop:1443`) triviality bands are proved unconditionally from first principles.
- **Numerical Experiments & Figures**: Empirical simulation runs, CPU timings, and plotted comb spectra in Section 4 (`fig:*`) are not formalized as numerical experiments; the underlying split-step flow formulas, periodic finite-difference collocation system, exact continuation Jacobian, flat-branch bifurcation dispersion equations, initial Gaussian lattices, and variation indicators are formalized in `NumericalMethods.lean` and `BifurcationSpectrum.lean`.

## Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–§2 (`eq:1810`, `eq:1131`, `sec:21`, `app:1124`) | `Papers.arxiv_2502_02136.Defs`, `Papers.arxiv_2502_02136.TimeDynamics` | `energyNorm`, `lleSpatialOperator`, `IsTimeDynamicLLE`, `forwardEnvelope_eq_fourierSeries`, `IsTimeDynamicLLE.translate`, `IsTimeDynamicLLE.dilate`, `IsTimeDynamicLLE.energy_estimate` |
| §2.2–§2.3 (`rem:1853`, `eq:mods2`, `sec:flat`) | `Papers.arxiv_2502_02136.SteadyStateFlat` | `isSteadyStateLLE_iff_rs_lle`, `isSteadyStateLLE_iff_real`, `flatSolutionEquivIntensity`, `flatCubicMap_three_roots_of_between`, `flatCubicMap_two_roots_of_eq_extrema`, `flatCubicMap_one_root_of_outside_extrema`, `linearized_steady_state_unique` |
| §2.4 (`prop:2218`, `prop:2219`) | `Papers.arxiv_2502_02136.AprioriBounds`, `Papers.arxiv_2502_02136.MandelReichelTail`, `Papers.arxiv_2502_02136.LinftyBound` | `steady_state_energy_identity`, `steady_state_nonzero_energy`, `steady_state_pos_mean_re`, `steady_state_l2_bound`, `steady_state_linfty_bound_of_detuning`, `rs_linfty_bound_mandel_reichel`, `steady_state_linfty_bound`, `steady_state_linfty_sSup_bound` |
| §2.4 (`prop:1443`) | `Papers.arxiv_2502_02136.FourierEstimates`, `Papers.arxiv_2502_02136.ResonantProjection`, `Papers.arxiv_2502_02136.UniformLinftyBound`, `Papers.arxiv_2502_02136.TrivialityBand` | `wirtinger_periodic`, `fourierCoeffOnPeriodic_rs_lle_norm_bounds`, `rs_lle_diff_ode_estimates`, `resonant_nonres_sum_bound`, `uniform_rs_linfty_bound`, `rs_lle_triviality_outside_band`, `exists_triviality_thresholds_outside_band`, `exists_triviality_thresholds_outside_band_fp` |
| §3–§4 (`sec:S3F4LLE`, `sec:1640`, `sec:3.3`, §4.1–§4.2) | `Papers.arxiv_2502_02136.NumericalMethods` | `splitStepNonlinearSol`, `energyNormSq_splitStepNonlinearSol`, `splitStepLinearMode`, `splitStepForcedZeroMode`, `fdSystemEq_iff_componentwise`, `hasFDerivAt_fdContinuationMap`, `dispersionRelCont_iff_bpFRoot`, `bp_F_infinite_of_neg_beta`, `bp_F_finite_of_pos_beta`, `dispersionRelCont_alpha_iff_quartic`, `bp_alpha_finite`, `gaussianLatticeInit`, `steadyStateVariationIndicator` |
| Appendix B (`app:1125`, `eq:M+J+K`, `eq:MN+JN+KN`, `eq:LNk`) | `Papers.arxiv_2502_02136.BifurcationSpectrum` | `rescaled_linearization_real_blocks`, `linearizedFlatRealOp_cos`, `linearizedFlatRealOp_sin`, `contBifBlock_det_eq_zero_iff`, `fdContinuationJacobian_flat_mul_similarity`, `discSimilarityTarget_mulVec_cos`, `discSimilarityTarget_mulVec_sin`, `tendsto_discWaveNumber` |
| Formalization notes verification | `Papers.arxiv_2502_02136.Errata` | `erratum1_prop1443_intermediate_counterexample`, `erratum1_prop1443_intermediate_fp_witness`, `erratum1_prop1443_intermediate_repaired`, `erratum2_splitStep_zero_mode_counterexample`, `erratum3_alpha_quartic_counterexample`, `erratum4_discrete_similarity_counterexample` |
