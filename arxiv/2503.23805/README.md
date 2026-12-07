# Formalization of *On the Analysis of Qualitative Nyquist Plots*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `2024_Nyquist_Diagrams.tex` (`arXiv:2503.23805v1`). Each mathematical discrepancy is witnessed on explicit Hurwitz-stable rational transfer functions satisfying every standing assumption of Section 2 ($a_0 \neq 0$, $b_0 \neq 0$, $a_m \neq 0$, $b_n \neq 0$) in [`Errata.lean`](Papers/arxiv_2503_23805/Errata.lean).

### 1. Property 3 (Eq. (20), lines 537–543) at $k = 0$

- **Source statement**: Property 3 asserts that Eq. (20),
  $$G_k = \frac{1}{b_0^2}\left(\Delta_{k0} - b_0 \sum_{j=1}^{k-1} G_{k-j} b_j\right),$$
  computes all Taylor coefficients $G_k$ for $k \ge 0$.
- **Note**: At $k = 0$, $\Delta_{00} = a_0 b_0 - a_0 b_0 = 0$ and the sum is empty, so the right-hand side equals $0$, whereas $G_0 = a_0 / b_0 \neq 0$ by the standing hypotheses $a_0 \neq 0, b_0 \neq 0$.
- **Counterexample (`Errata.lean`)**: `prop3_zero_counterexample` proves that Eq. (20) fails at $k = 0$ for every valid $A, B \in \mathbb{R}[X]$ (and evaluates $G_0 = 1$ explicitly on $A = 1, B = 1$).
- **Amended formalization**: `taylorCoeff_rec` in [`PowerSeriesRecursion.lean`](Papers/arxiv_2503_23805/PowerSeriesRecursion.lean) proves Eq. (20) for all $k \ge 1$, paired with the base case $G_0 = a_0 / b_0$ (`taylorCoeff_zero`).

### 2. Theorem 2 (Eqs. (18)–(19), lines 498–525)

- **Source statement**: Theorem 2 asserts that for $\omega \simeq 0^+$, $M_0(\omega) = |G(j\omega)|$ increases if $\Delta_{\tau_k} > 0$ and decreases if $\Delta_{\tau_k} < 0$, where $\Delta_{\tau_k}$ is the first nonzero even-index parameter for $k \in \{0, 2, 4, \ldots\}$.
- **Discrepancies**:
  1. **Inclusion of $k = 0$**: By Eq. (9), $\Delta_{\tau_0} = G_0 / G_0 = 1 > 0$ holds identically for every valid transfer function, so $k = 0$ would always be the first nonzero even index and predict an increasing modulus.
  2. **Omitted odd-part contribution $(\omega G_{\mathrm{od}}(\omega))^2$**: Eq. (19) approximates $|G(j\omega)|$ by $|G_{\mathrm{ev}}(\omega)|$, omitting $(\omega G_{\mathrm{od}}(\omega))^2$ in $|G(j\omega)|^2 = G_{\mathrm{ev}}(\omega)^2 + \omega^2 G_{\mathrm{od}}(\omega)^2$. Letting $h \ge 2$ be the first nonzero even index and $k \ge 1$ the first nonzero odd index:
     - when $2k < h$, the leading term of $|G(j\omega)|^2 - G_0^2$ is $G_0^2 \Delta_{\tau_k}^2 \omega^{2k} > 0$, so $|G(j\omega)|$ increases strictly on $[0, \delta]$ regardless of the sign of $\Delta_{\tau_h}$;
     - at the boundary $h = 2k$, the $\omega^h$ coefficient of $|G(j\omega)|^2 - G_0^2$ is $G_0^2 (2\Delta_{\tau_h} + \Delta_{\tau_k}^2)$, whose sign determines monotonicity.
- **Counterexamples (`Errata.lean`)**:
  - `thm2_zero_counterexample` ($k = 0$): $G(s) = 1 / (s + 1)$ is Hurwitz-stable with $\Delta_{\tau_0} = 1 > 0$, yet $|G(j\omega)| = (1 + \omega^2)^{-1/2}$ strictly decreases on $[0, \infty)$.
  - `thm2_two_mul_lt_counterexample` ($2k < h$): $G(s) = 1 / (s^2 + s + 1)$ is Hurwitz-stable with $\Delta_{\tau_1} = -1$, $\Delta_{\tau_2} = 0$, and first nonzero even index $h = 4$ having $\Delta_{\tau_4} = -1 < 0$, yet $|G(j\omega)|$ strictly increases on $[0, \delta]$.
  - `thm2_eq_two_mul_counterexample` ($h = 2k$): $G(s) = 1 / (3s^2 + 2s + 1)$ is Hurwitz-stable with $\Delta_{\tau_1} = -2$ and $\Delta_{\tau_2} = -1 < 0$, yet $2\Delta_{\tau_2} + \Delta_{\tau_1}^2 = 2 > 0$, so $|G(j\omega)|$ strictly increases on $[0, \delta]$.
- **Amended formalization**: [`LowFrequency.lean`](Papers/arxiv_2503_23805/LowFrequency.lean) proves the unconditional monotonicity of $|G_{\mathrm{ev}}(\omega)|$ for all even $h \ge 2$ (`strictMonoOn_abs_evenPart_of_pos`, `strictAntiOn_abs_evenPart_of_neg`), the complete classification of $|G(j\omega)|$ comparing $h$ against $2k$ (`strictMonoOn_norm_freqResp_of_lt_two_mul`, `strictAntiOn_norm_freqResp_of_lt_two_mul`, `strictMonoOn_norm_freqResp_of_eq_two_mul`, `strictAntiOn_norm_freqResp_of_eq_two_mul`, `strictMonoOn_norm_freqResp_of_two_mul_lt`, and the all-odd-vanishing case `strictMonoOn_norm_freqResp_of_odd_vanish` / `strictAntiOn_norm_freqResp_of_odd_vanish`), and shows that in Lemma 2's regime $h < k$ (so $h < 2k$), Theorem 2's criterion holds unconditionally (`strictMonoOn_norm_freqResp_of_lt_odd`, `strictAntiOn_norm_freqResp_of_lt_odd`).

### 3. Theorem 4 (Eqs. (33)–(34), lines 831–855)

- **Source statement**: Theorem 4 (stated as the dual of Theorem 2) asserts that for $\omega \simeq \infty$, $M_\infty(\omega) = |\tilde{G}(j\omega)|$ increases if $\tilde{\Delta}_{\tau_k} > 0$ and decreases if $\tilde{\Delta}_{\tau_k} < 0$, where $\tilde{\Delta}_{\tau_k}$ is the first nonzero even-index dual parameter for $k \in \{0, 2, 4, \ldots\}$.
- **Discrepancies**:
  1. **Reversed $\omega$-monotonicity orientation**: With $\tilde{\omega} = \omega^{-1}$, the low-frequency variable $\tilde{\omega}$ *decreases* as $\omega \to +\infty$. Consequently, whenever $h \ge 2$ is the first nonzero even index and $h < 2k$, $\tilde{\Delta}_{\tau_h} > 0$ places $|\tilde{G}(j\omega)| > |G_\infty|$ decreasing strictly toward $|G_\infty|$ on $[M, \infty)$, while $\tilde{\Delta}_{\tau_h} < 0$ places $|\tilde{G}(j\omega)| < |G_\infty|$ increasing strictly toward $|G_\infty|$ on $[M, \infty)$. (The corrected orientation agrees with Figure 4 and Case Study 1.)
  2. **Inherited $k = 0$ and dropped odd-part term**: Theorem 4 inherits the $k = 0$ issue ($\tilde{\Delta}_{\tau_0} = 1$) and the omitted $(\tilde{\omega} \tilde{G}_{\mathrm{od}}(\tilde{\omega}))^2$ term when $2k \le h$.
- **Counterexamples (`Errata.lean`)**:
  - `thm4_zero_counterexample` ($k = 0$): $G(s) = (s + 2) / (s + 1)$ is Hurwitz-stable with $\tilde{\Delta}_{\tau_0} = 1 > 0$, yet $|G(j\omega)|$ strictly decreases on $[0, \infty)$.
  - `thm4_reversed_orientation_counterexamples` (orientation for $h = 2 < 2k = 6$):
    - $G_+(s) = (s^2 + s + 1) / (s^2 + s + 2)$ has $\tilde{\Delta}_{\tau_1} = 0$, $\tilde{\Delta}_{\tau_2} = 1 > 0$ (and $\tilde{\Delta}_{\tau_3} = -1$), yet $|G_+(j\omega)|$ strictly decreases on $[M, \infty)$;
    - $G_-(s) = (s^2 + s + 2) / (s^2 + s + 1)$ has $\tilde{\Delta}_{\tau_1} = 0$, $\tilde{\Delta}_{\tau_2} = -1 < 0$ (and $\tilde{\Delta}_{\tau_3} = 1$), yet $|G_-(j\omega)|$ strictly increases on $[M, \infty)$.
  - `thm4_eq_two_mul_counterexample` ($h = 2k$): $G(s) = (s^2 + 1) / (s^2 + 2s + 4)$ has $\tilde{\Delta}_{\tau_1} = -2$ and $\tilde{\Delta}_{\tau_2} = -1 < 0$, yet $2\tilde{\Delta}_{\tau_2} + \tilde{\Delta}_{\tau_1}^2 = 2 > 0$, so $|G(j\omega)|$ strictly decreases on $[M, \infty)$.
- **Amended formalization**: [`HighFrequency.lean`](Papers/arxiv_2503_23805/HighFrequency.lean) establishes the corrected orientation and $h$ vs. $2k$ classification both on $|\tilde{G}_{\mathrm{ev}}(\omega^{-1})|$ and $|\tilde{G}(j\omega)|$ (as well as $|G(j\omega)|$ when $m = n$), together with asymptotic comparisons against $|G_\infty|$ (`eventually_highFreqGain_lt_norm_dualFreqResp_of_lt_two_mul`, `eventually_norm_dualFreqResp_lt_highFreqGain_of_lt_two_mul`).

### 4. Minor Editorial and Numerical Notes

- **Cross-reference typo (line 973)**: The sentence immediately following Lemma 4 references Theorem 2 rather than Theorem 4.
- **Two-decimal truncation in Section 5.2 (line 1119)**: The text states $\Delta_{\tau_1} = -2.76$, which truncates the exact rational value $\Delta_{\tau_1} = -872 / 315 \approx -2.76825$ at two decimal places; `case2_parameters` in [`CaseStudies.lean`](Papers/arxiv_2503_23805/CaseStudies.lean) proves both $\Delta_{\tau_1} = -872 / 315$ and $-2.77 < \Delta_{\tau_1} < -2.76$.
- **Degree typo in informal expansion (Eq. (8), lines 308–309)**: The displayed series writes $G_5 \omega^2$ and $G_4 \omega^2$ instead of $G_5 \omega^4$ and $G_4 \omega^4$ in the $n = 2$ term, whereas Eq. (7) (lines 285–289) gives the exact general term $\omega^{2n}$.

## Source & Attribution

- **Title**: *On the Analysis of Qualitative Nyquist Plots*
- **Author(s)**: Davide Tebaldi, Roberto Zanasi
- **Copyright**: Copyright © 2025 Davide Tebaldi, Roberto Zanasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23805 (`arXiv:2503.23805v1`); DOI: https://doi.org/10.1016/j.sysconle.2025.106164; arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers Sections 2–5 of Tebaldi and Zanasi (`arXiv:2503.23805v1`, `2024_Nyquist_Diagrams.tex`), including all mathematical definitions, properties, theorems, lemmas, exit/entry tangent and quadrant classifications (Figures 1, 3, and 4), and both Hurwitz-stable case studies (Section 5, Figures 5–7). Every theorem is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Three source statements require domain or orientation refinements for literal mathematical validity: Property 3 (Eq. (20)) at $k = 0$, Theorem 2 (Eqs. (18)–(19)) at $k = 0$ or when odd Taylor coefficients dominate ($2k \le h$), and Theorem 4 (Eqs. (33)–(34)) under the reversed high-frequency orientation $\omega \mapsto \omega^{-1}$ together with the same $k = 0$ and $2k \le h$ conditions. Each is formalized in sharp, amended form alongside compiling Hurwitz-stable counterexamples in [`Errata.lean`](Papers/arxiv_2503_23805/Errata.lean) and documented in [Formalization Notes](#formalization-notes).

## Canonical Mathematical Carriers

- Real rational transfer functions: polynomials `ℝ[X]`, function field `RatFunc ℝ` (`RatFunc.eval`), formal power series `PowerSeries ℝ`, and reciprocal polynomials `Polynomial.reverse` (`Mathlib.Algebra.Polynomial.Reverse`, `TauCeti.Algebra.Polynomial.Reverse`).
- Hurwitz stability certificates in Section 5 and counterexamples: quadratic, cubic, and quartic Routh–Hurwitz criteria from `PaperLib.Analysis.ODE.PlanarStability`, `PaperLib.Analysis.ODE.RouthHurwitz`, and `PaperLib.Analysis.ODE.QuarticRouthHurwitz`.
- Complex frequency-response asymptotics: `Filter.Tendsto`, `Asymptotics.IsEquivalent`, `Real.Angle`, `HasDerivAt`, and `Real.sign`.

## Section-to-Module Map

| Source section | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2 (Fig. 1) | [`TransferFunction.lean`](Papers/arxiv_2503_23805/TransferFunction.lean) | `evalComplex`, `fullEvalComplex`, `ratFuncOf`, `evalComplex_eq_ratFunc_eval`, `staticGain`, `highFreqGain`, `relDegree`, `initApprox`, `finalApprox`, `initPhase`, `finalPhase`, magnitude and phase limits |
| Sec. 3 intro, Defs. 1–2, Props. 2–3 | [`PowerSeriesRecursion.lean`](Papers/arxiv_2503_23805/PowerSeriesRecursion.lean) | `taylorSeries`, `taylorCoeff`, `taylorCoeff_eq_iteratedDeriv_div_factorial`, `hasSum_evalComplex_taylorCoeff`, `evenPart`, `oddPart`, `deltaTau`, `detCoeff`, `nablaCoeff`, `denomQuadCoeff`, `taylorCoeff_odd_eq`, `taylorCoeff_rec` |
| Sec. 3.1 (Eq. (8), Prop. 1, Thm. 1) | [`LowFrequencyPhase.lean`](Papers/arxiv_2503_23805/LowFrequencyPhase.lean) | `relPhase0`, `relPhase0_eq_arctan`, `tendsto_relPhase0_div_pow_nhdsGT_zero`, `isEquivalent_relPhase0_nhdsGT_zero`, `sign_relPhase0_eventually_nhdsGT_zero`, `deltaTau_odd_of_vanishing_deltaTau`, derivative remainder bounds |
| Secs. 3.2–3.3 (repaired Thm. 2, Lems. 1–2, Fig. 3) | [`LowFrequency.lean`](Papers/arxiv_2503_23805/LowFrequency.lean) | `strictMonoOn_abs_evenPart_of_pos`, `strictAntiOn_abs_evenPart_of_neg`, `strictMonoOn_norm_freqResp_of_*`, `strictAntiOn_norm_freqResp_of_*`, `tendsto_perpendicular_exit_nhdsGT_zero`, `tendsto_parallel_exit_nhdsGT_zero`, `lowFreq_quadrant_signs` |
| Sec. 4 (Def. 3, Thm. 3, repaired Thm. 4, Lems. 3–4, Fig. 4) | [`HighFrequency.lean`](Papers/arxiv_2503_23805/HighFrequency.lean) | `dualNumer`, `dualDenom`, `dualFreqResp`, `dualDeltaTau`, `relPhaseInf`, `dualFreqResp_eq_star_freqResp`, `sign_relPhaseInf_eventually_atTop`, `strictAntiOn_norm_dualFreqResp_of_*`, `strictMonoOn_norm_dualFreqResp_of_*`, `tendsto_perpendicular_entry_atTop`, `tendsto_parallel_entry_atTop`, `highFreq_quadrant_signs` |
| Sec. 5 (Case Studies 1–2, Figs. 5–7) | [`CaseStudies.lean`](Papers/arxiv_2503_23805/CaseStudies.lean) | `case1Denom_hurwitz`, `case1_gains_and_phases`, `case1_deltaTau_values`, `case1_realAxis_crossing`, `case1_qualitative_nyquist`, `case2Denom_hurwitz`, `case2_parameters`, `case2_fullFreqResp_re_im`, `case2_qualitative_nyquist` |
| Source discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2503_23805/Errata.lean) | `prop3_zero_counterexample`, `thm2_zero_counterexample`, `thm2_two_mul_lt_counterexample`, `thm2_eq_two_mul_counterexample`, `thm4_zero_counterexample`, `thm4_reversed_orientation_counterexamples`, `thm4_eq_two_mul_counterexample` |
| Public root export | [`../arxiv_2503_23805.lean`](Papers/arxiv_2503_23805/) | Exports all submodules under `Papers.arxiv_2503_23805` |
