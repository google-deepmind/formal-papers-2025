# Fast and Explicit European Option Pricing Under Tempered Stable Processes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaetano Agazzotti and Jean-Philippe Aguilar, *"Fast and explicit European option pricing under tempered stable processes"* (`arXiv:2510.01211v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero external megatheorems, and zero open-conjecture axioms.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled preprint of Gaetano Agazzotti and Jean-Philippe Aguilar, *"Fast and explicit European option pricing under tempered stable processes"* (`arXiv:2510.01211v2`), together with the sharp amended statements and concrete counterexample theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_01211`. All discrepancies are minor and repairable; every downstream pricing formula is proved in its amended form.

---

### Section 2: Tempered Stable Distributions

1. **Bilateral Gamma characteristic function denominator typo** (Section 2.4, Eq. (12)):
   - **Printed**: The negative-jump factor in the bilateral Gamma characteristic function prints $(\lambda_+ + \mathrm{i} u)^{-\alpha_-}$ instead of $(\lambda_- + \mathrm{i} u)^{-\alpha_-}$.
   - **Formalization**: Replace $\lambda_+ + \mathrm{i} u$ by $\lambda_- + \mathrm{i} u$ (`Papers.arxiv_2510_01211.charFun_bgMeasure`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.charFun_bgMeasure_ne_source_typo` (`Distributions.lean`), verified at $(\alpha_+, \lambda_+, \alpha_-, \lambda_-, u) = (1, 2, 1, 1, 1)$.

---

### Section 3: Series Representations for Tempered Stable Densities

2. **Characteristic vector arithmetic typo in Example 1** (Section 3.1, Example 1):
   - **Printed**: Example 1 states $\bm{\Delta} = (3, 2, -5)^\top$ for the displayed matrix pair $(U, D)$.
   - **Formalization**: The column-sum difference $\sum_i U_{i,k} - \sum_j D_{j,k}$ equals $(3, 1, -5)^\top$, since $\Delta_2 = (0 + 3 - 1) - (0 + 1) = 1$ (`Papers.arxiv_2510_01211.example_mbCharVec`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.example_mbCharVec_ne_source_typo` (`MellinBarnes.lean`).

3. **Omitted $x^{-1}$ prefactor in Remark 4** (Section 3.3, Remark 4):
   - **Printed**: $f_{\mathrm{TS}_+}(x) = e^{-\lambda x + a \lambda^\beta} \mathrm{F}_\beta(a x^{-\beta})$ for $x > 0$.
   - **Formalization**: The density carries an extra $x^{-1}$ factor, $f_{\mathrm{TS}_+}(x) = x^{-1} e^{-\lambda x + a \lambda^\beta} \mathrm{F}_\beta(a x^{-\beta})$ (`Papers.arxiv_2510_01211.tsPlusDensity_eq_mainardiWrightF`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.tsPlusDensity_ne_mainardiWrightF_without_inv_x` (`OneSidedSeries.lean`).

4. **Assumption 1 irrationality alone does not exclude integer pole collisions** (Section 3.3, Assumption 1):
   - **Printed**: Assumption 1 assumes only that $\beta_+, \beta_- \in (0, 1) \setminus \mathbb{Q}$ are each irrational, whereas the residue expansion of Proposition 3.4 (and Propositions 4.3–4.5) requires $n_2 \beta_+ + n_3 \beta_- \notin \mathbb{Z}$ for all $(n_2, n_3) \in \mathbb{N}^2 \setminus \{(0, 0)\}$ (and a Diophantine lower bound for unconditional convergence over $\mathbb{N}^3$).
   - **Formalization**: Formalize the sharp non-resonance condition `IsNonResonantBetaPair βPos βNeg` (for iterated series) and `IsDiophantineBetaPair βPos βNeg` (for unconditional triple series over $\mathbb{N}^3$).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.exists_isIrrationalBetaPair_not_isNonResonant` (`DoubleSidedTripleSeries.lean`), witnessed by $\beta_+ = \sqrt{2} - 1$ and $\beta_- = 2 - \sqrt{2}$ where $\beta_+ + \beta_- = 1 \in \mathbb{Z}$.

5. **Indeterminate $\Gamma(n_1 - \beta_- n_3)/\Gamma(-\beta_- n_3)$ on the $n_3 = 0$ boundary slice in Proposition 3.4** (Section 3.3, double-sided TS density series):
   - **Printed**: Proposition 3.4 writes $\Gamma(n_1 - \beta_- n_3)/\Gamma(-\beta_- n_3)$ in $d_{\bm{n}}^{(1)}$ without noting that at $n_3 = 0$ this is an indeterminate ratio requiring the Pochhammer continuation $(-\beta_- n_3)_{n_1} = \delta_{n_1, 0}$.
   - **Formalization**: Express the factor uniformly via `(ascPochhammer ℝ n₁).eval (-βNeg * n₃)` (`tsDensityCoeffOne`, matching the Gamma ratio for $n_3 \ge 1$ by `tsDensityCoeffOne_eq_gamma_ratio_of_pos`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.tsDensityCoeffOne_literal_source_slice_n3_zero_eq_zero` (`DoubleSidedTripleSeries.lean`).

6. **Omitted `/2` factors in the pole coordinates `(P1)` and `(P2)` of Proposition 3.4** (Section 3.3, proof of Proposition 3.4):
   - **Printed**: The $s_3$ pole coordinates print $-n_1 + \beta_+ n_2 + \beta_- n_3$ and $-1 - n_1 - \beta_+ n_2 - \beta_- n_3$ without dividing $\beta_\pm n_{2,3}$ by $2$.
   - **Formalization**: The solutions of the triangular system $(U_{\mathrm{TS}}\bm{s} + \bm{u}_{\mathrm{TS}})_I = -\bm{n}$ carry $\beta_+ n_2 / 2$ and $\beta_- n_3 / 2$.
   - **Counterexample theorems**: `Papers.arxiv_2510_01211.tsDensity_P1_source_missing_half_ne_root` and `Papers.arxiv_2510_01211.tsDensity_P2_source_missing_half_ne_root` (`DoubleSidedTripleSeries.lean`).

---

### Section 4 & Appendix B: Double-Sided Option Pricing

7. **Exponent sign discrepancy in the proof of Proposition 4.1** (Section 4.2.1, tail-integral identity in the proof of Proposition 4.1):
   - **Printed**: The tail integral over $(-k, \infty)$ is printed with positive exponent $+(s_1 + s_2)/2 + s_3 + s_4$ on $(-k)$ instead of $-(s_1 + s_2)/2 - s_3 - s_4$.
   - **Formalization**: Use $(-k)^{-(s_1 + s_2)/2 - s_3 - s_4}$ (`Papers.arxiv_2510_01211.tsCNPrice_eq_mellinBarnesIntegral`).
   - **Counterexample theorems**: `Papers.arxiv_2510_01211.integral_Ioi_cpow_eq_neg_sign_ne_source_typo` and `Papers.arxiv_2510_01211.tsCNPrice_mellinBarnes_ne_source_positive_exp` (`OptionPricingMellin.lean`).

8. **Reversed moneyness inequality in Remark 6 prose** (Section 4.2.2, Remark 6):
   - **Printed**: The prose states that $k > 0$ corresponds to $S_0 e^{(r - q + \zeta) T} < K$.
   - **Formalization**: $k > 0 \iff S_0 e^{(r - q + \zeta) T} > K$ (`Papers.arxiv_2510_01211.logForwardMoneyness_pos_iff`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.exists_logForwardMoneyness_pos_spot_gt` (`OptionPricingSeries.lean`).

9. **Unflipped scale powers $(a_+ T)^{n_2} (a_- T)^{n_3}$ in Remarks 6 and 7** (Section 4.2.2, Remarks 6 and 7):
   - **Printed**: Remarks 6 and 7 flip $\beta_+ \leftrightarrow \beta_-$ inside $\widetilde{c}_{\bm{n}}$ while keeping $(a_+ T)^{n_2} (a_- T)^{n_3}$ unflipped.
   - **Formalization**: Flip the scale powers as well to $(a_- T)^{n_2} (a_+ T)^{n_3}$ (`tsCNPrice_pos_moneyness_eq_tsum_triple`, `tsANPrice_pos_moneyness_eq_tsum_triple`).
   - **Disproof theorem**: `Papers.arxiv_2510_01211.tsCNPrice_pos_moneyness_ne_source_unflipped` (`OptionPricingSeries.lean`).

10. **Sign discrepancy on $\zeta$ in Appendix B.4 ($S_4^{\mathrm{AN}}$)** (Appendix B.4):
    - **Printed**: The fourth-pole sum for AN options is printed as $K e^{k + (\zeta - r) T}$.
    - **Formalization**: The sum evaluates to $K e^{k - (\zeta + r) T}$ (`Papers.arxiv_2510_01211.hasSum_tsOption_AN_S4_triple`, matching Proposition 4.4).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.tsOption_AN_S4_ne_source_plus_zeta` (`OptionPricingSeries.lean`).

11. **Duplicate outer $(-1)^{n_1} / n_1!$ factor in Propositions 4.4–4.5, Remark 7, and Sections 5.1–5.2** (Section 4.2.2 Proposition 4.4 and Remark 7; Section 4.3 Proposition 4.5; Section 5.1 KoBoL European call series; Section 5.2 CGMY European call series):
    - **Printed**: These formulas print $\frac{(-1)^{n_1 + n_2 + n_3}}{n_1! n_2! n_3!}$ (or $\frac{(-1)^{n_1}}{n_1! n_2! n_3!}$ in the Section 5.2 CGMY European call series) outside $c_{\bm{n}}$ / $c_{\mathrm{EUR},\bm{n}}$, even though the Section 4.2.2 total coefficient definition $c_{\bm{n}}$ already multiplies $c_{\bm{n}}^{(1)} + c_{\bm{n}}^{(2)}$ by $(-1)^{n_1}/n_1!$ and leaves $c_{\bm{n}}^{(3)}$ unmultiplied (as correctly written in Proposition 4.3).
    - **Formalization**: Omit the duplicate outer $(-1)^{n_1}/n_1!$ factor so the outer weight is $\frac{(-1)^{n_2 + n_3}}{n_2! n_3!}$ (`tsANPrice_eq_tsum_triple`, `tsEURPrice_eq_tsum_triple`, `kobolEURPrice_eq_tsum_triple`, `cgmyEURPrice_eq_tsum_triple`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.tsOptionCoeff_extra_inv_factorial_ne` (`OptionPricingTripleSeries.lean`), showing the extra factor corrupts the $n_1$-sum already on the $(n_2, n_3) = (0, 1)$ fiber for every $0 < \beta_- < 1$ and $0 < x_2 < \underline{\lambda}$.

12. **Sign discrepancy $+ e^{\gamma T}$ in Proposition 4.5 and Sections 5.1–5.2** (Section 4.3 Proposition 4.5 TS European call series; Section 5.1 KoBoL European call series; Section 5.2 CGMY European call series):
    - **Printed**: $C_{\mathrm{EUR}} = K e^{-r T}\bigl[e^{k - \zeta T} - 1 + e^{\gamma T} \sum_{\bm{n}} \cdots\bigr]$.
    - **Formalization**: Subtracting Proposition 4.3 from Proposition 4.4 gives $- e^{\gamma T}$, i.e. $K e^{-r T}\bigl[e^{k - \zeta T} - 1 - e^{\gamma T} \sum_{\bm{n}} \cdots\bigr]$.
    - **Counterexample theorems**: `Papers.arxiv_2510_01211.tsEURPrice_eq_tsum_iterated_ne_source_plus_sign` (`OptionPricingSeries.lean`), `Papers.arxiv_2510_01211.kobolEURPrice_eq_tsum_ne_source_plus_sign` and `Papers.arxiv_2510_01211.cgmyEURPrice_eq_tsum_ne_source_plus_sign` (`ParticularCases.lean`).

---

### Section 5 & Appendix C: Bilateral Gamma and Variance Gamma

*(Note: in the arXiv source `main.tex`, `sections/6_particular_cases.tex` is compiled as Section 5 and `sections/5_option_pricing_one_sided_ts.tex` as Section 6; all section and proposition numbers below follow the compiled PDF.)*

13. **Omitted maturity factor $T$ in Bilateral Gamma formulas** (Section 5.3: Proposition 5.1 Mellin–Barnes pricing formulas, Eq. (108) series coefficients $c_n^{\mathrm{BG}}$, and Remark 8 ATM formula):
    - **Printed**: $\lambda_+^{s_1 - s_2 - \underline{\alpha}}$ (Proposition 5.1, CN call) and $(\lambda_+ - 1)^{s_1 - s_2 - \underline{\alpha}}$ (Proposition 5.1, AN call) instead of $\lambda_+^{s_1 - s_2 - \underline{\alpha} T}$ and $(\lambda_+ - 1)^{s_1 - s_2 - \underline{\alpha} T}$, $x_2^{-n - 2\underline{\alpha}}$ instead of $x_2^{-n - 2\underline{\alpha} T}$ (Eq. (108), coefficient $c_n^{\mathrm{BG},(1)}$), and $e^{-\zeta_{\mathrm{BG}}}$ instead of $e^{-\zeta_{\mathrm{BG}} T}$ in Remark 8 (note that Proposition 5.2 already prints $e^{-\zeta_{\mathrm{BG}} T}$).
    - **Formalization**: Restore the maturity scaling $T$ in these exponents (`bgCNPrice_eq_mellinBarnesIntegral`, `bgANPrice_eq_mellinBarnesIntegral`, `bgCNPrice_eq_tsum`, `bgANPrice_eq_tsum`, `bgEURPrice_atm`).
    - **Counterexample theorems**: `Papers.arxiv_2510_01211.bgCNPrice_mellinBarnes_ne_source_omitted_T` (`BilateralGamma.lean`), `Papers.arxiv_2510_01211.bgCNPrice_ne_source_omitted_T_coeff`, and `Papers.arxiv_2510_01211.bgEURPrice_atm_ne_source_omitted_T_zeta` (`BilateralGammaATM.lean`).

14. **Unstated non-resonance hypothesis in Proposition 5.2** (Section 5.3, Bilateral Gamma CN and AN call series):
    - **Printed**: Proposition 5.2 omits the requirement that $\alpha_+ T \notin \mathbb{N}_{\ge 1}$ and $2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$, at which the Gamma poles in `bgMultiplier`, `bgCoeffOne`, and `bgCoeffTwo` collide and the series representation breaks down.
    - **Formalization**: State explicit non-resonance hypotheses `∀ m : ℕ, 1 ≤ m → αPos * T ≠ m` and `∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m` (`bgCNPrice_eq_tsum`, `bgANPrice_eq_tsum`; see also `bgEURPrice_eq_bgANPrice_sub` for the European call payoff decomposition).
    - **Counterexample theorems**: `Papers.arxiv_2510_01211.bgCNPrice_resonant_alpha_pos_T_eq_one` and `Papers.arxiv_2510_01211.bgCNPrice_resonant_two_alpha_under_T_eq_one` (`BilateralGammaATM.lean`).

15. **Gamma ratio identity typo in Appendix C** (Appendix C):
    - **Printed**: $\Gamma(-\alpha_+) / \Gamma(1 - \alpha_+) = -\alpha_+$.
    - **Formalization**: $\Gamma(-\alpha_+) / \Gamma(1 - \alpha_+) = -1 / \alpha_+$.
    - **Disproof theorem**: `Papers.arxiv_2510_01211.Gamma_neg_div_Gamma_one_sub_ne_neg` (`BilateralGammaATM.lean`).

16. **Hypergeometric argument typo in Symmetric Variance Gamma reduction** (Section 5.4, reduction of $h(x)$):
    - **Printed**: The ${}_2F_1$ argument in the symmetric VG reduction of $h(x)$ prints $x / \lambda$ instead of $x / (2 \lambda)$.
    - **Formalization**: Use $x / (2 \lambda)$ (`Papers.arxiv_2510_01211.svgHyperH_eq`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.bgHyperH_svg_ne_source_typo` (`VarianceGamma.lean`).

17. **Index shift in the ATM Symmetric Variance Gamma series** (Section 5.4, simplified ATM sVG series):
    - **Printed**: $\frac{K e^{-r T}}{2\Gamma(T/\nu)} \sum_{n=0}^\infty \frac{\Gamma((n + 1)/2 + T / \nu)}{\Gamma(n / 2 + 1)} (\sigma \sqrt{\nu/2})^n$, disagreeing with the ATM price already for $T / \nu = 1$.
    - **Formalization**: Start the series at $m = 1$ (equivalently shift $n \mapsto n + 1$ over $n \in \mathbb{N}$), yielding $\frac{K e^{-r T}}{2\Gamma(T/\nu)} \sum_{n=0}^\infty \frac{\Gamma((n + 1)/2 + T/\nu)}{\Gamma((n + 1)/2 + 1)} (\sigma \sqrt{\nu/2})^{n+1} = \frac{K e^{-r T}}{2\Gamma(T/\nu)} \sum_{m=1}^\infty \frac{\Gamma(m/2 + T/\nu)}{\Gamma(m/2 + 1)} (\sigma \sqrt{\nu/2})^m$, matching Aguilar (2020) (`Papers.arxiv_2510_01211.svgEURPrice_atm_eq_tsum`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.svgEURPrice_atm_ne_source_eq_6_20` (`VarianceGamma.lean`).

---

### Section 6: Spectrally One-Sided Tempered Stable Option Pricing

18. **Sign and shift error in the one-sided compensator $\zeta_{\mathrm{TS}_-}$** (Section 6, introduction):
    - **Printed**: $\zeta_{\mathrm{TS}_-} = -a ((\lambda - 1)^\beta - \lambda^\beta)$.
    - **Formalization**: $\zeta_{\mathrm{TS}_-} = +a ((\lambda + 1)^\beta - \lambda^\beta)$ (`Papers.arxiv_2510_01211.tsMinusCompensator`).
    - **Counterexample theorems**: `Papers.arxiv_2510_01211.tsMinusCompensator_ne_source_typo` and `Papers.arxiv_2510_01211.neg_log_integral_exp_tsMinusMeasure_ne_source_typo` (`OneSidedPricingMellin.lean`).

19. **Denominator matrix typo in Proposition 6.1** (Section 6.1, one-sided negative TS CN/AN Mellin–Barnes pricing formulas):
    - **Printed**: $\bm{\Gamma}^\pi[U^- \bm{s} \mid U^- \bm{s}]$ instead of $\bm{\Gamma}^\pi[U^- \bm{s} \mid D^- \bm{s}]$.
    - **Formalization**: Use $D^-$ in the denominator (`Papers.arxiv_2510_01211.tsMinusCNPrice_eq_mellinBarnesIntegral`).
    - **Counterexample theorems**: `Papers.arxiv_2510_01211.tsMinusCNPrice_source_denom_typo_ne` and `Papers.arxiv_2510_01211.not_integrable_tsMinusCNPrice_source_denom_typo` (`OneSidedPricingMellin.lean`).

20. **Sign typo in the domain of $c_n^-(x_1; x_2)$** (Section 6.2, definition of $c_n^-$ before Proposition 6.2):
    - **Printed**: $(x_1, x_2) \in (-\infty, 0) \times (0, +\infty)$, where $x_1 x_2 < 0$ falls outside the real convergence domain of $\Gamma_{\mathrm{inc}}(-n \beta, x_1 x_2)$ (whereas Proposition 6.2 applies $c_n^-$ to $x_1 = k > 0$).
    - **Formalization**: Restrict to $(x_1, x_2) \in (0, +\infty) \times (0, +\infty)$ (`Papers.arxiv_2510_01211.tsMinusCNPrice_eq_tsum`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.tsMinusCoeff_source_domain_degenerate` (`OneSidedPricingSeries.lean`).

21. **Spurious $\Gamma(-n_1 \beta)$ denominator in the Proposition 6.2 proof** (Section 6.2, proof of Proposition 6.2):
    - **Printed**: The inner $n_2$-residue sum includes an extra denominator $\Gamma(-n_1 \beta)$ when evaluating $\Gamma_{\mathrm{inc}}(-n_1 \beta, k \lambda)$.
    - **Formalization**: Omit the spurious $\Gamma(-n_1 \beta)$ denominator (`Papers.arxiv_2510_01211.tsMinus_upperIncompleteGamma_eq_gamma_sub_tsum`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.tsMinusCoeff_residue_source_typo_ne` (`OneSidedPricingSeries.lean`).

---

### Appendix D: Gil-Pelaez Formula

22. **Missing real part in Appendix D** (Appendix D, Gil-Pelaez inversion equations):
    - **Printed**: The Fourier-inversion integral omits $\mathrm{Re}[\,\cdot\,]$ around $\frac{e^{-\mathrm{i} u b} \varphi_X(u)}{\mathrm{i} u}$; without $\mathrm{Re}$, the imaginary part behaves as $-1/u$ near $u = 0^+$ and is not Lebesgue integrable on $(0, \infty)$ for any probability measure.
    - **Formalization**: Take $\mathrm{Re}$ inside the integral (`Papers.arxiv_2510_01211.tsEURPrice_eq_gilPelaez`).
    - **Disproof theorem**: `Papers.arxiv_2510_01211.not_integrableOn_gilPelaez_complex` (`GilPelaez.lean`).

## Source & Attribution

- **Title**: *Fast and explicit European option pricing under tempered stable processes*
- **Author(s)**: Gaetano Agazzotti, Jean-Philippe Aguilar
- **Copyright**: Copyright © 2026 Gaetano Agazzotti, Jean-Philippe Aguilar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01211 (`arXiv:2510.01211v2`); arXiv q-fin.CP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

Every mathematical definition, proposition, corollary, remark, example, and appendix derivation in the compiled preprint (`arXiv:2510.01211v2`, Sections 2–6 and Appendices A–D) is formalized inside `namespace Papers.arxiv_2510_01211` and exported by `Papers/arxiv_2510_01211.lean`:

- **Section 2 & Appendix A** (Tempered stable distributions, Lévy–Khintchine characteristic functions, bilateral Gamma, KoBoL, CGMY, and Variance Gamma): `OneSidedDistributions.lean`, `Distributions.lean`.
- **Section 3** (Multidimensional Mellin–Barnes integrals, characteristic vector, density integral representations, one-sided Mainardi–Wright series, double-sided iterated and unconditional triple series, Corollary 1): `MellinBarnes.lean`, `OneSidedMellin.lean`, `OneSidedSeries.lean`, `DoubleSidedDensity.lean`, `DoubleSidedSeries.lean`, `DoubleSidedTripleSeries.lean`.
- **Section 4 & Appendix B** (Risk-neutral martingale pricing framework, CN/AN/EUR payoffs, 4D Mellin–Barnes representations, residue coefficients, analytic continuation on the $n_1$-fiber, iterated and unconditional triple pricing series for $k < 0$ and $k > 0$): `PricingFramework.lean`, `OptionPricingMellin.lean`, `OptionPricingCoeffs.lean`, `OptionPricingFiberHolomorphy.lean`, `OptionPricingFiberAC.lean`, `OptionPricingSeries.lean`, `OptionPricingTripleSeries.lean`.
- **Section 5 & Appendix C** (Particular cases: KoBoL, CGMY, Bilateral Gamma Mellin–Barnes and 1D hypergeometric pricing series with ATM limit, Appendix C Küchler–Tappe bridge, and Symmetric Variance Gamma reduction): `ParticularCases.lean`, `BilateralGamma.lean`, `BilateralGammaSeries.lean`, `BilateralGammaATM.lean`, `VarianceGamma.lean`.
- **Section 6** (Spectrally negative one-sided tempered stable pricing: compensator, 2D Mellin–Barnes integrals, and 1D incomplete-Gamma series for CN, AN, and EUR calls): `OneSidedPricingMellin.lean`, `OneSidedPricingSeries.lean`.
- **Appendix D** (Gil-Pelaez Fourier inversion for European calls): `GilPelaez.lean`.
- **Sections 7–8** (Empirical numerical study and conclusion): Section 7 reports Python/PROJ timing and precision benchmarks (plots and tables) without new mathematical theorems; the parameter-admissibility check for the Section 7.1 benchmark parameter set is formalized in `ParticularCases.lean` (`numerical_benchmark_params_admissible`). Section 8 consists of concluding discussion and future directions with no mathematical claims.

Several minor repairable typographical and sign/scaling discrepancies in `arXiv:2510.01211v2` were identified during formalization. Each is documented with a verified counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

| Module (`Papers/arxiv_2510_01211/`) | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `OneSidedDistributions.lean` | Sec. 2.2.1, App. A.1 | `tsPlusMeasure`, `tsMinusMeasure`, `tsPlusDensity`, `charFun_tsPlusMeasure`, `charFun_tsMinusMeasure_eq_levyKhintchine`, `integral_cos_sub_one_mul_rpow_exp_le`, `integral_Ioi_exp_neg_mul_tsPlusDensity` |
| `Distributions.lean` | Sec. 2.2.2–2.4, Prop. 2.1 | `tsMeasure`, `tsProcess`, `tsDensity`, `charFun_tsMeasure`, `kobolMeasure`, `cgmyMeasure`, `bgMeasure`, `vgMeasure` |
| `PricingFramework.lean` | Sec. 4.1 (digital option definitions) | `tsLamSum`, `tsGammaParam`, `IsMartingaleAdmissibleLamPos`, `tsCompensator`, `tsCNPrice`, `tsANPrice`, `tsEURPrice` |
| `GilPelaez.lean` | App. D | `tiltedMeasure`, `tsEURPrice_eq_gilPelaez`, `not_integrableOn_gilPelaez_complex` |
| `MellinBarnes.lean` | Sec. 3.1, Ex. 1 | `gammaProdRatio`, `multiVerticalIntegral`, `mellinBarnesIntegral`, `mbCharVec`, `mbAdmissibleHalfSpace` |
| `OneSidedMellin.lean` | Sec. 3.2, Prop. 3.1 | `tsOneSidedScale`, `tsPlusDensity_eq_mellinBarnesIntegral` |
| `OneSidedSeries.lean` | Sec. 3.3, Prop. 3.3, Rem. 4 | `mainardiWrightF`, `hasSum_tsPlusDensity_series`, `tsPlusDensity_eq_tsum`, `tsPlusDensity_eq_mainardiWrightF` |
| `DoubleSidedDensity.lean` | Sec. 3.2–3.3, Prop. 3.2, Assum. 1 | `tsDensity_eq_mellinBarnesIntegral`, `IsNonResonantBetaPair`, `IsDiophantineBetaPair`, `tsDensityCoeffOne`, `tsDensityCoeffTwo`, `tsDensitySeriesTerm` |
| `DoubleSidedSeries.lean` | Sec. 3.3, Prop. 3.4 (iterated) | `hasSum_tsDensity_iterated_series`, `tsDensity_eq_tsum_iterated` |
| `DoubleSidedTripleSeries.lean` | Sec. 3.3, Prop. 3.4 (triple), Cor. 1 | `summable_tsDensity_triple_series`, `hasSum_tsDensity_triple_series`, `tsDensity_eq_tsum_triple`, `tsDensity_neg_eq_tsum_triple` |
| `OptionPricingMellin.lean` | Sec. 4.2.1, Props. 4.1–4.2 | `tsCNPrice_eq_mellinBarnesIntegral`, `tsANPrice_eq_mellinBarnesIntegral` |
| `OptionPricingCoeffs.lean` | Sec. 4.2.2 (series coefficients $c_{\bm{n}}^{(1)}, c_{\bm{n}}^{(2)}, c_{\bm{n}}^{(3)}, c_{\bm{n}}$), App. B.1–B.3 | `tsOptionCoeffOne`, `tsOptionCoeffTwo`, `tsOptionCoeffThree`, `tsOptionCoeff`, `hasSum_tsOption_S4_triple` |
| `OptionPricingFiberHolomorphy.lean` | Sec. 4.2.2 analyticity | `fiberAnalyticDomain`, `analyticOnNhd_tsum_tsOptionFiber`, `analyticOnNhd_laplaceTailFiber` |
| `OptionPricingFiberAC.lean` | Sec. 4.2.2 $n_1$-fiber summation | `hasSum_tsOptionCoeff_n1` |
| `OptionPricingSeries.lean` | Sec. 4.2.2–4.3, Props. 4.3–4.5, Rems. 6–7, App. B.4 | `tsOptionSeriesTerm`, `tsOptionEURCoeff`, `tsCNPrice_eq_tsum_iterated`, `tsANPrice_eq_tsum_iterated`, `tsEURPrice_eq_tsum_iterated` ($k < 0$ & $k > 0$) |
| `OptionPricingTripleSeries.lean` | Sec. 4.2.2–4.3, Props. 4.3–4.5, Rems. 6–7 (triple) | `summable_tsOptionSeries_triple`, `tsCNPrice_eq_tsum_triple`, `tsANPrice_eq_tsum_triple`, `tsEURPrice_eq_tsum_triple` ($k < 0$ & $k > 0$) |
| `ParticularCases.lean` | Sec. 5.1–5.2, Sec. 7.1 | `kobolEURPrice_eq_tsum_triple`, `cgmyEURPrice_eq_tsum_triple`, `ts_pricing_joint_domain_witness`, `numerical_benchmark_params_admissible` |
| `BilateralGamma.lean` | Sec. 5.3, Prop. 5.1 | `tsDensity_zero_beta_eq_whittakerW`, `tsDensity_zero_beta_eq_mellinBarnes`, `bgCNPrice_eq_mellinBarnesIntegral` |
| `BilateralGammaSeries.lean` | Sec. 5.3, Prop. 5.2, Rem. 8 | `bgCNPrice_eq_tsum`, `bgANPrice_eq_tsum`, `bgEURPrice_atm` |
| `BilateralGammaATM.lean` | Sec. 5.3 (discrepancy witnesses), App. C | `kuchlerTappe_atm_cn_eq_one_sub_bgHyperH`, `bgCNPrice_atm_eq_kuchlerTappe`, `bgCNPrice_ne_source_omitted_T_coeff`, `bg_series_joint_domain_witness` |
| `VarianceGamma.lean` | Sec. 5.4 (Symmetric VG parameters and ATM series) | `svgHyperH_eq`, `svgEURPrice_atm`, `svgEURPrice_atm_eq_tsum`, `svg_joint_domain_witness` |
| `OneSidedPricingMellin.lean` | Sec. 6.1, Prop. 6.1 | `tsMinusCompensator`, `tsMinusCNPrice_eq_mellinBarnesIntegral`, `tsMinusANPrice_eq_mellinBarnesIntegral` |
| `OneSidedPricingSeries.lean` | Sec. 6.2, Prop. 6.2 | `tsMinusCoeff`, `tsMinusCNPrice_eq_tsum`, `tsMinusANPrice_eq_tsum`, `tsMinusEURPrice_eq_tsum`, `tsMinus_joint_domain_witness` |

## Upstream Reusable Mathematical Libraries

Reusable paper-independent special-function results supporting this formalization live in `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.AnalyticIncompleteGamma` (power-series analytic continuation of $\gamma(s, x)$ for $s \notin -\mathbb{N}$ and Euler complement identity)
- `PaperLib.Analysis.SpecialFunctions.MellinBarnesShift` (vertical Mellin–Barnes contour shifting across Gamma poles)
- `PaperLib.Analysis.SpecialFunctions.Whittaker`, `PaperLib.Analysis.SpecialFunctions.WhittakerMellin`, and `PaperLib.Analysis.SpecialFunctions.WhittakerConnection` (Whittaker $W_{\kappa,\mu}$ integral representations and Kummer connection identities)
