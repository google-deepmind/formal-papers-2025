# Secrecy Analysis of Pinching-Antenna Systems (`arXiv:2503.18322v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations in Badarneh et al., *Secrecy Analysis of Pinching-Antenna Systems* (`arXiv:2503.18322v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and integration-domain conventions identified in the compiled LaTeX source `PinchingSecrecy.tex` (`arXiv:2503.18322v2`) during Lean 4 formalization, together with the amended theorems and machine-checked counterexamples.

### 1. Strictly Positive Secrecy Capacity Formulas (`PinchingSecrecy.tex`, Section III.B, Equations (14)–(15))

- **Source statement**: In Section III.B (`PinchingSecrecy.tex`, lines 271–279), the preprint writes:
  $$\mathcal{P}^{\text{SPSC}} = \frac{2\eta \overline{\gamma}_{M}}{D_{y_M}}\int_{\gamma_{{L_{1}}}}^{\gamma_{{U_{1}}}} \frac{1}{\gamma_M^2 \sqrt{\frac{\eta \overline{\gamma}_{M}}{\gamma_M } - h^2}}\, \mathrm{d}\gamma_M - \frac{2\eta \overline{\gamma}_{M}}{D_{y_M} D_{y_E}}\int_{\gamma_{{L_{2}}}}^{\gamma_{{U_{2}}}} \frac{\sqrt{\frac{\eta \overline{\gamma}_{E}}{\gamma_M} - h^2}}{\gamma_M^2 \sqrt{\frac{\eta \overline{\gamma}_{M}}{\gamma_M } - h^2}} \, \mathrm{d}\gamma_M$$
  and rewrites the first integral in equation (15) as $F_{\Gamma_M}(\gamma_{U_1}) - F_{\Gamma_M}(\gamma_{L_1})$.
- **Note**: Two algebraic terms are misstated when substituting $F_{\Gamma_E}(\gamma_M)$ from equation (6) into equation (13):
  1. In Case 1 ($\gamma_M \ge \eta \overline{\gamma}_E / h^2$, where $F_{\Gamma_E}(\gamma_M) = 1$), the integrand is $f_{\Gamma_M}(\gamma_M)$ from equation (5), which carries the prefactor $\frac{\eta \overline{\gamma}_M}{D_{y_M}}$ rather than $\frac{2\eta \overline{\gamma}_M}{D_{y_M}}$ (as equation (15) itself reflects when identifying that integral with $F_{\Gamma_M}(\gamma_{U_1}) - F_{\Gamma_M}(\gamma_{L_1})$).
  2. In Case 2 ($\gamma_{L_2} \le \gamma_M \le \gamma_{U_2}$), $F_{\Gamma_E}(\gamma_M) = 1 - \frac{2}{D_{y_E}}\sqrt{\frac{\eta \overline{\gamma}_E}{\gamma_M} - h^2}$ has a leading term $+1$, which contributes $+\int_{\gamma_{L_2}}^{\gamma_{U_2}} f_{\Gamma_M}(\gamma_M)\,\mathrm{d}\gamma_M = F_{\Gamma_M}(\gamma_{U_2}) - F_{\Gamma_M}(\gamma_{L_2})$ (when $\gamma_{L_2} \le \gamma_{U_2}$); this term was omitted from equations (14) and (15).
- **Counterexample**: Under the symmetric parameters $\eta = 1$, $\overline{\gamma}_M = \overline{\gamma}_E = 1$, $h = 1$, and $D_{y_M} = D_{y_E} = 2$ (where Section IV, line 328 explicitly notes that $\mathcal{P}^{\text{SPSC}} = 0.5$), we have $\gamma_{L_1} = \gamma_{U_1} = 1$, $\gamma_{L_2} = 1/2$, and $\gamma_{U_2} = 1$. The unamended formula `paperRawSpscEq15` evaluates to $-1/2$, whereas the true probability `strictlyPositiveSecrecyProb` evaluates to $+1/2$.
- **Lean formalization**:
  - Repaired integral and CDF formulas: `Papers.arxiv_2503_18322.strictlyPositiveSecrecyProb_eq_closedForm_integral` and `Papers.arxiv_2503_18322.strictlyPositiveSecrecyProb_eq_cdf_form` in `Papers/arxiv-2503.18322/StrictlyPositiveSecrecy.lean`.
  - Symmetric benchmark and counterexample: `Papers.arxiv_2503_18322.strictlyPositiveSecrecyProb_eq_half_of_symmetric` and `Papers.arxiv_2503_18322.errata_spsc_formula_counterexample`.

### 2. Secrecy Outage Probability Derivation (`PinchingSecrecy.tex`, Section III.C, Equations (18)–(19))

- **Source statement**: In Section III.C (`PinchingSecrecy.tex`, lines 293–301), substituting $F_{\Gamma_M}(\Psi \gamma_E + \Psi - 1)$ into equation (17) is written as:
  $$\mathcal{P}^{\text{SOP}} = 1 - \int_{\gamma_{\min, E}}^{\gamma_{\max, E}} f_{\Gamma_E}(\gamma_E)\,\mathrm{d}\gamma_E + \int_{\gamma_{\min, E}}^{\gamma_{\max, E}} \left(\frac{2}{D_{y_M}} \sqrt{\frac{\eta \overline{\gamma}_{M}}{\Psi \gamma_E + \Psi - 1} - h^2}\right) f_{\Gamma_E}(\gamma_E)\,\mathrm{d}\gamma_E$$
  followed by canceling $1 - \int f_{\Gamma_E}(\gamma_E)\,\mathrm{d}\gamma_E = 0$ to obtain equation (19):
  $$\mathcal{P}^{\text{SOP}} = \frac{2\eta \overline{\gamma}_{E}}{D_{y_M} D_{y_E}}\int_{\gamma_{\min, E}}^{\gamma_{\max, E}} \frac{\sqrt{\frac{\eta \overline{\gamma}_{M}}{\Psi \gamma_E + \Psi - 1} - h^2}}{\gamma_E^2 \sqrt{\frac{\eta \overline{\gamma}_{E}}{\gamma_E } - h^2}}\,\mathrm{d}\gamma_E.$$
- **Note**: Two issues arise in this derivation:
  1. **Sign inversion**: On its support interval $[\gamma_{\min, M}, \gamma_{\max, M}]$, equation (6) defines $F_{\Gamma_M}(x) = 1 - \frac{2}{D_{y_M}}\sqrt{\frac{\eta \overline{\gamma}_M}{x} - h^2}$ with a minus sign, not a plus sign. Integrating $1 - g(\gamma_E)$ against the unit-mass density $f_{\Gamma_E}(\gamma_E)$ produces $1 - \int g(\gamma_E) f_{\Gamma_E}(\gamma_E)\,\mathrm{d}\gamma_E$ (so the unamended expression equals $1 - \mathcal{P}^{\text{SOP}}$ rather than $\mathcal{P}^{\text{SOP}}$).
  2. **Piecewise support saturation**: The square-root expression for $F_{\Gamma_M}(x)$ applies only when $x = \Psi \gamma_E + \Psi - 1 \in [\gamma_{\min, M}, \gamma_{\max, M}]$; for $x \le \gamma_{\min, M}$ we have $F_{\Gamma_M}(x) = 0$, and for $x \ge \gamma_{\max, M}$ (such as the high-eavesdropper-SNR regime $\overline{\gamma}_E \gg \overline{\gamma}_M$) we have $F_{\Gamma_M}(x) = 1$, whereas $\frac{\eta \overline{\gamma}_M}{x} - h^2 < 0$.
- **Counterexamples**:
  1. In the interior overlap regime at $\eta = 1$, $\overline{\gamma}_M = \overline{\gamma}_E = 1$, $h = 1$, $D_{y_M} = 4$, $D_{y_E} = 2$, $R_s = 0$ ($\Psi = 1$), the true outage probability is `secrecyOutageProb 1 1 1 1 4 2 0 = 3 / 4`, whereas the unamended equation (19) `paperRawSopEq19 1 1 1 1 4 2 0` evaluates to `1 / 4`.
  2. In the high-eavesdropper-SNR regime $\eta = 1$, $\overline{\gamma}_M = 1$, $\overline{\gamma}_E = 4$, $h = 1$, $D_{y_M} = D_{y_E} = 2$, $R_s = 0$, the true outage probability is `secrecyOutageProb 1 1 4 1 2 2 0 = 1`, whereas the unamended equation (19) evaluates to `0`.
- **Lean formalization**:
  - Boundary saturation and repaired interior closed-form formula: `Papers.arxiv_2503_18322.secrecyOutageProb_eq_zero_of_upper_le_snrMin`, `Papers.arxiv_2503_18322.secrecyOutageProb_eq_one_of_snrMax_le_lower`, and `Papers.arxiv_2503_18322.secrecyOutageProb_eq_one_sub_integral_of_interior` in `Papers/arxiv-2503.18322/SecrecyOutageProbability.lean`.
  - Counterexamples: `Papers.arxiv_2503_18322.errata_sop_formula_counterexample_interior` and `Papers.arxiv_2503_18322.errata_sop_formula_counterexample_high_eve`.

### 3. Integration Limit Convention in Average Secrecy Capacity (`PinchingSecrecy.tex`, Section III.A, Equations (10)–(11))

- **Formalization note**: In equations (10)–(11) (`PinchingSecrecy.tex`, lines 215–221), the inner integral over $\gamma_E$ is written with lower limit $\gamma_{\min, E} = \frac{\eta \overline{\gamma}_E}{h^2 + D_{y_E}^2/4}$ and upper limit $\min(\gamma_M, \gamma_{\max, E})$. Because this inner integral arises from restricting $(0, \gamma_M) \cap (\gamma_{\min, E}, \gamma_{\max, E})$, when $\gamma_M \le \gamma_{\min, E}$ the integration domain is empty and the integral equals $0$ (rather than reversing orientation as an oriented Riemann integral $\int_a^b$ with $b < a$). In `Papers/arxiv-2503.18322/AverageSecrecyCapacity.lean` (`avgSecrecyCapacity_eq_support_iterated` and `avgSecrecyCapacity_eq_closed_form`), this is represented directly via the Lebesgue set integral over `Set.Ioo snrMin_E (min γ_M snrMax_E)`, which is `∅` when `γ_M ≤ snrMin_E`.

## Source & Attribution

- **Title**: *Secrecy Analysis of Pinching-Antenna Systems*
- **Author(s)**: Osamah S. Badarneh, Hugerles S. Silva, Meysam Ghanbari, Yazan H. Al-Badarneh, Tamer M. Khattab, Mazen O. Hasna, Khalid A. Qaraqe
- **Copyright**: Copyright © 2026 Osamah S. Badarneh, Hugerles S. Silva, Meysam Ghanbari, Yazan H. Al-Badarneh, Tamer M. Khattab, Mazen O. Hasna, Khalid A. Qaraqe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18322 (`arXiv:2503.18322v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical results in Sections II–III and the analytical symmetric benchmark in Section IV of `PinchingSecrecy.tex` (`arXiv:2503.18322v2`):

1. **System Model & Channel Statistics (`Papers.arxiv_2503_18322.SystemModel`, Section II)**:
   - Three-dimensional Euclidean geometry (`EuclideanSpace ℝ (Fin 3)`) of the base station, dielectric waveguide feed point, pinching antenna, and planar destinations, together with free-space and guided wavelengths, reference path loss, and complex channel coefficients (`airChannelCoeff`, `waveguidePhaseShift`, `receivedSignal`).
   - Exact derivation of the closed-form instantaneous SNR cumulative distribution function `snrCdf` from the uniform transverse placement law `TauCeti.Probability.uniformMeasure (-D_y / 2) (D_y / 2)` (`uniformMeasure_alignedSnr_Iic`), proof that `snrCdf` satisfies `ProbabilityTheory.IsCdf` (`isCdf_snrCdf`), differentiation on the open support interval yielding the SNR probability density function `snrPdf` (`hasDerivAt_snrCdf`), and smooth longitudinal change-of-variables integration bridges (`setIntegral_Ioo_mul_snrPdf`, `setIntegral_Ioi_mul_snrPdf`, `setIntegral_Ioo_snrPdf`).

2. **Average Secrecy Capacity (`Papers.arxiv_2503_18322.AverageSecrecyCapacity`, Section III.A)**:
   - Instantaneous secrecy capacity `instSecrecyCapacity` and two-dimensional product-density expectation `avgSecrecyCapacity`.
   - Fubini iterated-integral reduction (`avgSecrecyCapacity_eq_iterated`), support-restricted iterated integral (`avgSecrecyCapacity_eq_support_iterated`), closed-form double integral (`avgSecrecyCapacity_eq_closed_form`), and nonnegativity / upper bound / zero-regime results.

3. **Strictly Positive Secrecy Capacity (`Papers.arxiv_2503_18322.StrictlyPositiveSecrecy`, Section III.B & Section IV)**:
   - Definition `strictlyPositiveSecrecyProb`, probability bounds in `[0, 1]`, support restriction, and three-regime overlap decomposition (`strictlyPositiveSecrecyProb_eq_closedForm_integral`, `strictlyPositiveSecrecyProb_eq_cdf_form`) repairing two algebraic omissions in equations (14)–(15) of the preprint.
   - Exact verification of the Section IV symmetric benchmark (`strictlyPositiveSecrecyProb_eq_half_of_symmetric`: $\mathcal{P}^{\mathrm{SPSC}} = 1/2$ when $\bar{\gamma}_M = \bar{\gamma}_E$ and $D_{y_M} = D_{y_E}$), paired with a formal counterexample (`errata_spsc_formula_counterexample`) to the unamended equation (15).

4. **Secrecy Outage Probability (`Papers.arxiv_2503_18322.SecrecyOutageProbability`, Section III.C)**:
   - Definition `secrecyOutageProb`, probability bounds in `[0, 1]`, boundary saturation theorems (`secrecyOutageProb_eq_zero_of_upper_le_snrMin`, `secrecyOutageProb_eq_one_of_snrMax_le_lower`), and the repaired interior closed-form integral formula (`secrecyOutageProb_eq_one_sub_integral_of_interior`) repairing the sign inversion and range restriction in equations (18)–(19) of the preprint, paired with formal counterexamples (`errata_sop_formula_counterexample_interior`, `errata_sop_formula_counterexample_high_eve`).

Monte Carlo simulations and numerical plot sweeps in Section IV are empirical evaluations outside the scope of deductive theorem proving. All formal statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2503.18322.lean` | Root | Re-exports all formalization modules |
| `Papers/arxiv-2503.18322/SystemModel.lean` | Section II (`sec2`) | 3D geometry, complex channel coefficients, `IsCdf`, SNR CDF/PDF, and Jacobian integration bridges |
| `Papers/arxiv-2503.18322/AverageSecrecyCapacity.lean` | Section III.A (`sec3`) | Instantaneous & average secrecy capacity integral reductions and bounds |
| `Papers/arxiv-2503.18322/StrictlyPositiveSecrecy.lean` | Section III.B (`sec3`), Sec. IV | Overlap decomposition for SPSC, symmetric `1/2` benchmark, and equation (14)–(15) repair |
| `Papers/arxiv-2503.18322/SecrecyOutageProbability.lean` | Section III.C (`sec3`) | Boundary & interior closed-form SOP formulas and equation (18)–(19) repair |

See `## Formalization Notes` for full mathematical details of the statement discrepancies identified and repaired during formalization.
