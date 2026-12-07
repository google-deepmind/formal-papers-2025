# Exploring Spatial Flexibility and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security Perspective

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the analytical system model, optimization algorithms, maximum likelihood channel estimation, and secrecy outage probability (SOP) analysis from J. D. Vega-Sánchez et al. (`arXiv:2511.18675v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of J. D. Vega-Sánchez et al., *Exploring Spatial Flexibility and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security Perspective* (`arXiv:2511.18675v1`), together with compiling counterexamples on genuine carriers and the amended statements formalized in [`Errata.lean`](Papers/arxiv_2511_18675/Errata.lean), [`SystemModel.lean`](Papers/arxiv_2511_18675/SystemModel.lean), and [`NakagamiMLE.lean`](Papers/arxiv_2511_18675/NakagamiMLE.lean).

---

### 1. Missing Exponent $k_{\mathrm{E}}$ on $\overline{\gamma}_{\mathrm{E}}$ in the Eavesdropper Received-SNR PDF

- **Source location**: `arXiv:2511.18675v1`, Section IV.A, Proposition 1, Eq. (11) (`main.tex`, line 375).
- **Printed statement**:
  $$f_{\gamma_{\mathrm{E},(\mathcal{P}^\star)}}(\gamma_{\mathrm{E}}) = \frac{\gamma_{\mathrm{E}}^{\,k_{\mathrm{E}} - 1}}{\Gamma(k_{\mathrm{E}})\,\overline{\gamma}_{\mathrm{E}}\,\theta_{\mathrm{E}}^{k_{\mathrm{E}}}} \exp\!\left(-\frac{\gamma_{\mathrm{E}}}{\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}}}\right), \qquad \gamma_{\mathrm{E}} > 0.$$
- **Note**: Under the Nakagami-$m$ envelope model $H_{\mathrm{E}} \sim \mathrm{Nakagami}(m_{\mathrm{E}}, \Omega_{\mathrm{E}})$ with $k_{\mathrm{E}} = m_{\mathrm{E}} > 0$ and $\theta_{\mathrm{E}} = \Omega_{\mathrm{E}} / m_{\mathrm{E}} > 0$, the squared envelope $|H_{\mathrm{E}}|^2$ follows a Gamma distribution with shape $k_{\mathrm{E}}$ and scale $\theta_{\mathrm{E}}$. Scaling by the average transmit SNR $\overline{\gamma}_{\mathrm{E}} > 0$ yields $\gamma_{\mathrm{E},(\mathcal{P}^\star)} = \overline{\gamma}_{\mathrm{E}}|H_{\mathrm{E}}|^2$, which follows a Gamma distribution with shape $k_{\mathrm{E}}$ and scale $\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}}$. Its normalizing constant in the denominator must therefore be $\Gamma(k_{\mathrm{E}})\,(\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}})^{k_{\mathrm{E}}} = \Gamma(k_{\mathrm{E}})\,\overline{\gamma}_{\mathrm{E}}^{k_{\mathrm{E}}}\,\theta_{\mathrm{E}}^{k_{\mathrm{E}}}$, rather than $\Gamma(k_{\mathrm{E}})\,\overline{\gamma}_{\mathrm{E}}\,\theta_{\mathrm{E}}^{k_{\mathrm{E}}}$. Integrating the printed expression over $(0, \infty)$ gives $\overline{\gamma}_{\mathrm{E}}^{k_{\mathrm{E}} - 1}$, which equals $1$ if and only if $k_{\mathrm{E}} = 1$ or $\overline{\gamma}_{\mathrm{E}} = 1$.
- **Counterexample (`Errata.lean`)**: For the valid Nakagami-$m$ parameters $(m_{\mathrm{E}}, \Omega_{\mathrm{E}}) = (2, 2)$ (`erratum1NakagamiParams`, giving $k_{\mathrm{E}} = 2 > 0$ and $\theta_{\mathrm{E}} = 1 > 0$) and $\overline{\gamma}_{\mathrm{E}} = 2 > 0$ (`erratum1AvgSnrE`), `erratum1_counterexample_integral` proves that the printed expression `printedEveSnrPDF 2 1 2` integrates over $\mathbb{R}$ to $2 \neq 1$, and `erratum1_counterexample_pointwise` shows that at $\gamma_{\mathrm{E}} = 1$ it evaluates to $\frac{1}{2}e^{-1/2}$ rather than the normalized density value $\frac{1}{4}e^{-1/2}$.
- **Amended statement (`NakagamiMLE.lean`, `Errata.lean`)**:
  $$f_{\gamma_{\mathrm{E},(\mathcal{P}^\star)}}(\gamma_{\mathrm{E}}) = \frac{\gamma_{\mathrm{E}}^{\,k_{\mathrm{E}} - 1}}{\Gamma(k_{\mathrm{E}})\,(\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}})^{k_{\mathrm{E}}}} \exp\!\left(-\frac{\gamma_{\mathrm{E}}}{\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}}}\right), \qquad \gamma_{\mathrm{E}} > 0,$$
  formalized as `snrGammaPDF`, which integrates to $1$ for all $k_{\mathrm{E}}, \theta_{\mathrm{E}}, \overline{\gamma}_{\mathrm{E}} > 0$ (`erratum1_repaired_unit_integral`) and coincides with `ProbabilityTheory.gammaPDFReal kE (1 / (avgSnrE * θE))` (`snrGammaPDF_ae_eq_gammaPDFReal`, `erratum1_repaired_eq_gammaPDFReal`). Notice that the subsequent Fubini integral in Eq. (13) (`main.tex`, line 417) uses the properly normalized Gamma density.

---

### 2. Vertical Coordinate Index Divisor $M_v$ Instead of $M_h$ in the 3D Active-Grid Position Formula

- **Source location**: `arXiv:2511.18675v1`, Section II, Eq. (2) (`main.tex`, line 244).
- **Printed statement**: For $\zeta \in \{1, \dots, M\}$ with $M = M_h \times M_v$,
  $$\mathbf{u}_\zeta = \left[0,\; \mathrm{mod}(\zeta - 1, M_h)\,d_{\mathrm{H}},\; \left\lfloor \frac{\zeta - 1}{M_v} \right\rfloor d_{\mathrm{V}}\right]^{\mathrm{T}}.$$
- **Note**: In row-major indexing of an $M_v \times M_h$ planar grid where each row contains $M_h$ elements (so the horizontal index is $\mathrm{mod}(\zeta - 1, M_h) \in \{0, \dots, M_h - 1\}$), the vertical row index is $\lfloor (\zeta - 1) / M_h \rfloor \in \{0, \dots, M_v - 1\}$. Dividing by $M_v$ instead of $M_h$ causes two geometric failures whenever $M_h \neq M_v$:
  1. When $M_v > M_h$, distinct element indices collide at the same 3D coordinate, collapsing their Jakes spatial correlation $J_0(2\|\mathbf{u}_a - \mathbf{u}_b\|/\lambda)$ to $J_0(0) = 1$.
  2. When $M_v < M_h$, the vertical coordinate exceeds the physical vertical grid extent $(M_v - 1)d_{\mathrm{V}}$.
- **Counterexamples (`Errata.lean`)**:
  1. On a genuine $6 \times 4$ candidate / $3 \times 2$ active `FrisGeometry` (`erratum2GeomTall`, with $M_v = 3$, $M_h = 2$, $M = 6$, $d_{\mathrm{H}} = d_{\mathrm{V}} = 1$, $\lambda = 1$), `erratum2_counterexample_collision` proves that the distinct indices $\zeta = 1$ and $\zeta = 3$ (`0`-indexed `0` and `2`) both map under `printedActiveGrid3D` to $[0, 0, 0]^{\mathrm{T}}$, yielding Jakes correlation $1$ and giving a counterexample to injectivity (`erratum2_not_injective_printedActiveGrid3D`).
  2. On a genuine $4 \times 6$ candidate / $2 \times 3$ active `FrisGeometry` (`erratum2GeomWide`, with $M_v = 2$, $M_h = 3$, $M = 6$, $d_{\mathrm{H}} = d_{\mathrm{V}} = 1$, $\lambda = 1$), `erratum2_counterexample_out_of_bounds` proves that at $\zeta = 6$ (`0`-indexed `5`), the printed vertical coordinate is $\lfloor 5/2 \rfloor \cdot 1 = 2 > (M_v - 1)d_{\mathrm{V}} = 1$.
- **Amended statement (`SystemModel.lean`, `Errata.lean`)**:
  $$\mathbf{u}_\zeta = \left[0,\; \mathrm{mod}(\zeta - 1, M_h)\,d_{\mathrm{H}},\; \left\lfloor \frac{\zeta - 1}{M_h} \right\rfloor d_{\mathrm{V}}\right]^{\mathrm{T}},$$
  formalized as `FrisGeometry.activeGrid3D`, which is proved injective across all $M = M_v M_h$ indices (`FrisGeometry.activeGrid3D_injective`) and bounded within $[0, (M_h - 1)d_{\mathrm{H}}] \times [0, (M_v - 1)d_{\mathrm{V}}]$ (`erratum2_repaired_injective_and_bounded`) for every `FrisGeometry`.

## Source & Attribution

- **Title**: *Exploring Spatial Flexibility and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security Perspective*
- **Author(s)**: J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.18675 (`arXiv:2511.18675v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

All paper-specific definitions, structures, lemmas, theorems, and instances reside in `namespace Papers.arxiv_2511_18675` and are exported through [`Papers/arxiv-2511.18675.lean`](Papers/arxiv_2511_18675/).

1. **Analytical Coverage vs. Numerical Simulations**: Every analytical model, optimization problem, algorithmic convergence property, MLE score derivation, and closed-form SOP bound in Sections II–V and Appendix A of `arXiv:2511.18675v1` is formalized and proved under standard Lean axioms. Empirical Monte Carlo trajectory plots and Q-learning training curves in Section V are simulation experiments rather than deductive theorems, while both analytical RIS baselines—the Conventional RIS subarea-center layout and the dense Compact RIS array—and exact Section V system parameters ($48 \times 48$ preset grid, $M = 16$ active elements, $L = 4$ transmit antennas, $\lambda = 0.125\,\mathrm{m}$, $d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda/3$) are explicitly instantiated and verified.
2. **Proposition 2 Specialization and Domain of Convergence**: In Section IV.B, Proposition 2 states an approximation for $\mathrm{SOP}_{\mathrm{L}}$ using Gauss's hypergeometric function ${}_2F_1(k_{\mathrm{B}} + 1, k_{\mathrm{B}}; 1 + k_{\mathrm{B}}; -2^{R_{\mathrm{S}}}\rho)$ and $\mathcal{B}(k_{\mathrm{B}}, 1)$, which corresponds to specializing the eavesdropper fading shape parameter to $k_{\mathrm{E}} = 1$. In [`SecrecyOutage.lean`](Papers/arxiv_2511_18675/SecrecyOutage.lean), we prove:
   - the exact general-$(k_{\mathrm{B}}, k_{\mathrm{E}})$ Fubini and beta-prime CDF identity $\mathrm{SOP}_{\mathrm{L}} = I_{c/(1+c)}(k_{\mathrm{B}}, k_{\mathrm{E}})$ ($c = 2^{R_{\mathrm{S}}}\rho$) for all positive parameters;
   - the global hypergeometric representation via Pfaff/Euler continuation at argument $c/(1+c) \in (0, 1)$, valid for all $\rho > 0$ and $R_{\mathrm{S}} \in \mathbb{R}$;
   - the general-$(k_{\mathrm{B}}, k_{\mathrm{E}})$ hypergeometric power-series identity on its convergent disk $2^{R_{\mathrm{S}}}\rho < 1$; and
   - the exact $k_{\mathrm{E}} = 1$ specialization matching Proposition 2 verbatim on $2^{R_{\mathrm{S}}}\rho < 1$ as well as its global rational power form $(c/(1+c))^{k_{\mathrm{B}}}$ for all $\rho > 0$.
3. **Source Formula Discrepancies**: Two formula discrepancies in `arXiv:2511.18675v1`—a missing exponent $k_{\mathrm{E}}$ on $\overline{\gamma}_{\mathrm{E}}$ in the printed eavesdropper SNR PDF in Proposition 1, and a vertical index divisor $M_v$ instead of $M_h$ in the printed 3D active-grid coordinate formula in Section II—are documented in `## Formalization Notes` with compiling counterexamples on genuine carriers and amended statements in [`Errata.lean`](Papers/arxiv_2511_18675/Errata.lean).

## Module Map

| Source Section (`arXiv:2511.18675v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section II (System & Channel Models, Eqs. (1)–(3)) | [`SystemModel.lean`](Papers/arxiv_2511_18675/SystemModel.lean) | `FrisGeometry`, `ActiveConfig`, `jakesCorrMatrixC_posSemidef` (Bochner PSD via Haar measure on `Circle`), `receivedSignal`, `receivedSNR`, `receivedSNR_le_aligned` (coherent phase optimality), `rayleighChannelLaw`, `sectionVFrisGeometry` |
| Section III & Section V Conventional RIS (Problems `(P1)` & `(P2)`, Eqs. (4)–(7), Algs. 1–2) | [`Optimization.lean`](Papers/arxiv_2511_18675/Optimization.lean) | `minSpacingFeasible_of_le_min`, `exists_globalMax_P1`, `conventionalRIS_le_P1_opt`, `qUpdate_mem_Icc`, `qSupDist_bellmanOp_le`, `bellmanOp_fixedPoint_unique`, `greedyActiveConfig_minSpacingFeasible`, `receivedSNR_le_mrtBeamformer`, `altOptIter_snr_monotone`, `tendsto_altOptIter_snr`, `tendsto_altOptIter_fractional_increase` |
| Section V Compact RIS Baseline (`main.tex`, line 444) | [`CompactRIS.lean`](Papers/arxiv_2511_18675/CompactRIS.lean) | `CompactRISArray`, `CompactRISArray.pos_injective`, `CompactRISArray.jakesCorrMatrixC_posSemidef`, `CompactRISArray.apertureArea_le_totalArea`, `CompactRISArray.dist_pos_le_activeConfig`, `CompactRISArray.dist_pos_lt_activeConfig`, `sectionVCompactRIS`, `sectionVCompactRIS_apertureArea_lt_totalArea` |
| Section IV.A & Appendix A (Nakagami-$m$ MLE & Prop. 1, Eqs. (8)–(11), (20)–(21)) | [`NakagamiMLE.lean`](Papers/arxiv_2511_18675/NakagamiMLE.lean) | `nakagamiChannelPDF_eq_nakagamiPDFReal`, `hasLaw_snr_gammaMeasure`, `ChannelSample.amgmDelta_nonneg`, `ChannelSample.amgmDelta_eq_zero_iff`, `deriv_nakagamiLogLik_omega_eq_zero_iff`, `deriv_nakagamiLogLik_m_eq_zero_iff`, `existsUnique_exactNakagamiMLE`, `approxNakagamiM_solves_quadratic`, `snrGammaPDF_ae_eq_gammaPDFReal`, `snrGammaCDF_eq_cdf_gammaMeasure` |
| Section IV.B (Secrecy Outage Probability & Prop. 2, Eqs. (12)–(15)) | [`SecrecyOutage.lean`](Papers/arxiv_2511_18675/SecrecyOutage.lean) | `secrecyCapacity_lt_iff`, `sopLowerBound_le_exactSOP`, `sopLowerBound_eq_cdf_betaPrime`, `sopLowerBound_eq_regularizedIncompleteBeta`, `sopLowerBound_eq_hypergeometric_global`, `sopLowerBound_eq_hypergeometric_of_lt_one`, `sopLowerBound_eq_prop2_of_ke_eq_one`, `sopLowerBound_eq_rpow_of_ke_eq_one`, `sopLowerBound_isBigO_rpow_neg_kb` |
| Section II & Section IV.A (Source Discrepancies) | [`Errata.lean`](Papers/arxiv_2511_18675/Errata.lean) | `erratum1_counterexample_integral`, `erratum1_counterexample_pointwise`, `erratum1_repaired_unit_integral`, `erratum2_counterexample_collision`, `erratum2_counterexample_out_of_bounds`, `erratum2_repaired_injective_and_bounded` |
