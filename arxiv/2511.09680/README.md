# SLIPT for Underwater IoT: System Modeling and Performance Analysis (`arXiv:2511.09680v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *SLIPT for Underwater IoT: System Modeling and Performance Analysis* by Shunyuan Shang, Ziyuan Shi, and Mohamed-Slim Alouini (`arXiv:2511.09680v1`, compiled source `FSO_HAP_IRS.tex`).

## Formalization Notes

Formal record of statement discrepancies identified in *SLIPT for Underwater IoT: System Modeling and Performance Analysis* by Shunyuan Shang, Ziyuan Shi, and Mohamed-Slim Alouini (`arXiv:2511.09680v1`, compiled source `FSO_HAP_IRS.tex`). All counterexamples, disproofs, and standing-hypothesis non-vacuity witnesses below are proved in [`Errata.lean`](Papers/arxiv_2511_09680/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all amended statements and downstream performance metrics are proved unconditionally in the corresponding analytical modules.

### Standing-Hypothesis Non-Vacuity

- **Witness**: `Papers.arxiv_2511_09680.standingHypotheses_nonvacuity` (`Errata.lean`) and `Papers.arxiv_2511_09680.tableIV_clear_ocean_nonvacuity` (`SystemModel.lean`).
- All standing positivity, simplex (`\alpha \in (0, 1)`), physical-bounds (`A_0 \in (0, 1)`, `h_a \in (0, 1]`), and probability-measure conditions hold jointly on the paper's Table I / Table II / Table IV clear-ocean baseline parameters.

---

### 1. Missing Exponent `c` in Term 3 of the Composite Gain PDF (Eq. (19))

- **Source location**: Theorem 2 (Eq. (19), `FSO_HAP_IRS.tex:526-533`, `arXiv:2511.09680v1`).
- **Note**: In the third Meijer-$G$ term of `f_h(h)`, the argument is printed as `\frac{h}{(A_0 h_a b)^2}` instead of `\left(\frac{h}{(A_0 h_a b)^2}\right)^c`. Both the intermediate Mellin–Barnes integral in Appendix B (Eq. (B.4), `FSO_HAP_IRS.tex:1165`) and the corresponding SNR PDF in Theorem 3 (Eq. (20), `FSO_HAP_IRS.tex:563-564`) carry the exponent `^c`.
- **Formal refutation (`Errata.lean`)**:
  - `Papers.arxiv_2511_09680.literalCompositeGainPDFReal`: verbatim literal Eq. (19) without `^c`.
  - `Papers.arxiv_2511_09680.integral_Ioi_literalCompositeGainPDFReal`: proves for all valid positive parameters that
    $$\int_0^\infty f_h^{\mathrm{lit}}(h)\,dh = \alpha^2 + 2\alpha(1-\alpha) + (1-\alpha)^2 c.$$
  - `Papers.arxiv_2511_09680.literalCompositeGainPDFReal_witness_integral`: on `(\alpha, \beta, a, b, c, A_0, h_a, \mu_s) = (1/2, 1, 1, 1, 2, 1/2, 1, 1)`, the literal integral evaluates to `5/4 ≠ 1`.
  - `Papers.arxiv_2511_09680.not_forall_integral_literalCompositeGainPDFReal_eq_one`, `Papers.arxiv_2511_09680.not_isProbabilityMeasure_withDensity_literalCompositeGainPDFReal`, `Papers.arxiv_2511_09680.not_hasPDF_literalCompositeGainPDFReal`, and `Papers.arxiv_2511_09680.not_compositeGain_pdf_ae_eq_literal`: refute unit normalization, `IsProbabilityMeasure`, `HasPDF`, and a.e. equality with the true composite gain law.
- **Amended formalization (`CompositeChannel.lean`)**: `Papers.arxiv_2511_09680.compositeGainPDFReal` restores the exponent `^c` in Term 3, and `compositeGain_hasLaw` / `compositeGain_hasPDF` establish unit normalization and exact law identification for `h = h_1 h_2`.

---

### 2. Mixture-Weight Boundary Cases in the High-SNR Diversity Order (Eq. (23))

- **Source location**: Section III.C (Eq. (23), `FSO_HAP_IRS.tex:608-612`, `arXiv:2511.09680v1`), read with the standing assumption `\alpha \in [0, 1]` from Eq. (9) (`FSO_HAP_IRS.tex:343`).
- **Note**: Eq. (23) states
  $$\mathcal{G}_d = -\lim_{\overline{\gamma}_u \to \infty} \frac{\log F_{\gamma_u}(\gamma)}{\log \overline{\gamma}_u} = \min\{1, \mu_s^2, ac\}$$
  without excluding the mixture endpoints `\alpha = 0` and `\alpha = 1` permitted by `\alpha \in [0, 1]`. When `\alpha = 0` (pure generalized Gamma turbulence), the exponential branch vanishes and the true asymptotic slope is `\min\{\mu_s^2, ac\}`; when `\alpha = 1` (pure exponential turbulence), the generalized Gamma branch vanishes and the true slope is `\min\{1, \mu_s^2\}`.
- **Formal refutation (`Errata.lean`)**:
  - `Papers.arxiv_2511_09680.diversityOrder_alpha_zero_eq_two` and `Papers.arxiv_2511_09680.not_forall_diversityOrder_literal_alpha_zero`: at `(\alpha, \beta, a, b, c, A_0, h_a, \mu_s, \gamma_{\mathrm{th}}) = (0, 1, 2, 1, 1, 1/2, 1, 2, 1)`, the diversity limit equals `2`, whereas `\min\{1, \mu_s^2, ac\} = 1`.
  - `Papers.arxiv_2511_09680.diversityOrder_alpha_one_eq_one`, `Papers.arxiv_2511_09680.not_forall_diversityOrder_literal_alpha_one`, and `Papers.arxiv_2511_09680.not_forall_diversityOrder_fixed_alpha_one`: at `(1, 1, 1/2, 1, 1, 1/2, 1, 2, 1)`, the diversity limit equals `1`, whereas `\min\{1, \mu_s^2, ac\} = 1/2`.
- **Amended formalization (`DiversityAndMoments.lean`)**: `diversityOrder_eq` proves `\min\{1, \mu_s^2, ac\}` for interior weights `0 < \alpha < 1`, while `diversityOrder_zero_eq` (`\alpha = 0`) and `diversityOrder_one_eq` (`\alpha = 1`) prove the exact boundary limits `\min\{\mu_s^2, ac\}` and `\min\{1, \mu_s^2\}` (with `outageProbability_diversityOrder_*` specializations).

---

### 3. Return-Link SNR $s$-th Moment Expression (Eq. (26))

- **Source location**: Section III.E, Corollary 3 (Eq. (26), `FSO_HAP_IRS.tex:674-690`, `arXiv:2511.09680v1`).
- **Note**: In Eq. (26), three algebraic discrepancies occur relative to the Mellin transform `M[f_{\gamma_u}](s + 1) = \overline{\gamma}_u^s (M[f_{h_1}](s + 1))^2`:
  1. Every scale ratio `\overline{\gamma}_u (A_0 h_a \cdot)^2` is written inverted as `\overline{\gamma}_u^{-1} / (A_0 h_a \cdot)^2`.
  2. The middle cross term writes `\Gamma(a+s)\Gamma(1+cs) / (\mu_s^2 + cs)^2` in place of `\Gamma(1+s)\Gamma(a+s/c) / ((\mu_s^2 + s)^2 \Gamma(a))`.
  3. The third term writes a spurious leading factor `c`, `\Gamma(a+s)` in place of `\Gamma(a+s/c)`, denominator `(\mu_s^2 + cs)^2` in place of `(\mu_s^2 + s)^2`, and exponent `c s` in place of `s`.
- **Formal refutation (`Errata.lean`)**:
  - `Papers.arxiv_2511_09680.literalReturnSNRMoment`: verbatim literal formula from `FSO_HAP_IRS.tex:678-688`.
  - `Papers.arxiv_2511_09680.literalReturnSNRMoment_witness_val` and `Papers.arxiv_2511_09680.compositeGain_first_moment_witness`: at `(\alpha, \beta, a, b, c, A_0, h_a, \mu_s, \overline{\gamma}_u, s) = (1/2, 1, 1, 1, 2, 1/2, 1/2, 1, 32, 1)`, the literal expression evaluates to `29/288`, whereas the true expectation `\mathbb{E}[\gamma_u]` equals `(1 + \Gamma(3/2))^2 / 8 > 1/8 = 36/288`.
  - `Papers.arxiv_2511_09680.not_forall_literalReturnSNRMoment_eq`, `Papers.arxiv_2511_09680.not_forall_literalReturnSNRMoment_eq_physical` (adding `A_0 < 1` and `h_a \le 1`), and `Papers.arxiv_2511_09680.not_forall_literalReturnSNRMoment_eq_measure`: disprove the literal moment formula in density and pushforward-measure forms.
- **Amended formalization (`DiversityAndMoments.lean`)**: `Papers.arxiv_2511_09680.returnSNRMoment` states the exact moment formula, proved in `integral_Ioi_rpow_mul_returnSNRPDFReal`, `integral_rpow_returnSNR_of_bounds`, `integral_rpow_returnSNR`, and `integral_rpow_instantaneousSNR` across the full convergence strip.

---

### 4. Transposed Meijer-$G$ and Fox-$H$ Index Orders in Average BER (Eq. (29)) and Ergodic Capacity (tagged Eq. (28))

- **Source locations**:
  - Section III.F, Corollary 4 (Eq. (29), `FSO_HAP_IRS.tex:741-764`, `arXiv:2511.09680v1`).
  - Section III.G, Corollary 5 (tagged Eq. (28), `FSO_HAP_IRS.tex:767-796`, `arXiv:2511.09680v1`).
- **Note**:
  - In Eq. (29), Term 1 (`FSO_HAP_IRS.tex:745-747`) prints `G_{4,2}^{4,5}` with 4 upper and 5 lower parameters, violating `m \le q` (`4 \le 2`) and `n \le p` (`5 \le 4`) and mismatching the lower parameter count `5 ≠ 2`; Terms 2 and 3 (`FSO_HAP_IRS.tex:748-761`) print `H_{4,1}^{3,5}` with 4 upper and 5 lower parameter pairs, violating `m \le q` (`3 \le 1`) and `n \le p` (`5 \le 4`) and mismatching `5 ≠ 1`. Each kernel instead arises from Laplace integration of the `(3, 5; 4, 1)` CDF kernels in Eq. (21), giving valid orders `G_{4,5}^{4,2}` and `H_{4,5}^{4,2}`.
  - In Term 3 of tagged Eq. (28) (`FSO_HAP_IRS.tex:786-791`), the printed order `H_{6,1}^{4,6}` has 4 upper and 6 lower parameter pairs, violating `m \le q` (`4 \le 1`) and mismatching `(p, q) = (4, 6)` with `(6, 1)`; the true kernel order from Appendix D is `H_{4,6}^{6,1}`.
- **Formal refutation (`Errata.lean`)**: `Papers.arxiv_2511_09680.not_valid_order_literal_Igammau_term1`, `Papers.arxiv_2511_09680.not_valid_order_literal_Igammau_term23`, and `Papers.arxiv_2511_09680.not_valid_order_literal_capacitygammau_term3` prove that the printed index orders violate `m \le q` / `n \le p`, mismatch parameter lengths, and admit no valid `IsComplexFoxHStrip` or `IsComplexFoxHOpenStrip` contour strip.
- **Amended formalization (`AverageBER.lean`, `ErgodicCapacity.lean`)**: `returnSNRBERIntegral` (using `G_{4,5}^{4,2}` and `H_{4,5}^{4,2}`) and `returnSNRCapacity` (using `H_{4,6}^{6,1}` in Term 3) are proved exact in `berIntegral_returnSNRCDF`, `returnSNR_mpskBER_eq`, `returnSNR_mqamBER_eq`, `returnSNR_ookBER_eq`, `ergodicCapacityIntegral_returnSNRPDFReal`, and `integral_ergodicCapacity`.

## Source & Attribution

- **Title**: *SLIPT for Underwater IoT: System Modeling and Performance Analysis*
- **Author(s)**: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim Alouini
- **Copyright**: Copyright © 2025 Shunyuan Shang, Ziyuan Shi, Mohamed-Slim Alouini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09680 (`arXiv:2511.09680v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every theorem in `Papers.arxiv_2511_09680` is proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Namespace**: All declarations reside strictly inside `namespace Papers.arxiv_2511_09680` and are exported via `Papers/arxiv-2511.09680.lean`.
- **Mathematical Coverage**: All mathematical definitions, signal/power models, channel laws, theorems, corollaries, and proofs in Sections II, III, and Appendices A–D of `FSO_HAP_IRS.tex` are formalized end-to-end.
- **Statement Repairs & Disproofs (`## Formalization Notes`)**: Four local typographical/boundary discrepancies in the preprint—a missing exponent `^c` in term 3 of Theorem 2 (Eq. (19)), missing interior restrictions `\alpha \in (0, 1)` on the high-SNR diversity order (Eq. (23)), inverted scale factors / swapped arguments / spurious exponent in Corollary 3 (Eq. (26)), and transposed `(m, n)` / `(p, q)` index orders in Corollary 4 (Eq. (29)) and Corollary 5 (tagged Eq. (28))—are formally disproved under all standing hypotheses in `Papers/arxiv-2511.09680/Errata.lean` and repaired in the corresponding analytical modules. Details are documented in [Formalization Notes](#formalization-notes).
- **Empirical Simulations and Concluding Remarks**: Section II Fig. 1 (`figure1.pdf`) is a high-level schematic of the charging and communication phases whose equations are formalized in Eqs. (1)–(5). Section IV (`FSO_HAP_IRS.tex:822-915`, Figs. 2–9) reports $10^6$-realization Monte Carlo simulations and numerical plots comparing simulated curves against the analytical formulas (with the Table IV clear-ocean baseline parameters instantiated in `tableIV_clear_ocean_nonvacuity` and `standingHypotheses_nonvacuity`), and Section V (`FSO_HAP_IRS.tex:920-933`) consists of prose conclusions and future research directions.

## Canonical Libraries Reused

The formalization builds directly on canonical shared probability, special-function, and harmonic-analysis carriers:
- Exponential, generalized Gamma, Rayleigh, and finite-mixture laws: `ProbabilityTheory.expMeasure` (`Mathlib.Probability.Distributions.Exponential`), `TauCeti.Probability.generalizedGammaMeasure` (`TauCeti.Probability.Distributions.GeneralizedGamma.{Basic,PDF,Moments}`), `ProbabilityTheory.rayleighMeasure` (`PaperLib.Probability.Distributions.Rayleigh`), and `TauCeti.Probability.finiteMixtureMeasure` (`TauCeti.Probability.Distributions.Mixture.Basic`).
- Special functions: `TauCeti.Real.erf` / `TauCeti.Real.erfc` (`TauCeti.Analysis.SpecialFunctions.Erf`), `TauCeti.regularizedGamma` (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`), `Real.upperIncompleteGamma` / `Real.regularizedUpperGamma` (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`), `Complex.foxH` / `Complex.meijerG` (`PaperLib.Analysis.SpecialFunctions.FoxH.Basic`), and `Hypergeometric.foxHReal` / `Hypergeometric.IsFoxHOpenStrip` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH`).
- Mellin analysis & probability laws: `MeasureTheory.mellinMulConv`, `mellin_mellinMulConv`, `eqOn_Ioi_of_mellin_vertical_eq` (`PaperLib.Analysis.MellinTransform.{Convolution,Strip,Inversion}`), and `HasLaw`, `HasPDF`, `pdf`, `cdf` (`Mathlib.Probability.{HasLaw,CDF}`).

## Module Map

| Module | Source Coverage (`FSO_HAP_IRS.tex`) | Key Declarations (`Papers.arxiv_2511_09680`) |
|:--- |:--- |:--- |
| `FoxHBridge.lean` | Mellin–Barnes & Fox-$H$ foundations (Apps. A–D) | `mellinBarnesKernel_eq_foxHKernel`, `IsComplexFoxHStrip`, `IsComplexFoxHOpenStrip`, `complexFoxH_contour_eq`, `hasMellin_complexFoxH`, `integral_Ioi_log_one_add_mul_complexFoxH`, `neg_gamma_mul_gamma_neg_div_scale` |
| `MellinDensityBridge.lean` | Scaling, Mellin convolution & `HasPDF`/`cdf` bridges | `map_const_mul_withDensity_ofReal`, `map_mul_prod_withDensity_ofReal_eq_of_mellin_eq`, `hasLaw_mul_withDensity_of_mellin_eq`, `hasMellin_ofReal_inv_mul_complexFoxH_rpow_re` |
| `SystemModel.lean` | Sec. II.B–C attenuation, pointing coupling, Eq. (9), Eq. (12), Tables I/II/IV | `attenuationLoss`, `maxCollectedPower`, `effectiveBeamRadius`, `jitterSeverity`, `avgReturnSNR`, `eggMeasure`, `eggPDFReal`, `pointingLossMeasure`, `pointingLossPDFReal`, `tableIV_clear_ocean_nonvacuity` |
| `SingleLinkChannel.lean` | Sec. II.B Eqs. (1)–(6), Theorem 1 (Eq. (13)), App. A | `receivedSensorSignal`, `harvestedPower`, `receivedReturnSignal`, `instantaneousSNR`, `forwardGain`, `channelContour`, `forwardGainPDFReal`, `forwardGainMeasure`, `hasMellin_forwardGainPDFReal`, `forwardGain_hasLaw`, `forwardGain_hasPDF` |
| `HarvestedPower.lean` | Sec. III.A Corollary 1 (Eq. (14)), Corollary 2 (Eqs. (16), (18)) | `harvestedPowerPDFReal`, `harvestedPowerPDF`, `harvestedPower_hasLaw`, `harvestedPower_hasPDF`, `meijerG_rpow_mellin_integral`, `integral_Ioi_mul_harvestedPowerPDFReal`, `integral_harvestedPower` |
| `ModulationBER.lean` | Sec. III.F Eqs. (27)–(28), Table III, App. C Laplace step | `berIntegral`, `berIntegral_cdf_eq_half_expectation_regularizedUpperGamma`, `berIntegral_cdf_half_hasLaw_eq`, `avgBER`, `mpskBER`, `mqamBER`, `ookBER`, `berIntegral_foxH_term` |
| `CompositeChannel.lean` | Sec. III.B Theorem 2 (repaired Eq. (19)), App. B | `compositeGain`, `compositeGainPDFReal`, `compositeGainMeasure`, `isComplexFoxHOpenStrip_two_four_four_zero`, `isComplexFoxHOpenStrip_foxH_two_four_four_zero`, `hasMellin_compositeGainPDFReal`, `compositeGain_hasLaw`, `compositeGain_hasPDF` |
| `ReturnSNR.lean` | Sec. III.C Theorem 3 (Eqs. (20)–(21)), Sec. III.D OP (Eq. (24)) | `returnSNRPDFReal`, `returnSNRMeasure`, `hasMellin_returnSNRPDFReal`, `returnSNRCDF`, `integral_Ioc_returnSNRPDFReal_eq_returnSNRCDF`, `cdf_returnSNRMeasure_eq`, `returnSNR_hasLaw`, `outageProbability`, `outageProbability_eq_measure` |
| `AverageBER.lean` | Sec. III.F Corollary 4 (repaired Eq. (29)), App. C, Table III BER | `returnSNRBERIntegral`, `berIntegral_returnSNRCDF`, `berIntegral_returnSNR_eq_expectation_erfc`, `returnSNR_avgBER_eq`, `returnSNR_mpskBER_eq`, `returnSNR_mqamBER_eq`, `returnSNR_ookBER_eq` |
| `DiversityAndMoments.lean` | Sec. III.C diversity order (Eq. (23)), Sec. III.E Corollary 3 (Eq. (25), repaired Eq. (26)) | `diversityOrder_eq`, `diversityOrder_zero_eq`, `diversityOrder_one_eq`, `outageProbability_diversityOrder_eq`, `returnSNRMoment`, `integral_Ioi_rpow_mul_returnSNRPDFReal`, `integral_rpow_returnSNR`, `integral_rpow_instantaneousSNR` |
| `ErgodicCapacity.lean` | Sec. III.G (Eq. (31)), Corollary 5 (repaired tagged Eq. (28)), App. D | `ergodicCapacityIntegral`, `returnSNRCapacity`, `returnSNRCapacity_eq_at_contour`, `ergodicCapacityIntegral_returnSNRPDFReal`, `integral_ergodicCapacity`, `instantaneousSNR_integral_ergodicCapacity` |
| `Errata.lean` | Standing non-vacuity & Case-1 disproofs of Eqs. (19), (23), (26), (29), and tagged Eq. (28) | `standingHypotheses_nonvacuity`, `not_forall_integral_literalCompositeGainPDFReal_eq_one`, `not_forall_diversityOrder_literal_alpha_zero`, `not_forall_diversityOrder_literal_alpha_one`, `not_forall_literalReturnSNRMoment_eq`, `not_valid_order_literal_Igammau_term1`, `not_valid_order_literal_Igammau_term23`, `not_valid_order_literal_capacitygammau_term3` |
| `../arxiv-2511.09680.lean` | Top-level re-export umbrella | Re-exports all 12 modules above |
