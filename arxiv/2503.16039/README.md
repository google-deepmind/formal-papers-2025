# Jump Signals in Optimal Investment Under Relative Performance Concerns (`arXiv:2503.16039`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Four localized typographical discrepancies or omitted routine integrability hypotheses in `main.tex` (`arXiv:2503.16039v4`) were resolved so that every theorem holds in full; for each item, `Papers/arxiv_2503_16039/Errata.lean` also proves a concrete counterexample/divergence theorem to the literal printed formula or hypothesis set:

1. **Note 1 (`main.tex:579–592`, `main.tex:626`)**: Included the omitted idiosyncratic Brownian integrability $\sigma^{\mathtt{t}} \pi^{\mathtt{t}}(0) \in L^1(\mathbb{T})$ and absolute jump log-integrability in Lemma 2.11 (`tendsto_peerGeometricMeanWealth_infinite`; counterexample: `erratum2_slln_and_limit_fail_without_vol_L1`).
2. **Note 2 (`main.tex:912–916`)**: Scoped the uniform $L^1(\nu)$ jump-utility majorant in Lemma 3.8(iv) to the compact admissible portfolio interval $\bar{\Phi}^{\mathtt{t}}(z)$ rather than the untruncated interval $\Phi^{\mathtt{t}}(z)$ (`mf_tools_utility_majorant`; counterexample: `erratum3_no_majorant_over_full_admissiblePosRange`).
3. **Note 3 (`main.tex:1205`, `main.tex:1211`)**: Resolved the signal interval endpoint typo $I(-1) = [-1, 0.5)$ to $[-1, -0.5)$ in Section 4.1 (`twoTypeI`; counterexample: `erratum5_printed_twoTypeI_not_disjoint_and_signalMeasure_ne`).
4. **Note 4 (`main.tex:1021–1035`, `main.tex:1067–1135`)**: Made explicit initial-utility integrability $u_{\mathtt{t}}(x_0^{\mathtt{t}}, \bar{x}_0) \in L^1(\mathbb{T})$ when $|\operatorname{supp} \mathbb{T}| = \infty$ (automatic when $|\operatorname{supp} \mathbb{T}| < \infty$) and corrected the mean-jump upper bound in Lemma 3.12 from $\bar{C}$ to $\exp(\bar{C})$ (`mfBestResponse_isOptimal`, `mfCompactEnvSet_exists`, `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport`; counterexamples: `erratum6a_infinite_support_utility_not_integrable`, `erratum6b_mfMeanJump_exceeds_log_bound`).

Every numbered Assumption, Lemma, Proposition, Theorem, and Section 4 benchmark case study of Bank & Sedrakjan (*"How much should we care about what others know? Jump signals in optimal investment under relative performance concerns"*, `arXiv:2503.16039v4`) holds and is proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across `Papers/arxiv_2503_16039/*.lean`.

During formalization, four localized typographical discrepancies or omitted routine integrability hypotheses were identified in `main.tex` (`arXiv:2503.16039v4`). Each item below records the exact location in `main.tex`, the mathematical explanation, the amended Lean formulation, and the machine-checked counterexample/divergence theorem in `Papers/arxiv_2503_16039/Errata.lean` refuting the literal printed formula or hypothesis set on a concrete market instance.

---

### Note 1: Omitted $L^1(\mathbb{T})$ Idiosyncratic Volatility Hypothesis in Lemma 2.11 (`main.tex:579–592`, `626`)

- **Source location**: Lemma 2.11 (`main.tex:579`–`639`, specifically `main.tex:581`–`592` and `main.tex:624`–`627`).
- **Printed hypotheses**: Lemma 2.11 assumes $\log x_0^{\mathtt{t}} \in L^1(\mathbb{T})$, $r^{\mathtt{t}} + \pi^{\mathtt{t}}(0)(\kappa^{\mathtt{t}} - r^{\mathtt{t}}) - \frac{1}{2}((\sigma^{\mathtt{t}})^2 + (\sigma^{0\mathtt{t}})^2)(\pi^{\mathtt{t}}(0))^2 \in L^1(\mathbb{T})$, $\sigma^{0\mathtt{t}} \pi^{\mathtt{t}}(0) \in L^1(\mathbb{T})$, and one-sided finiteness $\int_{\mathtt{T} \times E^{\mathtt{i}}} \log(1 + \pi^{\mathtt{t}}(\zeta^{\mathtt{t}}(e^{\mathtt{c}}, e^{\mathtt{i}})) \eta^{\mathtt{t}}(e^{\mathtt{c}}, e^{\mathtt{i}})) \, \nu^{\mathtt{i}}(de^{\mathtt{i}}) \otimes \mathbb{T}(d\mathtt{t}) < \infty$, and claims $\frac{1}{n} \sum_{j \neq i} \sigma^j \pi^j(0) W^j_t \to 0$ almost surely (`main.tex:626`).
- **Mathematical analysis**: Because $r^{\mathtt{t}} = \kappa^{\mathtt{t}} = \frac{1}{8}(\sigma^{\mathtt{t}})^2$ cancels $-\frac{1}{2}(\sigma^{\mathtt{t}})^2 (\pi^{\mathtt{t}}(0))^2$ identically at $\pi^{\mathtt{t}}(0) = \frac{1}{2}$, the drift integrand can vanish identically even when $\sigma^{\mathtt{t}} = \mathtt{t}^{-1} \notin L^1((0, 1])$. For i.i.d. $(\mathtt{t}^j, W^j_1) \sim \mathcal{U}_{[0, 1]} \otimes N(0, 1)$, $|\sigma^{\mathtt{t}^j} \pi^{\mathtt{t}^j}(0) W^j_1|$ has non-integrable heavy tail $\asymp u^{-1}$, so by the second Borel–Cantelli lemma $|\sigma^{\mathtt{t}^{n+1}} \pi^{\mathtt{t}^{n+1}}(0) W^{n+1}_1| \ge n + 1$ infinitely often almost surely, preventing both $\frac{1}{n} \sum_{j=1}^n \sigma^j \pi^j(0) W^j_1 \to 0$ and convergence of $\bar{X}^{-0}_1$. Likewise, Kolmogorov's SLLN for the jump log sum requires absolute integrability $\log(1 + (\pi \circ \zeta)\eta) \in L^1(\mathbb{T} \otimes \nu^{\mathtt{i}})$ for $\nu^{\mathtt{c}}$-a.e. $e^{\mathtt{c}}$ (all of which hold automatically under Assumption 3.1 when $\pi \in \bar{\mathcal{A}}_{\mathrm{sig}}$).
- **Amended Lean declaration**: `tendsto_peerGeometricMeanWealth_infinite` (`Papers/arxiv_2503_16039/MultiAgentLimit.lean`).
- **Formalized counterexample**: `erratum2_slln_and_limit_fail_without_vol_L1` (`Papers/arxiv_2503_16039/Errata.lean`).

---

### Note 2: Unbounded Jump-Utility Majorant on Untruncated $\Phi^{\mathtt{t}}(z)$ in Lemma 3.8(iv) (`main.tex:912–916`)

- **Source location**: Lemma 3.8(iv) (`main.tex:912`–`917`).
- **Printed statement**: Quantifies over $\varphi \in \Phi^{\mathtt{t}}(z) = [-1/\bar{\eta}^{\mathtt{t}}(z), -1/\underline{\eta}^{\mathtt{t}}(z)]$ rather than the compact admissible portfolio interval $\bar{\Phi}^{\mathtt{t}}(z) \subset \{0\} \cup \operatorname{int} \Phi^{\mathtt{t}}(z)$ (and the proof at `main.tex:946` further requires a majorant independent of $\varphi$).
- **Mathematical analysis**: As the proof at `main.tex:946` explicitly cites Lemma 3.4 (which holds on $\bar{\Phi}^{\mathtt{t}}(z)$) and uses Lemma 3.8(iv) for dominated convergence in $\varphi \in \bar{\Phi}^{\mathtt{t}}(z)$, the intended domain is $\varphi \in \bar{\Phi}^{\mathtt{t}}(z)$ with a single majorant $g \in L^1(\nu)$ uniform in $\varphi \in \bar{\Phi}^{\mathtt{t}}(z)$ and $\pi \in \bar{\mathcal{A}}_{\mathrm{sig}}$. At the boundary endpoint $\varphi = -1/\underline{\eta}^{\mathtt{t}}(0) = 1 \in \Phi^{\mathtt{t}}(0)$ for $\eta(u, \mathrm{false}) = -u$ on $[0, 1] \times \{\mathrm{false}, \mathrm{true}\}$ with $\alpha = 2$, $\theta = 0$, $1 + \varphi \eta(u, \mathrm{false}) = 1 - u$ approaches $0$ as $u \to 1$, so $|u_{\mathtt{t}}(1 + \varphi \eta, 1)| = (1 - u)^{-1} \notin L^1(\nu)$ while Assumption 3.1 holds in full.
- **Amended Lean declarations**: `mf_tools_utility_majorant` and `mf_env_utility_majorant` (`Papers/arxiv_2503_16039/MeanFieldTools.lean`).
- **Formalized counterexample**: `erratum3_no_majorant_over_full_admissiblePosRange` (`Papers/arxiv_2503_16039/Errata.lean`).

---

### Note 3: Signal Interval Endpoint Typo $I(-1) = [-1, 0.5)$ in Section 4.1 (`main.tex:1205`)

- **Source location**: Section 4.1 (`main.tex:1205` and `main.tex:1211`).
- **Printed formula**: $I(-1) := [-1, 0.5)$ in the piecewise definition of $I(z)$ (`main.tex:1205`), alongside $I(-0.5) = [-0.5, 0)$ (`main.tex:1204`) and $I(0.5) = (0, 0.5]$ (`main.tex:1203`).
- **Mathematical analysis**: By the definition of $\zeta^{\mathtt{t}}(e)$ (`main.tex:1172`–`1179`), $\zeta^{\mathtt{t}}(e) = -1$ occurs on $e^{\mathtt{i}}_2 \in [0, p_s^{\mathtt{t}}]$ if and only if $z^{\mathtt{t}}(e) < 0$ and $0.5 < |z^{\mathtt{t}}(e)| \le 1$, i.e. $z^{\mathtt{t}}(e) \in [-1, -0.5)$ (matching the conditional interval $I(z, e^{\mathtt{c}})$ at `main.tex:1249`, where $z + 0.5 = -0.5$ for $z = -1$). The printed interval $[-1, 0.5)$ omits a minus sign, overlaps both $I(-0.5)$ and $I(0.5)$, and assigns strictly larger Gaussian mass $N_{0, 1}([-1, 0.5)) > N_{0, 1}([-1, -0.5))$, violating $\mu^{\mathtt{t}}(\{-1\}) = \lambda p_s^{\mathtt{t}} N_{0, 1}(I(-1))$ (`main.tex:1211`) whenever $\lambda > 0$ and $p_s^{\mathtt{t}} \in (0, 1]$. (In addition, `twoTypeZeta` maps the abstract symbols $\pm\infty$ of `main.tex:1178` into $\mathbb{R}$ via finite real codes $\pm 2$ so $\zeta^{\mathtt{t}} : E \to \mathbb{R}$ matches Section 2–3's real-valued signal codomain without altering the generated $\sigma$-field or posterior kernels.)
- **Amended Lean declarations**: `twoTypeI` and `twoType_measure_zeta_eq_nonzero` (`Papers/arxiv_2503_16039/TwoTypeBenchmark.lean`).
- **Formalized counterexample**: `erratum5_printed_twoTypeI_not_disjoint_and_signalMeasure_ne` (`Papers/arxiv_2503_16039/Errata.lean`).

---

### Note 4: Infinite-Support Initial-Utility Integrability and Exponential Mean-Jump Bound (`main.tex:1021`, `main.tex:1106`)

- **Source location**:
  - **(a)** Theorem 3.10 (`main.tex:1021`–`1035`) and Theorem 3.13 (`main.tex:1113`–`1135`).
  - **(b)** Lemma 3.12 (`main.tex:1067`–`1110`, specifically the fixed-point map definition at `main.tex:1085` and the upper bound in the proof at `main.tex:1106`).
- **Mathematical analysis**:
  - **(a) Initial relative utility integrability on infinite type spaces**: Assumption 3.1 bounds $\alpha^{\mathtt{t}}$ above and assumes $\log x_0^{\mathtt{t}} \in L^1(\mathbb{T})$, which does not prevent $\alpha^{\mathtt{t}} \to 1$ across an infinite type support ($(1 - \alpha^{\mathtt{t}})^{-1} \notin L^1(\mathbb{T})$) or $x_0^{\mathtt{t}} \to 0^+$ when $\alpha^{\mathtt{t}} > 1$. When $|\operatorname{supp} \mathbb{T}| = \infty$, integrating the per-type value function $v^{\mathtt{t}}(x_0^{\mathtt{t}}, \bar{x}_0, T) = u_{\mathtt{t}}(x_0^{\mathtt{t}}, \bar{x}_0) \exp(T(1 - \alpha^{\mathtt{t}})(r^{\mathtt{t}} + M^{\mathtt{t}}_\pi))$ in the proof of Theorem 3.10 (`main.tex:1032`) requires $u_{\mathtt{t}}(x_0^{\mathtt{t}}, \bar{x}_0) \in L^1(\mathbb{T})$ so the representative investor's Bochner expectation $\bar{\mathbb{E}}[u(X_T, \bar{X}_T)]$ is finite rather than $+\infty$ (where Mathlib's Bochner integral defaults non-integrable functions to $0$; when $|\operatorname{supp} \mathbb{T}| < \infty$, `mfBestResponse_isOptimal_of_hasFiniteMeasureSupport` and `mfEquilibrium_exists_of_hasFiniteMeasureSupport` discharge `hu0_int` automatically with no extra hypothesis). Note also the minor notation typo $v^{\mathtt{t}}(x, y, 0)$ for $v^{\mathtt{t}}(x_0^{\mathtt{t}}, \bar{x}_0, T)$ in the same displayed inequality (`main.tex:1032`).
  - **(b) Exponential upper bound $\exp(\bar{C})$ in Lemma 3.12**: From the uniform log-jump bound $|\log(1 + \pi^{\mathtt{t}}(\zeta^{\mathtt{t}}(e)) \eta^{\mathtt{t}}(e))| \le \bar{C}$ stated in Lemma 3.12 (`main.tex:1070`), exponentiating the integral in the mean-jump factor yields $m_\pi(e^{\mathtt{c}}) = \exp(\int \log(1 + (\pi \circ \zeta)\eta) \, d(\nu^{\mathtt{i}} \otimes \mathbb{T})) \le \exp(\bar{C})$ rather than the printed $m_\pi(e^{\mathtt{c}}) \le \bar{C}$ in the proof of Lemma 3.12 (`main.tex:1106`). For $\eta = \pm \frac{1}{2}$ and $\pi \equiv 1$, $|\log(1 + \eta)| \le \log 2 =: \bar{C}$, whereas $m_\pi(\mathrm{true}) = \frac{3}{2} > \log 2$ while $\frac{3}{2} \le \exp(\bar{C}) = 2$. In the fixed-point map definition in Lemma 3.12 (`main.tex:1085`), $m_\pi(e^{\mathtt{c}})$ is likewise a typo for the independent argument $m(e^{\mathtt{c}})$ of $m \in K$.
- **Amended Lean declarations**: `mfBestResponse_isOptimal` (`Papers/arxiv_2503_16039/MeanFieldBestResponse.lean`), `mfCompactEnvSet_exists` and `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport` (`Papers/arxiv_2503_16039/MeanFieldEquilibriumInfinite.lean`).
- **Formalized counterexamples**: `erratum6a_infinite_support_utility_not_integrable` and `erratum6b_mfMeanJump_exceeds_log_bound` (`Papers/arxiv_2503_16039/Errata.lean`).

## Source & Attribution

- **Title**: *How much should we care about what others know? Jump signals in optimal investment under relative performance concerns*
- **Author(s)**: Peter Bank, Gemma Sedrakjan
- **Copyright**: Copyright © 2026 Peter Bank, Gemma Sedrakjan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16039 (`arXiv:2503.16039`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, assumptions, lemmas, propositions, theorems, and Section 4 benchmark case studies of Bank & Sedrakjan (`arXiv:2503.16039v4`), studying optimal portfolio choice under power relative-performance utility in jump-diffusion markets with Meyer-measurable jump-signal strategies, across both finite $(n+1)$-investor games and heterogeneous mean-field games:

1. **Multi-Agent Market & Signal Disintegration (Sections 2.1–2.2)**: Meyer $\sigma$-field factorization $\Lambda^i = \mathcal{P}(\mathcal{F}) \vee \sigma(Z^i)$, a posteriori jump-mark kernels $K^i(z, de)$ and signal frequency measures $\mu^i$, admissible wealth positivity, uniform jump-return lower bounds, and canonical Wiener–Poisson driver models (`Defs.lean`, `MeyerMarket.lean`).
2. **Multi-Agent HJB Verification & Schauder Nash Equilibrium (Sections 2.3–2.4)**: Peer geometric mean wealth Lévy dynamics, $L^p(\nu)$ jump majorants, strict concavity and Berge continuity of the zero-signal and nonzero-signal HJB targets, predictable grid approximation and supermartingale/martingale verification with uniqueness of the optimal response, and existence of signal-driven Nash equilibria via Schauder's fixed-point theorem (`JumpExpectation.lean`, `PredictableCampbell.lean`, `PredictableGrid.lean`, `PredictableVerification.lean`, `MultiAgentPeerLevy.lean`, `MultiAgentHJB.lean`, `MultiAgentVerification.lean`, `MultiAgentVerificationUpper.lean`, `MultiAgentVerificationThm.lean`, `SchauderFixedPointBridge.lean`, `MultiAgentNash.lean`).
3. **Infinite-Population Wealth Limit (Section 2.5)**: Infinite-product idiosyncratic jump-mark space $E^{\mathtt{c}} \times (E^{\mathtt{i}})^{\mathbb{N}}$, canonical i.i.d. type/Brownian/Poisson limit model, and almost-sure strong-law convergence of peer geometric mean wealth as $n \to \infty$ (`MultiAgentLimit.lean`).
4. **Mean-Field Game, Best Response, and Equilibrium Existence (Sections 3.1–3.3)**: Measurable investor-type distributions $(T, \mathbb{T})$, Effros weak measurability of $\mathtt{t} \mapsto \bar{\Phi}^{\mathtt{t}}(z)$, representative wealth positivity, conditional expectation identity $\bar{X}^\pi_t = \exp \bar{\mathbb{E}}[\log X^\pi_t \mid \mathcal{F}^0_T]$ via Mecke's formula, representative HJB verification, measurable selection of the signal-driven best response, finite-support mean-field equilibrium existence, and infinite-support mean-field equilibrium existence under finitely many common jump marks $|E^{\mathtt{c}}| < \infty$ (`MeanFieldSetup.lean`, `MeanFieldDynamics.lean`, `MeanFieldAdmissibility.lean`, `MeanFieldWealthIdentity.lean`, `MeanFieldTools.lean`, `MeanFieldHJB.lean`, `MeanFieldHJBOpt.lean`, `MeanFieldVerificationBounds.lean`, `MeanFieldVerification.lean`, `MeanFieldBestResponseMeas.lean`, `MeanFieldBestResponse.lean`, `MeanFieldEquilibriumFinite.lean`, `MeanFieldEquilibriumInfinite.lean`).
5. **Two-Type Log-Normal Case Studies & Certainty Equivalent (Sections 4.1–4.2)**: Single-stock log-normal jump model with correlated Gaussian perturbed signals $z^{\mathtt{t}}(e) = \rho^{\mathtt{t}} e^{\mathtt{c}} + \sqrt{1 - (\rho^{\mathtt{t}})^2} e^{\mathtt{i}}_1$, categorical signal thresholds, closed-form posterior fiber disintegration and Gaussian quadrature formulas, reference/alternative benchmark equilibria ($\theta^{\mathtt{A},\mathrm{ref}} = \theta^{\mathtt{B},\mathrm{ref}} = 1.0$), and the certainty equivalent $x_0^{\mathtt{A}} = \exp(M_{\mathrm{alt}} - M_{\mathrm{ref}})$ (`TwoTypeBenchmark.lean`, `TwoTypeEquilibrium.lean`).

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2503.16039v4`, where lemmas, propositions, definitions, assumptions, remarks, and theorems share a single section counter).

| Paper Item | Source Location | Primary Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| Section 2.1 (Meyer $\sigma$-field) | Equation (5) (`main.tex:160`) | `measurable_meyerSigmaField_iff`, `meyerSigmaField_eq_comap_prodMk` | `MeyerMarket.lean` |
| Proposition 2.1 | `main.tex:208` | `multiAgentWealth_pos_of_admissible`, `jump_factor_pos_ae_of_admissible` | `MeyerMarket.lean` |
| Remark 2.2 | `main.tex:249` | `relUtility`, `relUtilityReal`, `strictConcaveOn_relUtilityReal` | `Defs.lean` |
| Assumption 2.3 | `main.tex:264` | `IsAdmissibleTypeTuple`, `NonnegJumpCond`, `NoArbitrageJumpCond` | `Defs.lean` |
| Lemma 2.4 | `main.tex:282` | `uniform_jump_return_lower_bound` | `MeyerMarket.lean` |
| Definition 2.5 | `main.tex:312` | `IsNashEquilibrium`, `multiAgentObjective` | `Defs.lean` |
| Definition 2.6 | `main.tex:321` | `IsSignalDrivenField`, `IsAdmissibleTypeStrategy`, `signalDrivenLift`, `measurable_signalDrivenLift` | `Defs.lean` |
| Definition 2.7 | `main.tex:331` | `IsSignalDrivenNashEquilibrium` | `Defs.lean` |
| Lemma 2.8 | `main.tex:407` | `exists_uniform_jump_majorant` | `MultiAgentPeerLevy.lean` |
| Theorem 2.9 | `main.tex:431` | `multiAgentVerification`, `multiAgentObjective_eq_valueFn_imp_ae_eq_bestResponse`, `multiAgentHJB_eq_zero` | `MultiAgentVerificationThm.lean`, `MultiAgentHJB.lean` |
| Theorem 2.10 | `main.tex:531` | `multiAgentNashEquilibrium_exists`, `multiAgentNashEquilibrium_exists_of_zero_mem`, `exists_multiAgentNashEquilibrium_nonempty` | `MultiAgentNash.lean` |
| Lemma 2.11 | `main.tex:579` | `tendsto_peerGeometricMeanWealth_infinite`, `exists_limit_drivers` | `MultiAgentLimit.lean` |
| Assumption 3.1 | `main.tex:717` | `IsAdmissibleMFTypeDist` | `MeanFieldSetup.lean` |
| Lemma 3.2 | `main.tex:753` | `isEffrosMeasurable_mfBarPhi`, `isEffrosMeasurable_mfBarPhiFinite`, `isEffrosMeasurable_mfBarPhiInfinite` | `MeanFieldSetup.lean` |
| Proposition 3.3 | `main.tex:790` | `mfWealth_pos_of_admissible`, `mfWealth_ae_eq_multiAgentWealth` | `MeanFieldAdmissibility.lean`, `MeanFieldBestResponseMeas.lean` |
| Lemma 3.4 | `main.tex:802` | `mf_jump_return_lower_bound` | `MeanFieldDynamics.lean` |
| Definition 3.5 | `main.tex:817` | `IsSignalDrivenMFStrategy`, `mfSignalDrivenLift` | `MeanFieldDynamics.lean` |
| Lemma 3.6 | `main.tex:830` | `mfGeometricMeanWealth_eq_exp_condExp_log` | `MeanFieldWealthIdentity.lean` |
| Definition 3.7 | `main.tex:888` | `IsMFEquilibrium`, `IsSignalDrivenMFEquilibrium` | `MeanFieldDynamics.lean` |
| Lemma 3.8 | `main.tex:903` | `mf_tools_strategy_bound`, `mf_tools_meanJump_lower`, `mf_tools_meanJump_majorant` | `MeanFieldTools.lean` |
| Lemma 3.8(iv) | `main.tex:913` | `mf_tools_utility_majorant`, `mf_env_utility_majorant` | `MeanFieldTools.lean` |
| Lemma 3.9 | `main.tex:990` | `mfVerification`, `mfHJB_eq_zero` | `MeanFieldVerification.lean`, `MeanFieldHJBOpt.lean` |
| Theorem 3.10 | `main.tex:1021` | `mfBestResponse_isOptimal`, `mfBestResponse_isOptimal_of_hasFiniteMeasureSupport` | `MeanFieldBestResponse.lean` |
| Theorem 3.11 | `main.tex:1042` | `mfEquilibrium_exists_of_hasFiniteMeasureSupport`, `twoType_mfEquilibrium_exists` | `MeanFieldEquilibriumFinite.lean`, `TwoTypeEquilibrium.lean` |
| Lemma 3.12 | `main.tex:1067` | `mf_bdd_log_jump`, `mfCompactEnvSet_exists` | `MeanFieldEquilibriumInfinite.lean` |
| Theorem 3.13 | `main.tex:1113` | `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport`, `exists_mfEquilibrium_infinite_support_nonempty` | `MeanFieldEquilibriumInfinite.lean` |
| Remark 3.14 | `main.tex:1136` | Discusses open uniqueness of multi-agent/mean-field equilibria (no formal claim asserted) | — |
| Section 4.1 | `main.tex:1156` | `twoType_isAdmissibleMFTypeDist`, `twoType_mfMeanJump_eq`, `twoType_zeroSignal_utility_integral_eq`, `twoType_nonzeroSignal_utility_integral_eq` | `TwoTypeBenchmark.lean` |
| Section 4.2 | `main.tex:1268` | `twoTypeBenchmarkRef_mfEquilibrium_exists`, `twoTypeBenchmarkAlt_mfEquilibrium_exists`, `twoTypeCertEquiv_utility_eq_iff`, `twoTypeCertEquiv_utility_eq_zero_r` | `TwoTypeEquilibrium.lean`, `TwoTypeBenchmark.lean` |

## Module Structure

- `Papers/arxiv_2503_16039.lean`: Root umbrella module re-exporting all 30 submodules.
- `Papers/arxiv_2503_16039/Defs.lean`: Core relative-performance utility, investor types, Meyer $\sigma$-fields, signal kernels, multi-agent wealth processes, and Nash equilibrium predicates.
- `Papers/arxiv_2503_16039/MeyerMarket.lean`: Meyer measurability factorization, canonical signal kernel disintegration, uniform shield from ruin, wealth positivity, and Wiener–Poisson driver models.
- `Papers/arxiv_2503_16039/JumpExpectation.lean`: Multi-dimensional Brownian and compensated compound Poisson exponential martingale expectations.
- `Papers/arxiv_2503_16039/PredictableCampbell.lean`: Predictable projection and Campbell–Mecke identities for Poisson stochastic integrals.
- `Papers/arxiv_2503_16039/PredictableGrid.lean`: Dyadic predictable step-process approximations and uniform $L^{3/2}$ exponential integrability bounds.
- `Papers/arxiv_2503_16039/PredictableVerification.lean`: Expectation inequalities for predictable exponential Lévy processes across $0 < \alpha < 1$ and $\alpha > 1$.
- `Papers/arxiv_2503_16039/MultiAgentPeerLevy.lean`: Peer geometric mean wealth Lévy representation and uniform $L^p(\nu)$ jump majorants.
- `Papers/arxiv_2503_16039/MultiAgentHJB.lean`: Multi-agent HJB targets, smooth HJB PDE solution (`multiAgentHJB_eq_zero`), strict concavity, and unique best-response maximizers.
- `Papers/arxiv_2503_16039/MultiAgentVerification.lean`: Pathwise relative-utility stochastic exponential factorization for the $(n+1)$-agent game.
- `Papers/arxiv_2503_16039/MultiAgentVerificationUpper.lean`: Multi-agent HJB upper bound and attainment by the signal-driven best response.
- `Papers/arxiv_2503_16039/MultiAgentVerificationThm.lean`: Almost-everywhere uniqueness of optimal controls and full verification theorem (`multiAgentVerification`).
- `Papers/arxiv_2503_16039/SchauderFixedPointBridge.lean`: Bridge invoking `TauCeti.schauderFixedPoint_compactConvex` inside `namespace Papers.arxiv_2503_16039`.
- `Papers/arxiv_2503_16039/MultiAgentNash.lean`: Schauder fixed-point existence of multi-agent signal-driven Nash equilibria and concrete non-vacuity witness.
- `Papers/arxiv_2503_16039/MultiAgentLimit.lean`: Infinite-population i.i.d. limit model and strong-law convergence of peer geometric mean wealth.
- `Papers/arxiv_2503_16039/MeanFieldSetup.lean`: Measurable type spaces, conditional mark kernels, standing Assumption 3.1 (`IsAdmissibleMFTypeDist`), and Effros weak measurability.
- `Papers/arxiv_2503_16039/MeanFieldDynamics.lean`: Lifted full and common-noise filtrations, representative wealth positivity (`mfWealth_pos_of_pos_exp`), uniform jump lower bounds, and mean-field equilibrium definitions.
- `Papers/arxiv_2503_16039/MeanFieldAdmissibility.lean`: Uniform positivity away from zero on $[0, T]$, Meyer measurability, and jump-factor positivity for admissible representative strategies (`Proposition 3.3`, `mfWealth_pos_of_admissible`).
- `Papers/arxiv_2503_16039/MeanFieldWealthIdentity.lean`: Conditional expectation formula $\bar{X}^\pi_t = \exp \bar{\mathbb{E}}[\log X^\pi_t \mid \mathcal{F}^0_T]$ (`Lemma 3.6`).
- `Papers/arxiv_2503_16039/MeanFieldTools.lean`: Uniform strategy bounds, mean-jump lower and $L^p(\nu^{\mathtt{c}})$ upper bounds, and uniform $L^1(\nu)$ jump-utility majorants (`Lemma 3.8`).
- `Papers/arxiv_2503_16039/MeanFieldHJB.lean`: Environment-parameterized and $\pi$-specialized mean-field HJB targets, exponent constant `mfMConst`, and value function `mfValueFn`.
- `Papers/arxiv_2503_16039/MeanFieldHJBOpt.lean`: Smooth mean-field HJB PDE solution (`mfHJB_eq_zero`), strict concavity, Berge continuity, and measurable selection of `mfEnvBestResponse`.
- `Papers/arxiv_2503_16039/MeanFieldVerificationBounds.lean`: Helper bounds and HJB drift-gap identities for mean-field verification (`Lemma 3.9`).
- `Papers/arxiv_2503_16039/MeanFieldVerification.lean`: Per-type mean-field HJB verification and optimal control uniqueness (`mfVerification`).
- `Papers/arxiv_2503_16039/MeanFieldBestResponseMeas.lean`: Joint measurability of representative best responses and slice reduction to single-type strategies.
- `Papers/arxiv_2503_16039/MeanFieldBestResponse.lean`: Representative investor best-response theorem (`mfBestResponse_isOptimal` and finite-support specialization).
- `Papers/arxiv_2503_16039/MeanFieldEquilibriumFinite.lean`: Finite-support mean-field equilibrium existence via Schauder's fixed-point theorem (`Theorem 3.11`).
- `Papers/arxiv_2503_16039/MeanFieldEquilibriumInfinite.lean`: Compact convex environment summary space $K \subset \mathbb{R} \times \mathbb{R}^{E^{\mathtt{c}}}$, infinite-support mean-field equilibrium existence, and continuum intended-domain witness.
- `Papers/arxiv_2503_16039/TwoTypeBenchmark.lean`: Complete Section 4.1–4.2 two-type log-normal jump-signal model, Gaussian fiber formulas, benchmark parameterizations, and certainty-equivalent identities.
- `Papers/arxiv_2503_16039/TwoTypeEquilibrium.lean`: Section 4.1–4.2 two-type log-normal equilibrium corollaries (`twoType_mfEquilibrium_exists`, `twoTypeBenchmarkRef_mfEquilibrium_exists`, `twoTypeBenchmarkAlt_mfEquilibrium_exists`).
- `Papers/arxiv_2503_16039/Errata.lean`: Concrete counterexample and divergence theorems under standard Lean axioms for all four source discrepancies in `arXiv:2503.16039v4`.
