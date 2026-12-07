# Formalization of `arXiv:2502.04045v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Comparing privacy notions for protection against reconstruction attacks in machine learning*
- **Author(s)**: Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi
- **Copyright**: Copyright © 2025 Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04045 (`arXiv:2502.04045v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder formalizes the mathematical theory of Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, and Parastoo Sadeghi, *"Comparing privacy notions for protection against reconstruction attacks in machine learning"* (`arXiv:2502.04045v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All formalized statements are proved with zero `sorry`s and zero non-standard axioms.

**Scope**:
- **Formalized in full (Sections 3–5 and Appendices A–B)**:
  - Privacy definitions (differential privacy, metric privacy with sharp $\kappa$-angular metric privacy for the VMF mechanism, isotropic Gaussian mechanism, von Mises–Fisher (VMF) mechanism, independent multivariate VMF mechanism, and Rényi differential privacy) and their bridges to `Mathlib`, `TauCeti`, and `PaperLib` carriers.
  - VMF Rényi divergence formula, monotonicity in the angle between centers, Proposition 1 ($\tau_\alpha$ and $\alpha \to 1^+$ KL divergence limit), Theorem 1 (monotonicity in concentration $\kappa \ge 0$ and antitonicity in order $\nu > -1$ / dimension $p \ge 2$), Proposition 2 (multivariate VMF RDP), and Proposition 3 (flattening optimality).
  - Privacy accounting (Section 3.1): Proposition 4 (Canonne–Kamath–Steinke RDP-to-$(\varepsilon, \delta)$-DP conversion), convexity and stationary order $\alpha^*$ of the VMF privacy curve $\delta_\alpha$, First Approach accounting (Balle–Barthe–Gaboardi Poisson subsampling and interactive adaptive Kairouz–Oh–Viswanath $N$-fold composition), and Second Approach accounting (Zhu–Wang integer-order subsampled RDP, KL contraction at $\alpha = 1$, Wang–Balle–Kasiviswanathan CGF interpolation, and interactive adaptive/non-adaptive $N$-epoch RDP composition).
  - Reconstruction attack threat model and Bayes' capacity (Sections 4–5 and Appendix B): DP-SGD gradient clipping and channel decomposition, discrete $g$-leakage and one-try Bayes gain, discrete Bayes' capacity, Miracle Theorem, Lemmas 1–3, Corollary 1, Theorem 4 (federated learning reconstruction risk), discrete safety ordering, continuous Bayes' capacity, Theorem 5 (Gaussian mechanism over $\mathbb{B}_R^p$), Algorithm 2 and Theorem 6 (VMF mechanism over $\mathbb{S}^{p-1}$), and safety-ordering comparison between Gaussian and VMF DP-SGD.
- **Discrepancies repaired**: Four printed formulas in `arXiv:2502.04045v1` fail as written and are paired with compiling counterexamples and repaired theorems; see [Formalization Notes](#formalization-notes).
- **Non-theorem empirical sections**: The experimental setup, neural-network training/attack evaluations, numerical tables (Table 1), and empirical figures (Figures 1–6) in Sections 6–7 and Appendix C contain no mathematical theorems and are not formalized.

## Module Map

- [`Defs.lean`](Papers/arxiv_2502_04045/Defs.lean): Definitions 1–5 (`isApproxDP`, `isMetricDP`, `gaussianMechPDF`, `gaussianMechMeasure`, `vmfNormConst`, `vmfMechPDF`, `vmfMechMeasure`, `multiVmfMechPDF`, `multiVmfMechMeasure`, `isRenyiDP`), bridges to canonical `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.vonMisesFisherMeasure`, and `InformationTheory` DP/RDP predicates, plus sharp $\kappa$-angular VMF metric privacy (`isMetricDP_vmfMechMeasure`).
- [`VMFRenyi.lean`](Papers/arxiv_2502_04045/VMFRenyi.lean): Exact VMF Rényi divergence (`renyiDiv_vmfMechMeasure`), angle monotonicity, Proposition 1 (`isRenyiDP_vmfMechMeasure`, `klDiv_vmfMechMeasure_le`, `tendsto_vmfTau_nhdsGT_one`), Theorem 1 (`vmfTau_mono_kappa`, `vmfTauOfOrder_antitoneOn`, `vmfTau_antitone_dim`), Proposition 2 (`isRenyiDP_multiVmfMechMeasure`), and Proposition 3 (`multiVmfTau_flatten_is_best`).
- [`AdaptiveKOV.lean`](Papers/arxiv_2502_04045/AdaptiveKOV.lean): Interactive adaptive KOV $N$-fold composition (`adaptiveKernelCompose_kov_indistinguishable`) for `PaperLib.InformationTheory.adaptiveKernelCompose` on countably generated spaces.
- [`PrivacyAccounting.lean`](Papers/arxiv_2502_04045/PrivacyAccounting.lean): Proposition 4 (`prop_rdp_to_approxDP`, `prop_rdp_to_approxDP_sInf`, `prop_rdp_to_approxDP_targetDelta`), convexity and unique stationary order $\alpha^*$ of $\delta_\alpha$ for VMF (`strictConvexOn_vmfRdpDelta`, `deriv_vmfRdpDelta_eq_zero_iff`, `existsUnique_stationary_vmfRdpDelta`), First Approach accounting (`firstApproach_poissonSubsampling`, `firstApproach_kovComposition`, `firstApproach_kovComposition_adaptiveKernel`, `firstApproach_kovComposition_adaptive`, `firstApproach_rdp_subsampled_kov`, `vmfMechMeasure_isApproxDP_of_stationary`, `vmfMechMeasure_firstApproach_subsampled_kov`), and Discrepancy #1 counterexample (`counterexample_paperKOV_missing_N_eps`).
- [`SecondApproach.lean`](Papers/arxiv_2502_04045/SecondApproach.lean): Second Approach accounting (`secondApproach_subsampledRDP`, `secondApproach_subsampledRDP_mech`, `secondApproach_klSubsampling`, `cgfInterpolatedTau`, `secondApproach_cgfInterpolation`, `secondApproach_cgfInterpolation_Ioo`, `secondApproach_rdpComposition`, `secondApproach_rdpComposition_adaptiveKernel`, `secondApproach_rdpComposition_adaptive`, `secondApproach_rdpComposition_adaptiveTranscript`, `secondApproach_endToEnd_targetDelta`, `vmfMechMeasure_secondApproach_endToEnd`) and Discrepancies #2–#3 counterexamples (`counterexample_paperZhuWang_div_alpha`, `counterexample_paperLinearInterp_nonInteger`).
- [`BayesCapacity.lean`](Papers/arxiv_2502_04045/BayesCapacity.lean): Gradient clipping (`clipVector`, `flattenLayers`), discrete channels (`IsDeterministicChannel`, `HasNoZeroColumns`), $g$-leakage and one-try Bayes gain (`multGLeakage`, `bayesGain`), discrete Bayes' capacity (`discreteBayesCapacity`), Miracle Theorem (`multGLeakage_le_discreteBayesCapacity`), Lemmas 1–3, Corollary 1, Theorem 4 (`multGLeakage_uniform_univ_compKernel_of_isDet`), and discrete safety ordering (`IsSaferDiscrete`).
- [`ContinuousBayesCapacity.lean`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean): Continuous Bayes' capacity (`continuousBayesCapacity`, `continuousBayesCapacityOn`), repaired Theorem 5 (`continuousBayesCapacityOn_gaussianMechPDF_closedBall`, `continuousBayesCapacity_gaussianMechPDF_clipVector`) with Discrepancy #4 counterexamples (`gaussianBayesCapacityFormula_lt_printed`, `continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_one`, `continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_two`), Algorithm 2 and Theorem 6 (`scaleUnitSphere`, `vmfScaledPDF`, `continuousBayesCapacity_vmfMechPDF`, `continuousBayesCapacity_vmfScaledPDF`), continuous safety comparison (`isSaferContinuous_dpsgd_gaussian_vmf_iff`), and bidirectional separation witnesses.
- Supporting reusable modules in `PaperLib`:
  - `PaperLib.InformationTheory.DifferentialPrivacy.Renyi`
  - `PaperLib.InformationTheory.DifferentialPrivacy.RenyiPrivacy`
  - `PaperLib.InformationTheory.DifferentialPrivacy.AdvancedComposition`
  - `PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveAdvancedComposition`

## Verification

```bash
lake build
```

## Formalization Notes

This section records the mathematical discrepancies encountered when formalizing `arXiv:2502.04045v1` (*"Comparing privacy notions for protection against reconstruction attacks in machine learning"*), together with the compiling counterexamples and repaired theorems proved under standard Lean axioms.

### 1. KOV $N$-fold Composition Formula (Section 3.1.1, Theorem 2)

- **Source location**: `arXiv:2502.04045v1`, Section 3.1.1, Theorem 2 (citing Kairouz, Oh, and Viswanath, *The Composition Theorem for Differential Privacy*, IEEE Trans. Inform. Theory 63(6):4037–4049, 2017, Theorem 3.3).
- **Discrepancy**: The paper's printed formula (`paperKovCompositionEps`) writes
  $\frac{e^{\varepsilon_s} - 1}{e^{\varepsilon_s} + 1}$ in place of
  $\frac{(e^{\varepsilon_s} - 1) N \varepsilon_s}{e^{\varepsilon_s} + 1}$ in both sub-Gaussian branches, omitting the factor $N \varepsilon_s$.
- **Counterexample**: [`counterexample_paperKOV_missing_N_eps`](Papers/arxiv_2502_04045/PrivacyAccounting.lean) shows that for $N = 100$ independent copies of Warner's Boolean randomized response `InformationTheory.randomizedResponseBool 1` (each $(1, 0)$-DP under `· ≠ ·`) and $\tilde{\delta} = e^{-2}$, the $100$-fold product mechanism violates $(\tilde{\varepsilon}_{\mathrm{paper}}, e^{-2})$-DP for the printed expression `paperKovCompositionEps 100 1 (Real.exp (-2)) < 21` (using a Chebyshev tail lower bound and log-likelihood-ratio bound).
- **Repair**: Proved from first principles in `InformationTheory.IsApproxIndistinguishable.pi_kov` (`PaperLib.InformationTheory.DifferentialPrivacy.AdvancedComposition`) and interactively on adaptive compositions in [`adaptiveKernelCompose_kov_indistinguishable`](Papers/arxiv_2502_04045/AdaptiveKOV.lean), and specialized in [`firstApproach_kovComposition`](Papers/arxiv_2502_04045/PrivacyAccounting.lean), [`firstApproach_kovComposition_adaptiveKernel`](Papers/arxiv_2502_04045/PrivacyAccounting.lean), [`firstApproach_kovComposition_adaptive`](Papers/arxiv_2502_04045/PrivacyAccounting.lean), and [`vmfMechMeasure_firstApproach_subsampled_kov`](Papers/arxiv_2502_04045/PrivacyAccounting.lean).

### 2. Zhu–Wang Poisson-Subsampled RDP Prefactor (Section 3.1.2, Theorem 3)

- **Source location**: `arXiv:2502.04045v1`, Section 3.1.2, Theorem 3 (citing Zhu and Wang, *Poission Subsampled Rényi Differential Privacy*, ICML 2019, Theorem 5).
- **Discrepancy**: The paper's printed formula (`paperSubsampledRenyiUpper`) carries the exterior factor $1 / \alpha$ instead of $1 / (\alpha - 1)$ in front of the logarithm.
- **Counterexample**: [`counterexample_paperZhuWang_div_alpha`](Papers/arxiv_2502_04045/SecondApproach.lean) takes $P = \mathrm{Bern}(3/4)$ and $Q = \mathrm{Bern}(1/4)$ with exact symmetric budget $\tau_2 = \log(7/3)$, subsampling rate $\gamma = 1/2$, and order $\alpha = 2$; it proves that `paperSubsampledRenyiUpper (1 / 2) 2 τ = (1 / 2) * log (4 / 3)` is strictly smaller than the true subsampled Rényi divergence $D_2(\frac{1}{2}Q + \frac{1}{2}P \Vert Q) = \log(4/3)$, so the subsampled Bernoulli mechanism fails $(2, \tau^s_{\mathrm{paper}})$-RDP.
- **Repair**: Proved with the exact prefactor $1 / (\alpha - 1)$ in `InformationTheory.renyiDiv_mixture_le_subsampledRenyiUpper` (`PaperLib.InformationTheory.DifferentialPrivacy.Renyi`) and specialized in [`secondApproach_subsampledRDP`](Papers/arxiv_2502_04045/SecondApproach.lean) and [`secondApproach_subsampledRDP_mech`](Papers/arxiv_2502_04045/SecondApproach.lean).

### 3. Unweighted Linear Interpolation of Subsampled RDP (Section 3.1.2)

- **Source location**: `arXiv:2502.04045v1`, Section 3.1.2, non-integer $\alpha$ interpolation (citing Wang, Balle, and Kasiviswanathan, *Subsampled Rényi Differential Privacy and Analytical Moments Accountant*, AISTATS 2019, Corollary 10).
- **Discrepancy**: The paper writes the unweighted linear interpolation
  $(1 - \alpha + \lfloor\alpha\rfloor) \tau^s_{\lfloor\alpha\rfloor} + (\alpha - \lfloor\alpha\rfloor)\tau^s_{\lceil\alpha\rceil}$ (`paperLinearInterpolatedTau`), whereas convexity of the cumulant generating function $(\alpha - 1)\tau_\alpha$ gives the weighted interpolation
  $$\frac{(1 - (\alpha - \lfloor\alpha\rfloor))(\lfloor\alpha\rfloor - 1)\tau^s_{\lfloor\alpha\rfloor} + (\alpha - \lfloor\alpha\rfloor)\lfloor\alpha\rfloor \tau^s_{\lfloor\alpha\rfloor + 1}}{\alpha - 1}$$
  (`cgfInterpolatedTau`).
- **Counterexample**: [`counterexample_paperLinearInterp_nonInteger`](Papers/arxiv_2502_04045/SecondApproach.lean) constructs a symmetric subsampled Bernoulli mechanism from $Q = \mathrm{Bern}(9/25)$, $P = \mathrm{Bern}(23/25)$, $\gamma = 1/2$ (yielding mixture $\mathrm{Bern}(16/25)$) satisfying exact $(2, \log(193/144))$-RDP and $(3, \frac{1}{2}\log(44305/20736))$-RDP, and proves that at $\alpha = 5/2$ it fails the printed linear interpolation bound `paperLinearInterpolatedTau (5 / 2) τ`.
- **Repair**: Proved via Hölder CGF log-convexity in `InformationTheory.renyiDiv_ofReal_le_of_nat_floor` (`PaperLib.InformationTheory.DifferentialPrivacy.Renyi`) and packaged in [`secondApproach_cgfInterpolation`](Papers/arxiv_2502_04045/SecondApproach.lean) (for $\alpha \ge 2$) and [`secondApproach_cgfInterpolation_Ioo`](Papers/arxiv_2502_04045/SecondApproach.lean) (for $1 < \alpha < 2$).

### 4. Uncancelled Factor $2$ in Gaussian Continuous Bayes' Capacity (Section 5.2, Theorem 5)

- **Source location**: `arXiv:2502.04045v1`, Section 5.2, Theorem 5 and Appendix B.6.
- **Discrepancy**: In the exterior radial integral over $\mathbb{R}^p \setminus \mathbb{B}_R^p$, the unit sphere surface area $A(\mathbb{S}^{p-1}) = 2\pi^{p/2} / \Gamma(p/2)$ contributes a factor $2$, while the substitution $u = s^2/(2\sigma^2)$ in $\int_0^\infty (s+R)^{p-1} e^{-s^2/(2\sigma^2)}\,ds = \frac{1}{2} Z$ contributes a factor $1/2$. These factors cancel to yield coefficient $1$, whereas the printed theorem statement retains the factor $2$ in front of $Z$ (`gaussianBayesCapacityPrinted`).
- **Counterexamples**:
  - [`gaussianBayesCapacityFormula_lt_printed`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean) proves `gaussianBayesCapacityFormula p R σ < gaussianBayesCapacityPrinted p R σ` for every $p \ge 1$, $R \ge 0$, and $\sigma > 0$.
  - [`continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_one`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean) proves that for $p = 1$, $R = 0$, $\sigma = 1$, the continuous Bayes' capacity is $1$, whereas `gaussianBayesCapacityPrinted 1 0 1 = 2`.
  - [`continuousBayesCapacityOn_gaussianMechPDF_ne_printed_dim_two`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean) proves that for $p = 2$, $R = 1$, $\sigma = 1$, the continuous Bayes' capacity is $3/2 + \sqrt{\pi/2}$, strictly different from `gaussianBayesCapacityPrinted 2 1 1`.
- **Repair**: [`continuousBayesCapacityOn_gaussianMechPDF_closedBall`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean) establishes the exact identity
  $$\mathcal{C}_{\mathrm{Bayes}}(G_{p, \sigma}|_{\mathbb{B}_R^p}) = \frac{1}{\Gamma(p/2) 2^{p/2} \sigma^p} Z + \frac{R^p}{\Gamma(p/2 + 1) 2^{p/2} \sigma^p}.$$

### Formalization Scope Notes

- **Order range in Theorem 1(ii)**: The paper's appendix proof assumes $\nu \in \mathbb{N}$; the formalization proves antitonicity over all real Bessel orders $\nu > -1$ ([`vmfTauOfOrder_antitoneOn`](Papers/arxiv_2502_04045/VMFRenyi.lean)) and all integer dimensions $p \ge 2$ ([`vmfTau_antitone_dim`](Papers/arxiv_2502_04045/VMFRenyi.lean)).
- **Multi-layer Euclidean norm bound (Section 5.2)**: When $R \ge 1$ layers are each clipped to Euclidean norm at most $1$, the concatenated gradient has norm at most $\sqrt{R} \le R$ ([`norm_flattenLayers_clipVector_one_le_sqrt`](Papers/arxiv_2502_04045/BayesCapacity.lean), [`continuousBayesCapacityOn_gaussianMechPDF_sqrt_le`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean)), while [`continuousBayesCapacityOn_gaussianMechPDF_closedBall`](Papers/arxiv_2502_04045/ContinuousBayesCapacity.lean) evaluates the ball capacity at radius $R$.
