# RIS-assisted Physical Layer Security (`arXiv:2501.18236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, system model, channel-resolvability and
joint-typicality proofs, secrecy-rate achievability theorem, and minorize-maximization (MM) /
Karush–Kuhn–Tucker (KKT) power-allocation analysis from *RIS-assisted Physical Layer Security*
(`arXiv:2501.18236v1`) inside `namespace Papers.arxiv_2501_18236`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX source of
Xudong Li, Matthias Frey, Ehsan Tohidi, Igor Bjelaković, and Sławomir Stańczak, *"RIS-assisted
Physical Layer Security"* (`arXiv:2501.18236v1`, https://arxiv.org/abs/2501.18236). Each item cites
the exact compiled source location, points to a self-contained Lean 4 counterexample constructed on
the paper's mathematical carriers under its standing assumptions, and identifies the repaired
statement proved under standard Lean axioms.

---

### 1. Reliability Typical Set Inequality Direction and Error-Event Exponents

- **Source location (`arXiv:2501.18236v1`)**:
  - Section 4.2.2 (`sections/4-Main_Results.tex`, lines 231–232, definition of
    $\mathcal{T}'_\epsilon$), lines 256–261 (Lemma 5), and lines 263–268 (Lemma 6);
  - Subsection 8.3 (`sections/8-Appendix.tex`, lines 134–174).
- **Statement in source**:
  The definition of $\mathcal{T}'_\epsilon$ in Section 4.2.2 (`sections/4-Main_Results.tex`,
  lines 231–232) defines the joint-typicality decoding region using an upper threshold on
  information density (matching the channel-resolvability set of line 131),
  $$\mathcal{T}'_\epsilon \coloneq \left\{(\boldsymbol{x}^n, \boldsymbol{y}^n) :
    \frac{1}{n} i[\boldsymbol{x}^n; \boldsymbol{y}^n] \le I[\boldsymbol{X}; \boldsymbol{Y}] +
    \epsilon\right\},$$
  states Lemma 5 for Rényi order $\alpha > 1$ with
  $0 < \Gamma_1 \le (\alpha - 1)(I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon -
  D_\alpha[Q_{\boldsymbol{X},\boldsymbol{Y}} \Vert Q_{\boldsymbol{X}} Q_{\boldsymbol{Y}}])$, and
  states Lemma 6 for
  $0 < \Gamma_2 < I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon - R - R_1$ (estimating
  $\exp(-i[\boldsymbol{x}^n; \boldsymbol{y}^n]) \le \exp(-n(I[\boldsymbol{X}; \boldsymbol{Y}] +
  \epsilon))$ on $\mathcal{T}'_\epsilon$ in Subsection 8.3, line 166).
- **Note**:
  On $\{(\boldsymbol{x}^n, \boldsymbol{y}^n): \frac{1}{n} i[\boldsymbol{x}^n; \boldsymbol{y}^n]
  \le I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon\}$, one has
  $-i[\boldsymbol{x}^n; \boldsymbol{y}^n] \ge -n(I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon)$,
  reversing the inequality in Appendix line 166. Under the independent product distribution
  $Q_{\boldsymbol{X}}^n \otimes Q_{\boldsymbol{Y}}^n$ of an unrelated codeword $(m', w') \neq
  (m, w)$, typical pairs have $\frac{1}{n} i[\boldsymbol{x}^n; \boldsymbol{y}^n] \le 0 <
  I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon$, so the collision probability
  $\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}_2}(m, w)]$ does not decay exponentially with $n$.
- **Lean counterexample**:
  `Papers.arxiv_2501_18236.exists_counterexample_printed_upper_typical_error_two`
  (`Papers/arxiv_2501_18236/Reliability.lean`): on a two-stream binary `RISWiretapChannel` with
  uniform input distribution $Q_{\boldsymbol{X}}$, all standing and local hypotheses hold
  simultaneously (`HasFiniteInfoDensityMGF`, $\epsilon = 1 > 0$, $(n, L, L_1) = (1, 2, 1)$ with
  $R + R_1 = \log 2 < 2 \log 2 = I[\boldsymbol{X}; \boldsymbol{Y}]$, and
  $0 < \Gamma_2 = 1 < I[\boldsymbol{X}; \boldsymbol{Y}] + \epsilon - R - R_1$), yet
  `printedUpperTypicalSet` equals the full block space and
  $\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}_2}(m, w)] = 1 > \exp(-n \Gamma_2)$.
- **Formalized statement**:
  In `Papers/arxiv_2501_18236/Reliability.lean`, `reliabilityTypicalSet` uses the Feinstein
  lower-tail threshold $\frac{1}{n} i[\boldsymbol{x}^n; \boldsymbol{y}^n] \ge
  I[\boldsymbol{X}; \boldsymbol{Y}] - \epsilon$ (as in the cited work `[15]`, Frey, Bjelaković, and
  Stańczak, 2017):
  - `errorOne_expect_le_exp` and `exists_errorOne_exp_bound` bound $\mathbb{E}_{\mathcal{C}_n}
    [P_{\mathcal{E}_1}(m, w)] \le \exp(-n \Gamma_1)$ via Rényi orders $\alpha \in (0, 1)$ with
    $0 < \Gamma_1 \le (1 - \alpha)(\epsilon - (I[\boldsymbol{X}; \boldsymbol{Y}] -
    D_\alpha[Q_{\boldsymbol{X},\boldsymbol{Y}} \Vert Q_{\boldsymbol{X}} Q_{\boldsymbol{Y}}]))$;
  - `errorTwo_expect_le_exp` bounds $\mathbb{E}_{\mathcal{C}_n}[P_{\mathcal{E}_2}(m, w)] \le
    \exp(-n \Gamma_2)$ for $0 < \Gamma_2 \le I[\boldsymbol{X}; \boldsymbol{Y}] - \epsilon - R -
    R_1$;
  - Lemma 4 (`expect_pairDecodingError_eventually_le_exp`) and Theorem 4.2
    (`ris_distinguishing_and_semantic_achievability` in
    `Papers/arxiv_2501_18236/SecrecyAchievability.lean`) then hold in full without altering their
    hypotheses or conclusions.

---

### 2. Surrogate KKT Conditions at Boundary Allocations and for Multiple Eavesdroppers

- **Source location (`arXiv:2501.18236v1`)**:
  - Section 5.2 (`sections/5-Evaluation_of_Secrecy_Rate.tex`, lines 92–177): the Lagrangian
    equation, KKT conditions `(a)`–`(e)` and `(a')`–`(c')`, lines 133–134, and the Case II
    quadratic equation for $P_1^*$.
- **Statement in source**:
  Line 100 states that the single-multiplier smooth stationarity system `(a)`–`(e)` for
  $L(P_1, P_2, \lambda) = g(P_1, P_2 \mid P_1^{(m)}, P_2^{(m)}) - \lambda(P_1 + P_2 - P_t)$ is
  necessary and sufficient for $(P_1^*, P_2^*)$ to maximize the surrogate optimization problem in
  Section 5.2 over $\{(P_1, P_2) : P_1, P_2 \ge 0,\; P_1 + P_2 \le P_t\}$. Equations `(a')`–`(b')`
  replace
  $\frac{\partial}{\partial P_k} \max_{j=1,\dots,d}(T_{\beta_{j,1}}(P_1) + T_{\beta_{j,2}}(P_2))$
  with $\max_j \frac{\beta_{j,k}}{1 + \beta_{j,k} P_k^{(m)}}$, and lines 133–134 invert
  $\frac{\mu_k}{1 + P_k^* \mu_k} = \max_j \frac{\beta_{j,k}}{1 + \beta_{j,k} P_k^{(m)}}$ as
  $P_k^* = \max_j \frac{1 + \beta_{j,k} P_k^{(m)}}{\beta_{j,k}} - \frac{1}{\mu_k}$.
- **Note**:
  1. Because the Lagrangian in line 94 omits non-negativity multipliers $\nu_1, \nu_2 \ge 0$ for the
     constraints $P_1 \ge 0$ and $P_2 \ge 0$, boundary maximizers ($P_1^* = 0$ or $P_2^* = 0$, such
     as the single-link allocation regime discussed in Section 6, line 18) can have strictly
     negative partial derivative $\frac{\partial L}{\partial P_k} < 0$ for every $\lambda \ge 0$, so
     `(a)`–`(e)` are not necessary on the boundary.
  2. For $d \ge 2$ eavesdroppers, the pointwise maximum $\max_{j=1,\dots,d}(T_{\beta_{j,1}}(P_1) +
     T_{\beta_{j,2}}(P_2))$ has subdifferential convex combinations $\sum_j \gamma_j (s_{j,1},
     s_{j,2})$ supported on active eavesdroppers rather than coordinatewise maxima $(\max_j s_{j,1},
     \max_j s_{j,2})$; moreover, taking reciprocals of positive slopes reverses $\max_j$ to
     $\min_j$.
- **Lean counterexamples**:
  In `Papers/arxiv_2501_18236/SecrecyOptimization.lean`:
  - `Papers.arxiv_2501_18236.exists_counterexample_boundary_kkt_omitted_multipliers`: for $d = 1$,
    $P_t = 10 > 0$ (strictly Slater-feasible), $P^{(m)} = (0, 0)$, $\mu = (1/2, 4)$, and
    $\beta_1 = (2, 1)$, the point $(0, 3/4)$ is the unique global maximizer of `mmSurrogate` on
    `powerSimplex 10`, yet no $\lambda \ge 0$ satisfies $\frac{\mu_1}{1 + 0 \cdot \mu_1} - \beta_{1,1}
    - \lambda = 0$.
  - `Papers.arxiv_2501_18236.exists_counterexample_multiEve_reciprocal_max`: for $d = 2$,
    $P_t = 10$, $P^{(m)} = (0, 0)$, $\mu = (4, 4)$, $\beta_{\cdot, 1} = (1/2, 1)$, and
    $\beta_{\cdot, 2} = (2, 1/2)$, the solution to $\frac{\mu_1}{1 + P_1 \mu_1} = \max_j
    \beta_{j,1}$ is $P_1 = 3/4 = \min_j (1/\beta_{j,1}) - 1/\mu_1 \neq \max_j (1/\beta_{j,1}) -
    1/\mu_1 = 7/4$, and $(3/4, 1/4)$ is not a maximizer of `mmSurrogate` on `powerSimplex 10`.
- **Formalized statement**:
  In `Papers/arxiv_2501_18236/SecrecyOptimization.lean`, `isMaxOn_mmSurrogate_iff_repairedKKT` (and
  its $d = 1$ specialization `isMaxOn_mmSurrogate_finOne_iff`) establishes exact necessary and
  sufficient optimality conditions incorporating boundary multipliers $\nu_1, \nu_2 \ge 0$ and
  active-eavesdropper subdifferential weights $\gamma : \mathrm{Fin}\, d \to \mathbb{R}$, while
  `caseI_solution_iff`, `one_div_sup_slope_eq_inf`, `caseI_isMaxOn_mmSurrogate_finOne`,
  `caseII_quadratic_iff`, `caseII_roots_iff`, `caseII_zero_slopeDiff_iff`, and
  `caseII_isMaxOn_mmSurrogate_finOne` formalize the closed-form Case I ($\min_j$, coinciding with
  $\max_j$ for $d = 1$) and Case II quadratic equations (Section 5.2).

---

### 3. Absolute Continuity Hypothesis in Positive-Part Total Variation Identity

- **Source location (`arXiv:2501.18236v1`)**:
  - Subsection 8.1 (`sections/8-Appendix.tex`, lines 3–8, Lemma 7);
  - Section 4.2 (`sections/4-Main_Results.tex`, lines 51–52).
- **Statement in source**:
  Lines 51–52 argue that because $Q_{\boldsymbol{Z}_j}^n(A) = 0$ implies
  $K_{AE_j}^{(\boldsymbol{\theta})\otimes n}(A, \boldsymbol{x}) = 0$ for $Q_{\boldsymbol{X}}^n$-a.e.
  $\boldsymbol{x}$, one obtains fiberwise absolute continuity
  $K_{AE_j}^{(\boldsymbol{\theta})\otimes n}(\cdot, \boldsymbol{x}) \ll Q_{\boldsymbol{Z}_j}^n$ for
  $Q_{\boldsymbol{X}}^n$-a.e. $\boldsymbol{x}$; Lemma 7 correspondingly states
  $$\lVert P_{\boldsymbol{Z}_j^n \mid \boldsymbol{X}^n(m, \cdot)} - Q_{\boldsymbol{Z}_j}^n
    \rVert_{\mathrm{TV}} = \mathbb{E}_{Q_{\boldsymbol{Z}_j}^n}\left[
    \frac{dP_{\boldsymbol{Z}_j^n \mid \boldsymbol{X}^n(m, \cdot)}}{dQ_{\boldsymbol{Z}_j}^n} - 1
    \right]^+$$
  without an explicit $P \ll Q$ hypothesis (compare Bender 2021, Lemma A.6).
- **Note**:
  Because the exceptional $Q_{\boldsymbol{X}}^n$-null set in $K^{\otimes n}(A, \boldsymbol{x}) = 0$
  depends on $A$, marginal null-preservation holds for every Markov kernel and does not by itself
  imply fiberwise absolute continuity $K(\cdot, \boldsymbol{x}) \ll Q_{\boldsymbol{Z}}$; when $P$
  has a nonzero singular part with respect to $Q$, the positive-part integral omits the singular
  mass $P_\perp(\Omega)$.
- **Lean counterexamples**:
  In `Papers/arxiv_2501_18236/AuxiliaryResults.lean`:
  - `Papers.arxiv_2501_18236.exists_counterexample_kernel_marginal_ac`: for $Q_X =
    \mathcal{N}(0, 1)$ on $\mathbb{R}$ and noiseless Markov kernel $\kappa = \mathrm{id}$, every
    $(\kappa \circ_m Q_X)$-null set is fiberwise $Q_X$-a.e. null, yet $\kappa(x, \cdot) = \delta_x
    \not\ll \kappa \circ_m Q_X$ for every $x \in \mathbb{R}$.
  - `Papers.arxiv_2501_18236.exists_counterexample_probTvDist_posPart_without_ac`: for $P =
    \delta_0$ and $Q = \mathcal{N}(0, 1)$, $\lVert P - Q \rVert_{\mathrm{TV}} = 1$ while
    $\mathbb{E}_Q[(dP/dQ - 1)^+] = 0$.
- **Formalized statement**:
  `AuxiliaryResults.lean` proves both the unconditional Lebesgue-decomposition identity
  `probTvDist_eq_integral_posPart_add_singular` (adding `(P.singularPart Q).real Set.univ`) and the
  absolutely continuous specialization `probTvDist_eq_integral_posPart_of_ac` under `P ≪ Q`.
  Moreover, `HasFiniteInfoDensityMGF.ae_kernel_ac` and `ae_memorylessKernel_ac` prove that under the
  standing finite moment-generating-function hypothesis of Lemma 1 and Theorem 4.2,
  fiberwise absolute continuity *does* hold almost everywhere on countably generated output spaces,
  so neither Lemma 1 nor Theorem 4.2 requires any extra hypothesis.

## Source & Attribution

- **Title**: *RIS-assisted Physical Layer Security*
- **Author(s)**: Xudong Li, Matthias Frey, Ehsan Tohidi, Igor Bjelaković, Sławomir Stańczak
- **Copyright**: Copyright © 2025 Xudong Li, Matthias Frey, Ehsan Tohidi, Igor Bjelaković, Sławomir Stańczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18236 (`arXiv:2501.18236v1`); arXiv `cs.IT` / `eess.SP` / `math.IT` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2501_18236/*.lean` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, and `Quot.sound`), with no external megatheorems and no unproved
conjecture or preprint hypotheses.

Every mathematical definition, example, system-model equation, lemma, theorem, and optimization
derivation in the compiled TeX source (`sections/2-Semantic_Security.tex`,
`sections/3-System_Model.tex`, `sections/4-Main_Results.tex`,
`sections/5-Evaluation_of_Secrecy_Rate.tex`, and `sections/8-Appendix.tex`) is formalized on shared
upstream measure-theoretic, Markov-kernel, information-theoretic, concentration, and optimization
carriers (`ProbabilityTheory.Kernel`, `ProbabilityTheory.probTvDist`, `Finpartition`,
`InformationTheory.klDiv`, `InformationTheory.mutualInfo`, `InformationTheory.renyiDiv`,
`InformationTheory.multivariateGaussian`, and `ProbabilityTheory.HasBoundedDifferences`). Sections 6
and 7 (`sections/6-Simulation_Results.tex` and `sections/7-Conclusion.tex`) contain numerical
free-space path-loss simulation plots illustrating Algorithm 1 and concluding prose without
additional mathematical theorems. Three statement discrepancies in the compiled preprint are
documented with self-contained Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2501_18236/SemanticSecurity.lean` — Section 2 and Subsection 4.1: discrete-time
  memoryless wiretap channels (`WiretapChannel`, `memorylessKernel`), randomized wiretap codes
  (`WiretapCode`, `infoRate`, `randomnessRate`), message-space partitions (`firstBitPartition`,
  `singletonPartition`), semantic advantage (`semanticAdvantage`, `AchievesSemanticSecurity`),
  average and pair decoding error probabilities (`avgDecodingError`, `pairDecodingError`),
  achievable secrecy rates (`IsAchievableSecrecyRate`), distinguishing advantage
  (`distinguishingAdvantage`, `AchievesDistinguishingSecurity`), and Theorem 4.1
  (`semantic_distinguishing_equivalence`, `semanticAdvantage_le_distinguishingAdvantage`,
  `distinguishingAdvantage_le_two_mul_semanticAdvantage`,
  `distinguishingAdvantage_le_two_mul_max_tv`, `exists_binary_wiretap_tight_equivalence`).
- `Papers/arxiv_2501_18236/AuxiliaryResults.lean` — Subsection 8.1 and shared analytic tools:
  positive-part Radon–Nikodym representation of total variation distance
  (`probTvDist_eq_integral_posPart_add_singular`, `probTvDist_eq_integral_posPart_of_ac`) and
  singular-measure counterexamples (`exists_counterexample_probTvDist_posPart_without_ac`,
  `exists_counterexample_kernel_marginal_ac`), Tonelli iterated integration and tail-probability
  identities (`lintegral_prod_eq_iterated`, `integral_nonneg_eq_integral_tail`,
  `integral_posPart_sub_one_eq_integral_tail`), multiplicative Chernoff–Bernstein and McDiarmid
  concentration (`measureReal_sum_ge_one_add_mul_le_exp_chernoff`,
  `measureReal_sub_integral_ge_le_mcdiarmid`), information density (`infoDensity`,
  `HasFiniteInfoDensityMGF`), and Rényi divergence Definition 8 and product additivity bridges
  (`renyiDiv_toReal_eq_def_renyi`, `renyiDiv_pi_const`).
- `Papers/arxiv_2501_18236/SystemModel.lean` — Section 3: complex MIMO RIS communication model with
  spatial separation and orthogonal combiners (`effectiveRISMatrix`, `bobReceivedSignal`,
  `eveReceivedSignal`, `bobReceivedSignal_eq_ssoc`, `combinerExtract`,
  `combinerExtract_bobReceivedSignal_ssoc`, `combiner_isotropic_covariance_orthog`,
  `exists_nondegenerate_wireless_ssoc`), the multi-eavesdropper RIS-assisted wiretap channel
  `RISWiretapChannel` (`bobKernel` via `∥ₖ`, `toWiretapChannel`, `bobMarginal`, `eveMarginal`,
  `risEveCondOutput`), i.i.d. random codebook ensembles (`codebookEnc`, `randomCodebookMeasure`),
  and memoryless block divergence tensorization (`ac_block_compProd`, `ae_memorylessKernel_ac`,
  `renyiDiv_block_compProd`, `mutualInfo_block_compProd`).
- `Papers/arxiv_2501_18236/ChannelResolvability.lean` — Subsection 4.2.1 and Subsection 8.2:
  bounded differences and McDiarmid concentration for `resolvabilityTV`
  (`abs_resolvabilityTV_sub_le`, `measureReal_resolvabilityTV_sub_integral_ge_le`), typical/atypical
  output splitting (`resolvabilityTypicalSet`, `typicalOutputPart`, `atypicalOutputPart`,
  `eveCondOutput_eq_typical_add_atypical`), typical and atypical expectation bounds
  (`typicalTerms_expect_le_five_mul_exp`, `typicalTerms_eventually_le_exp_neg`,
  `atypicalTerms_measureReal_le_exp`, `exists_atypicalTerms_exp_bound`), and double-exponential
  concentration of eavesdropper total variation distance (`expect_resolvabilityTV_eventually_le_exp`,
  `resolvabilityTV_double_exp_tail`, `ris_expect_tv_eventually_le_exp`, `ris_tv_double_exp_tail`).
- `Papers/arxiv_2501_18236/Reliability.lean` — Subsection 4.2.2 and Subsection 8.3: counterexample
  to the printed upper-tail reliability region
  (`exists_counterexample_printed_upper_typical_error_two`), Feinstein lower-tail joint-typicality
  decoding (`reliabilityTypicalSet`, `jointTypicalPairDecoder`, `jointTypicalWiretapCode`), Type-I
  and Type-II error-event Rényi/collision bounds (`errorOne_expect_le_exp`,
  `exists_errorOne_exp_bound`, `errorTwo_expect_le_mul_exp`, `errorTwo_expect_le_exp`), and
  random-codebook Markov concentration for average decoding error
  (`expect_pairDecodingError_eventually_le_exp`, `avgDecodingError_markov_tail`,
  `ris_expect_pairDecodingError_eventually_le_exp`, `ris_avgDecodingError_markov_tail`).
- `Papers/arxiv_2501_18236/SecrecyAchievability.lean` — Subsection 4.2.3: exponential codebook size
  sequences (`secrecyMsgCount`, `secrecyRandCount`), double-exponential union-bound domination
  (`double_exp_sum_add_exp_eventually_le`), Theorem 4.2
  (`ris_distinguishing_and_semantic_achievability`), simultaneous multi-eavesdropper secure code
  existence (`ris_exists_simultaneous_secure_code_sequence`), operational secrecy-rate achievability
  (`ris_isAchievableSecrecyRate`), and non-degenerate multi-eavesdropper RIS wiretap instantiation
  (`exists_nondegenerate_ris_secrecy_achievability`).
- `Papers/arxiv_2501_18236/SecrecyOptimization.lean` — Section 5: two-stream diagonal complex AWGN
  log-determinant secrecy rate and Gaussian mutual-information bridge (`diagTwoMatrix`,
  `awgnSecrecyRateLogDet`, `awgnSecrecyRate`, `secrecyRateSNR`,
  `awgnSecrecyRateLogDet_eq_awgnSecrecyRate`, `toReal_klDiv_awgnJointCov`,
  `toReal_mutualInfoRV_awgnChannel`, `exists_isMaxOn_secrecyRateSNR`), logarithmic tangent
  minorization and MM monotone ascent (`logTangent`, `mmSurrogate`,
  `mmSurrogate_le_secrecyRateSNR`, `secrecyRateSNR_mono_of_mm_step`, `mmIterateSeq`,
  `exists_tendsto_secrecyRateSNR_mmIterateSeq`, `concaveOn_mmSurrogate`,
  `exists_slater_point_powerSimplex`), KKT optimality conditions with boundary and subdifferential
  multipliers plus counterexamples (`isMaxOn_mmSurrogate_iff_repairedKKT`,
  `isMaxOn_mmSurrogate_finOne_iff`, `exists_counterexample_boundary_kkt_omitted_multipliers`,
  `exists_counterexample_multiEve_reciprocal_max`), and Case I / Case II closed-form equations
  (`caseI_solution_iff`, `one_div_sup_slope_eq_inf`, `caseI_isMaxOn_mmSurrogate_finOne`,
  `caseII_quadratic_iff`, `caseII_roots_iff`, `caseII_zero_slopeDiff_iff`,
  `caseII_isMaxOn_mmSurrogate_finOne`).
