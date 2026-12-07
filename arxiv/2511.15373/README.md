# Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution (`arXiv:2511.15373v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Eitan Greenshtein, *Consistent
Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications to Treatment of
Nonresponse* (`arXiv:2511.15373v1`, `sts.tex`).

## Source & Attribution

- **Title**: *Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications to Treatment of Nonresponse*
- **Author(s)**: Eitan Greenshtein
- **Copyright**: Copyright © 2025 Eitan Greenshtein (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2511.15373> (`arXiv:2511.15373v1`); arXiv `math.ST` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2511_15373.lean`](Papers/arxiv_2511_15373/)
  (`'Papers.arxiv_2511_15373'`, with all paper declarations isolated inside
  `namespace Papers.arxiv_2511_15373`).
- Shared library foundations:
  [`PaperLib/Statistics/Bayesian/MixtureLikelihood.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Bayesian/MixtureLikelihood.lean)
  formalizes general Kiefer--Wolfowitz nonparametric mixture maximum likelihood (`IsGMLE`),
  Lindsay's fitted-density uniqueness (`mixingDensity_eq_of_isGMLE`) and convexity of the GMLE set
  (`IsGMLE.convexComb`), the Kiefer--Wolfowitz / Greenshtein--Ritov posterior self-consistency
  identity (`avg_mixturePosteriorMean_eq_integral_of_isGMLE`), weak-convergence plug-in consistency
  (`tendsto_integral_of_tendsto_probabilityMeasure`), Gibbs--Jensen population log-likelihood
  optimality (`integral_log_mixingDensity_le`), and single-trial Bernoulli mixture geometry
  (`bernoulliMixtureKernel`, `not_isMixtureIdentifiable_bernoulliMixtureKernel`,
  `isGMLE_bernoulliMixtureKernel_iff`), while
  [`PaperLib/Statistics/Bayesian/GibbsStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Bayesian/GibbsStability.lean)
  supplies the `InnerRegularCompactLTTop` instance for `withDensity` measures used in the
  general-support asymptotic uniqueness proofs.
- Every formalizable definition, assumption, motivating example, remark, lemma, and theorem in
  `sts.tex` (`arXiv:2511.15373v1`) is formalized completely under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
  custom axioms. Empirical Monte Carlo table runs in Section 4 (`Tables 1–2`) are complemented by
  explicit mixing-measure derivations (`table1MixingDist`, `table2MixingDist`) proving exact
  population means (`1 / 2`) and strict positive MNAR asymptotic bias
  (`1 / 2 < table1NaiveResponderLimit` and `1 / 2 < table2NaiveResponderLimit`) of the naive
  responder-only estimator, while the Section 3.1 heuristic EM discussion is formalized via the
  responder-subsample truncated GMLE reduction (`IsResponderTruncatedGMLE`). Unconditional
  non-degenerate joint-hypothesis witnesses for all main results are proved in `Witnesses.lean`.

| Module | Source section (`sts.tex`) | Key Lean declarations (`Papers.arxiv_2511_15373`) |
| :--- | :--- | :--- |
| [`TruncatedRegularity.lean`](Papers/arxiv_2511_15373/TruncatedRegularity.lean) | Sections 1.2, 2.1–2.3, 2.5 | `responseProb`, `truncatedDensity`, `censoredDensity`, `condResponseMean`, `condResponseMean_eq_of_condIndep`, `condNonresponseMean_eq_condResponseMean_of_condIndep`, `IsConditionalMeanRegular`, `IsConditionalMeanRegular.of_isCompact`, `IsConditionalMeanRegular.measure_lt_top`, `IsConditionalMeanRegular.exists_pos_le_responseProb`, `IsConditionalMeanRegular.exists_truncatedDensity_le_mul_dom`, `IsConditionalMeanRegular.uniformContinuous_eta`, `IsConditionalMeanRegular.integral_eta_eq_setIntegral`, `IsConditionalMeanRegular.exists_entourage_abs_mul_integral_truncatedDensity_sub_lt` |
| [`SurveyChannels.lean`](Papers/arxiv_2511_15373/SurveyChannels.lean) | Sections 1.3, 2.2–2.3 | `card_callbackOutcome`, `callbackSurveyPMF`, `responseProb_callbackSurveyPMF`, `condResponseMean_callbackSurveyPMF`, `isConditionalMeanRegular_callbackSurvey`, `binomStratumPMF`, `responseProb_binomStratumPMF`, `censoredDensity_binomStratumPMF_zero`, `condResponseMean_binomStratumPMF`, `isConditionalMeanRegular_binomStratum`, `poissonStratumPMF`, `responseProb_poissonStratumPMF`, `condResponseMean_poissonStratumPMF`, `not_isConditionalMeanRegular_poissonStratum`, `isConditionalMeanRegular_poissonStratum_binomCap` |
| [`MNARAndCovariates.lean`](Papers/arxiv_2511_15373/MNARAndCovariates.lean) | Sections 1.2, 4, 5 | `condExpectation_sub_eq_cov_div`, `integral_lt_condExpectation_of_cov_pos`, `table1MixingDist`, `integral_snd_table1MixingDist`, `naiveResponderRatio_table1MixingDist`, `half_lt_table1NaiveResponderLimit`, `table2MixingDist`, `integral_snd_table2MixingDist`, `naiveResponderRatio_table2MixingDist`, `half_lt_table2NaiveResponderLimit`, `weightedStratumPMF`, `responseProb_weightedStratumPMF`, `condResponseMean_weightedStratumPMF` |
| [`BernoulliMixture.lean`](Papers/arxiv_2511_15373/BernoulliMixture.lean) | Sections 1, 1.1, 2.4, 3, 4 | `not_isMixtureIdentifiable_bernoulli`, `mixingDensity_bernoulli_eq_iff_integral_eq`, `isGMLE_bernoulli_iff`, `bernoulliHatG1`, `bernoulliHatG2`, `isGMLE_balancedBinarySample_bernoulliHatG1`, `isGMLE_balancedBinarySample_bernoulliHatG2`, `integral_sq_bernoulliHatG1`, `integral_sq_bernoulliHatG2`, `integral_sq_bernoulliHatG2_ne_312_div_1000`, `not_exists_condResponseMean_bernoulli_sq`, `not_isConditionalMeanRegular_bernoulli_sq`, `isConditionalMeanRegular_bernoulli_subinterval`, `not_isConditionalMeanRegular_bernoulli_subinterval_sq`, `mixturePosteriorMean_bernoulliHatG1_true`, `mixturePosteriorMean_bernoulliHatG2_true`, `integral_sq_uniformUnitInterval`, `ae_tendsto_uniformBernoulliGMLE_pair`, `ae_tendsto_integral_sq_sub_uniformBernoulliGMLE`, `ae_not_tendsto_zero_integral_sq_sub_uniformBernoulliGMLE`, `not_isMixtureIdentifiable_censored_binomStratum`, `not_isMixtureIdentifiable_truncated_binomStratum` |
| [`AsymptoticUniqueness.lean`](Papers/arxiv_2511_15373/AsymptoticUniqueness.lean) | Sections 1, 2.1–2.5, 3, 3.1 | `mixtureMean`, `truncatedMixtureDensity`, `censoredMixtureDensity`, `truncatedMixtureMeasure`, `mixtureMeasure`, `isGMLE_convexComb`, `mixingDensity_eq_of_isGMLE`, `censoredMixtureDensity_eq_of_isGMLE`, `avg_mixturePosteriorMean_eq_mixtureMean_of_isGMLE`, `truncatedMixtureDensity_eq_of_isGMLE`, `CoversResponseSet`, `mixtureMean_eq_of_isGMLE_truncated`, `ae_eventually_coversResponseSet_of_finite`, `ae_tendsto_mixtureMean_sub_of_finite`, `ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt`, `ae_tendsto_mixtureMean_sub_truncated`, `ae_tendsto_avg_log_mixingDensity`, `isGMLE_iff_forall_mixtureLogLikelihood_le`, `integral_log_mixingDensity_le`, `ExistsWeaklyConsistentTruncatedGMLE`, `ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE`, `IsResponderTruncatedGMLE`, `ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE`, `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE`, `ae_tendsto_mixtureMean_sub_of_isResponderTruncatedGMLE_mixture`, `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture` |
| [`Witnesses.lean`](Papers/arxiv_2511_15373/Witnesses.lean) | Sections 2.3–2.5, 3, 3.1 (Non-vacuity & boundary witnesses) | `witness_lemma2_truncated`, `witness_theorems_1_2_3_truncated`, `witness_theorem2_continuous_real`, `witness_section3_1_censored_reduction`, `exists_finite_not_ae_eventually_coversResponseSet` |

## Formalization Notes

All main theorems of `arXiv:2511.15373v1` hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Three minor boundary and numerical clarifications in the
compiled preprint are documented below with compiling counterexamples and sharp repaired
statements:

1. **Untruncated Poisson--Binomial convenience sample vs. Assumption 1 (`sts.tex:584–587`,
   `arXiv:2511.15373v1`)**: Section 2.2 remarks that Assumption 1 (`\label{as: cond}`,
   `sts.tex:549–572`) holds in both motivating examples with
   $A = \{(x, \kappa^*) \mid \kappa^* > 0\}$ in Example 3 (`\label{ex:GR}`, `sts.tex:402–448`). In
   Example 3 Part b (the untruncated Poisson--Binomial model), the response region
   $A = \{(x, k) \in \mathbb{N}^2 \mid 1 \le k \text{ and } x \le k\}$ is countably infinite and
   has infinite counting measure ($\mu(A) = \infty$), whereas Assumption 1(ii)
   ($\inf_{y \in A, \theta} f(y \mid \theta) = c > 0$) and Assumption 1(iv)
   ($\exists g \in L^1(\mu)$ dominating $f(\cdot \mid \theta)$ on $A$) jointly force
   $\mu(A) < \infty$ (`Papers.arxiv_2511_15373.IsConditionalMeanRegular.measure_lt_top`).
   Accordingly, `Papers.arxiv_2511_15373.not_isConditionalMeanRegular_poissonStratum` proves
   that `IsConditionalMeanRegular` fails on the untruncated `poissonResponseSet` under
   `Measure.count` for every nonempty parameter family, while
   `Papers.arxiv_2511_15373.isConditionalMeanRegular_poissonStratum_binomCap` proves that
   `IsConditionalMeanRegular` holds on any finite count-capped response set
   `binomStratumResponseSet κ` ($1 \le \kappa$) over compact interior parameter rectangles
   `CappedPoissonParam lamMin lamMax δ` ($0 < \lambda_{\min}$, $0 < \delta < 1/2$).
2. **Three-decimal truncation in Example 1 (`sts.tex:133`, `arXiv:2511.15373v1`)**: For
   $\hat{G}_2 = \frac{1}{2}\delta_{0.75} + \frac{1}{2}\delta_{0.25}$ and $\eta(\theta) = \theta^2$
   in Example 1, the compiled preprint displays
   $E_{\hat{G}_2}\eta(\theta) = 0.312$ (truncated to three decimal places), whereas the exact
   rational value is $\frac{1}{2}(0.75)^2 + \frac{1}{2}(0.25)^2 = \frac{5}{16} = 0.3125$. This is
   recorded in `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG2`,
   `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG2_ne_312_div_1000`, and
   `Papers.arxiv_2511_15373.integral_sq_bernoulliHatG1_ne_bernoulliHatG2`, leaving the
   qualitative separation $0.25 \ne 0.3125$ unaffected.
3. **Zero-measure points in finite response sets before Theorem 1 (`sts.tex:839`,
   `arXiv:2511.15373v1`)**: The prose preceding Theorem 1 (`\label{thm:main1}`, `sts.tex:849–854`)
   states that when $A$ is finite, Assumption 1(ii) implies every $y \in A$ is realized almost
   surely for sufficiently large $n$ (so Assumption 2 / `\label{as:B}` holds almost surely). If
   the dominating measure $\mu$ assigns zero mass $\mu(\{z\}) = 0$ to an element $z \in A$, then
   $P_G^T(\{z\}) = 0$ and $z$ is almost surely never sampled, as witnessed by the compiling
   counterexample `Papers.arxiv_2511_15373.exists_finite_not_ae_eventually_coversResponseSet`.
   Under the explicit positive-atom condition `∀ z ∈ A, 0 < μ {z}`,
   `Papers.arxiv_2511_15373.ae_eventually_coversResponseSet_of_finite` proves almost sure
   eventual coverage; moreover, Theorem 1 itself
   (`Papers.arxiv_2511_15373.ae_eventually_mixtureMean_eq_of_finite` and
   `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_finite`) holds unconditionally for
   *every* finite measurable response set $A$ because $\{z \in A \mid \mu(\{z\}) = 0\}$ is
   $\mu$-null and contributes zero to $\int_A h(y) f_G^T(y)\,\mathrm{d}\mu(y)$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_15373'
```
