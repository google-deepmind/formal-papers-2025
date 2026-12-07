# Experimentation Under Non-stationary Interference (`arXiv:2511.06685v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and
corollaries of *"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing Su Jia, Peter
Frazier, Nathan Kallus, and Christina Lee Yu, *"Experimentation Under Non-stationary Interference"*
(`arXiv:2511.06685v1`, `_main.tex`). Every item below corresponds to
compiled source text in `arXiv:2511.06685v1`, explains how the paper's own proofs use the intended
formulation, and points to a compiling counterexample on canonical `InterferenceModel` /
`VerticalDesign` carriers satisfying all standing paper assumptions.

---

### 1. Rapid-Mixing Normalization (Assumption 2.1, `_main.tex:180–188`)

- **Source statement (`arXiv:2511.06685v1`, `_main.tex:180–188`)**: Writes
  $$d_{\mathrm{TV}}(f P_{i, t, w}, f' P_{i, t, w}) = \frac{1}{2}\|f P_{i, t, w} - f' P_{i, t, w}\|_1 \le e^{-1 / t_{\mathrm{mix}}} \|f - f'\|_1,$$
  with normalized total-variation distance $d_{\mathrm{TV}} = \frac{1}{2}\|\cdot\|_1$ on the
  left-hand side and unhalved $\|\cdot\|_1 = 2 d_{\mathrm{TV}}$ on the right-hand side.
- **Discrepancy and downstream proof usage**: In Appendix A (Lemma A.1,
  `_main.tex:867`) and Appendix B.1 (Lemma B.4, `_main.tex:1051`), the paper's own
  multi-step contraction arguments iterate homogeneous total-variation contraction
  $d_{\mathrm{TV}}(f P, f' P) \le e^{-1 / t_{\mathrm{mix}}} d_{\mathrm{TV}}(f, f')$ (equivalently
  $\|f P - f' P\|_1 \le e^{-1 / t_{\mathrm{mix}}} \|f - f'\|_1$). With the unhalved $\|f - f'\|_1$
  on the right-hand side, for $t_{\mathrm{mix}} = 2$ we have $e^{-1 / 2} > \frac{1}{2}$, so even a
  non-mixing identity kernel satisfies $\frac{1}{2}\|f P - f' P\|_1 \le e^{-1/2}\|f - f'\|_1$ while
  failing multi-step decay (Lemma A.1).
- **Formalization & counterexample**:
  - Formalized as homogeneous contraction `Papers.arxiv_2511_06685.InterferenceModel.IsRapidMixing`
    in `Papers/arxiv_2511_06685/Defs.lean`.
  - Compiling counterexample to Lemma A.1 under the unhalved right-hand side:
    `Papers.arxiv_2511_06685.exists_rapidMixing_unhalved_l1_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

---

### 2. Initial-State Insensitivity of the Global ATE (Proposition 2.3, `_main.tex:203–205`)

- **Source statement (`arXiv:2511.06685v1`, `_main.tex:203–205`)**: Proposition 2.3 (*"Initial State
  Doesn't Matter Much"*) writes
  $$|\mathrm{ATE}(f) - \mathrm{ATE}(f')| \le \frac{1}{N T} \sum_{t=1}^T e^{-t / t_{\mathrm{mix}}} \le \frac{t_{\mathrm{mix}}}{N T}.$$
- **Note**: Summing over $i \in [N]$ cancels the $\frac{1}{N}$ prefactor in $\mathrm{ATE}(f)$,
  contrasting both global arms ($\mathbf{1}$ and $\mathbf{0}$) contributes a factor of $2$, and the
  initial round ($0$ elapsed transitions) contributes $e^{-0 / t_{\mathrm{mix}}} = 1$. The sharp
  bound is $\frac{2}{T} \sum_{t=0}^{T-1} e^{-t / t_{\mathrm{mix}}}$ (bounded by
  $\frac{2}{T (1 - e^{-1 / t_{\mathrm{mix}}})} \le \frac{2 (t_{\mathrm{mix}} + 1)}{T}$).
- **Formalization & counterexample**:
  - Formalized as `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_sum`,
    `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_geometric`, and
    `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_linear` in `Papers/arxiv_2511_06685/Bias.lean`.
  - Compiling counterexample (attaining $|\mathrm{ATE}(f_1) - \mathrm{ATE}(f_2)| = 2$ on $N = 2$,
    $T = 1$ under `IsRapidMixing 1`):
    `Papers.arxiv_2511_06685.exists_ate_initial_state_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

---

### 3. Horvitz–Thompson Bias Bound (Proposition 3.1, `_main.tex:290–293`)

- **Source statement (`arXiv:2511.06685v1`, `_main.tex:290–293`)**: States that for any $r \ge 0$
  and design $\mathcal{D}$,
  $$\mathbb{E}\!\left[\left|\widehat{\Delta}^r - \Delta\right|\right] \le e^{-r / t_{\mathrm{mix}}}.$$
- **Note**: As confirmed by the paper's own proof in Appendix A (`_main.tex:883–923`) and its
  bias–variance decomposition in Section 4.3 (Theorem 4.3, `_main.tex:587–593`), the theorem
  bounds the **bias** $|\mathbb{E}[\widehat{\Delta}^r] - \Delta|$ rather than the mean absolute
  deviation $\mathbb{E}[|\widehat{\Delta}^r - \Delta|]$ (which does not vanish as $r$ grows on a
  single-cluster vertical design because of estimator variance), requires positive exposure
  probabilities $p_{ita}^r > 0$ for arbitrary designs $\mathcal{D}$ (automatic for every
  `VerticalDesign`), and carries a factor of $2$ from subtracting the two treatment arms
  ($\widehat{Y}_{it1}^r - \widehat{Y}_{it0}^r$).
- **Formalization & counterexample**:
  - Formalized as `Papers.arxiv_2511_06685.abs_integral_htEstimator_sub_ate_le` and
    `Papers.arxiv_2511_06685.abs_integral_htEstimator_verticalDesign_sub_ate_le` in
    `Papers/arxiv_2511_06685/Bias.lean`.
  - Compiling counterexamples covering all three aspects (mean absolute deviation on a vertical
    design, zero exposure probability on a general design, and $|\mathbb{E}[\widehat{\Delta}^0] -
    \Delta| = \frac{9}{8} > e^0$ on a vertical design):
    `Papers.arxiv_2511_06685.exists_htEstimator_mad_and_bias_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

---

### 4. Exponent in the Last-Interaction-Time Covariance Bound (Proposition 4.1, `_main.tex:459–465`)

- **Source statement (`arXiv:2511.06685v1`, `_main.tex:459–465`)**: For $t \ge \max\{t',
  \tau^\star(i, i'; t') + r\}$, writes
  $$\mathrm{Cov}\!\left(\widehat{\Delta}_{it}^r, \widehat{\Delta}_{i't'}^r\right) \lesssim \frac{1}{p_{it}^r \cdot p_{i't'}^r} e^{-|t' - \tau^\star(i, i'; t')| / t_{\mathrm{mix}}}.$$
- **Note**: As explained in the caption of Figure 1 (`_main.tex:303`) and used in the proof
  of Corollary 4.1 (`_main.tex:484–492`), the decay exponent
  is $-(t - \tau^\star(i, i'; t')) / t_{\mathrm{mix}}$ rather than
  $-|t' - \tau^\star(i, i'; t')| / t_{\mathrm{mix}}$. When $i = i'$, $t' = 0$, $\ell = 2$, $r = 0$,
  and $t = 2$, we have $\tau^\star(0, 0; 0) = 2 = t$, so $t - \tau^\star = 0$ while
  $|t' - \tau^\star| = 2 > 0$; the covariance equals $\frac{1}{2}$ independently of
  $t_{\mathrm{mix}}$, exceeding $\frac{C}{p \cdot p'} e^{-|t' - \tau^\star| / t_{\mathrm{mix}}}$ for
  every constant $C \in \mathbb{R}$ once $t_{\mathrm{mix}} > 0$ is sufficiently small.
- **Formalization & counterexample**:
  - Formalized with exponent $-(t - \tau^\star(i, i'; t')) / t_{\mathrm{mix}}$ (and explicit sharp
    constant $1$) as `Papers.arxiv_2511_06685.abs_covariance_htTerm_le_of_lastInteractionTime` in
    `Papers/arxiv_2511_06685/Covariance.lean`.
  - Universal-constant compiling counterexample:
    `Papers.arxiv_2511_06685.exists_cov_lit_exponent_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

---

### 5. Conditional Outcome Covariance Bound (Lemma B.5, `_main.tex:1059–1062`) and Total-Variation Covariance Factor (Lemma B.2, `_main.tex:974–980`)

- **Source statements (`arXiv:2511.06685v1`, `_main.tex:974–980` and `1059–1062`)**:
  1. Lemma B.2 bounds $|\mathrm{Cov}(g(U), h(V))| \le \delta \|h(V)\|_1
     \|g(U)\|_\infty$ when $d_{\mathrm{TV}}(\mathbb{P}[U \in \cdot \mid V], \mathbb{P}[U \in \cdot])
     \le \delta$ $V$-almost surely. Because $d_{\mathrm{TV}} = \frac{1}{2}\|\cdot\|_1$, the
     integral $\int g\, d(\mu_{U \mid V = v} - \mu_U)$ is bounded by
     $\|g\|_\infty \|\mu_{U \mid V = v} - \mu_U\|_1 = 2 \delta \|g\|_\infty$ for general signed
     $g$ (or by $\delta (\sup g - \inf g) \le \delta$ when $g \in [0, 1]$ by centering at the
     midpoint).
  2. Lemma B.5 states that for any $w \in \{0, 1\}^{N \times T}$,
     $i, i' \in [N]$, and $t' \le t$,
     $$\mathrm{Cov}(Y_{it}, Y_{i't'} \mid W = w) \le e^{-|t - \tau^\star(i, i'; t)| / t_{\mathrm{mix}}}.$$
- **Note**: Conditioned on $W = w$, individual trajectories across distinct units $i \ne i'$
  are independent (`abs_covariance_outcome_dirac_of_ne`), while for $i = i'$ and $t' = t$ the
  conditional variance $\mathrm{Var}(Y_{it} \mid W = w)$ need not decay with $\tau^\star(i, i; t) -
  t$, and even for strict $t' < t$ within a single block ($t' = 0 < t = 1$, $\ell = 4$) we have
  $\tau^\star(i, i; 1) = 4$ so $|t - \tau^\star| = 3 > 1 = t - t'$. For distinct space-time pairs
  $(i, t) \ne (i', t')$ with $t' \le t$, the conditional covariance satisfies the sharper bound
  $|\mathrm{Cov}(Y_{it}, Y_{i't'} \mid W = w)| \le \frac{1}{4} e^{-(t - t') / t_{\mathrm{mix}}}$.
- **Formalization & counterexamples**:
  - Formalized as `ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le` and
    `ProbabilityTheory.abs_covariance_comp_le_of_ae_tvDist_condDistrib_mem_Icc_le` (with sharpness
    witness `ProbabilityTheory.exists_bool_rademacher_tvCovariance_sharpness`) in
    `PaperLib/Probability/Moments/TvCovariance.lean`, and
    `Papers.arxiv_2511_06685.abs_covariance_outcome_dirac_le` in
    `Papers/arxiv_2511_06685/OutcomeCovariance.lean`.
  - Compiling diagonal and strict off-diagonal counterexample:
    `Papers.arxiv_2511_06685.exists_cov_outcomes_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

---

### 6. Expected Conditional Covariance Given $W$ (Proposition B.7, `_main.tex:1148–1153`)

- **Source statement (`arXiv:2511.06685v1`, `_main.tex:1148–1153`)**: States that for $1 \le t \le
  t' \le T$ satisfying $t \le \tau^\star(i, i'; t) + r$,
  $$\mathbb{E}\!\left[\mathrm{Cov}\!\left(\widehat{\Delta}_{it}^r, \widehat{\Delta}_{i't'}^r \,\middle|\, W\right)\right] \le e^{-|t - \tau^\star(i, i'; t')| / t_{\mathrm{mix}}}.$$
- **Note**: The proof (`_main.tex:1165`) immediately invokes Lemma B.6
  (`_main.tex:1106–1114`), whose hypothesis is $t \ge \tau^\star(i, i'; t') + r$ (where $t > t'$
  follows whenever $i = i'$ since $\tau^\star(i, i; t') > t'$). Under the printed reversed
  inequalities $t \le t'$ and $t \le \tau^\star(i, i'; t) + r$, even for $t = 0 < t' = 1$ on a
  single-block vertical design ($\ell = 2$, $r = 0$, $t_{\mathrm{mix}} = \frac{1}{2}$),
  $\mathbb{E}[\mathrm{Cov}(\widehat{\Delta}_{0,0}^0, \widehat{\Delta}_{0,1}^0 \mid W)] = e^{-2} >
  e^{-4} = e^{-|0 - \tau^\star(0, 0; 1)| / (1 / 2)}$. Under the proof's hypothesis
  $t \ge \tau^\star(i, i'; t') + r$, combining Lemma B.6 with the sharp
  $\frac{1}{4} e^{-(t - t') / t_{\mathrm{mix}}}$ bound across the four arm pairs $(a, a') \in
  \{0, 1\}^2$ yields the two-sided bound
  $\left|\mathbb{E}[\mathrm{Cov}(\widehat{\Delta}_{it}^r, \widehat{\Delta}_{i't'}^r \mid W)]\right|
  \le e^{-(t - \tau^\star(i, i'; t')) / t_{\mathrm{mix}}}$ with exact constant $1$.
- **Formalization & counterexample**:
  - Formalized as `Papers.arxiv_2511_06685.abs_integral_condCovGiven_htTerm_le` in
    `Papers/arxiv_2511_06685/Covariance.lean`.
  - Compiling strict off-diagonal counterexample:
    `Papers.arxiv_2511_06685.exists_cond_cov_reversed_hyp_counterexample` in
    `Papers/arxiv_2511_06685/Counterexamples.lean`.

## Source & Attribution

- **Title**: *Experimentation Under Non-stationary Interference*
- **Author(s)**: Su Jia, Peter Frazier, Nathan Kallus, Christina Lee Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2511.06685 (`arXiv:2511.06685v1`, submitted 2025-11-10); arXiv math.ST (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2511.06685v1` (`_main.tex` and
  `abbrv.tex`).
- **Coverage**: Every mathematical definition, assumption, proposition, lemma, theorem, and
  corollary in `arXiv:2511.06685v1` (Sections 1–4 and Appendices A–B) is formalized inside
  `namespace Papers.arxiv_2511_06685`. Six minor statement discrepancies in the source text are
  repaired to match the paper's own proofs and documented with compiling counterexamples in
  `## Formalization Notes` and `Papers/arxiv_2511_06685/Counterexamples.lean`.

## Module Structure

- `Papers/arxiv_2511_06685.lean` — Top-level umbrella module exporting `Papers.arxiv_2511_06685`.
- `Papers/arxiv_2511_06685/Defs.lean` — Treatment matrices, spatial and truncated spatio-temporal
  neighborhoods, non-stationary individual Markov reward dynamics (`InterferenceModel`), canonical
  trajectory and joint probability measures on general measurable state spaces, rapid mixing
  (`InterferenceModel.IsRapidMixing`), and global average treatment effect
  (`InterferenceModel.ate`).
- `Papers/arxiv_2511_06685/Design.lean` — Vertical cluster-randomized designs (`VerticalDesign`),
  metric-induced interference graphs (`metricInterferenceGraph`), region-based vertical designs
  (`VerticalDesign.IsRegionBased`), truncated exposure events/probabilities, Horvitz–Thompson
  estimators (`htEstimator`), clustering-induced graphs (`cigGraph`), cluster degrees
  (`clusterDegree`, `avgClusterDegree`, `maxClusterDegree`), and last interaction time
  (`lastInteractionTime`).
- `Papers/arxiv_2511_06685/Bias.lean` — Multi-step total-variation contraction, initial-state
  insensitivity of `ate`, decaying temporal interference (`probTvDist_outcome_dirac_le`), and bias
  bounds for `htEstimator` (`abs_integral_htEstimator_sub_ate_le`,
  `abs_integral_htEstimator_verticalDesign_sub_ate_le`).
- `Papers/arxiv_2511_06685/OutcomeCovariance.lean` — Two-time Markov projections, conditional-state
  total-variation decay (`tvDist_cond_state_jointMeasure_dirac_le`), conditional outcome covariance
  bounds (`abs_covariance_outcome_dirac_le`), and close-by Horvitz–Thompson covariance bounds
  (`abs_covariance_htTerm_le`, `abs_covariance_htTerm_verticalDesign_le`).
- `Papers/arxiv_2511_06685/Covariance.lean` — Law of Total Covariance disintegration given $W$,
  spatio-temporal cluster disjointness, expected conditional covariance bounds
  (`integral_condCovGiven_htTerm_eq_sum`, `abs_integral_condCovGiven_htTerm_le`), conditional
  expectation covariance bounds (`abs_covariance_condExpGiven_htTerm_le`,
  `abs_covariance_condExpGiven_htTerm_le_of_le_sub`), and Last-Interaction-Time / non-close-by
  covariance decay (`abs_covariance_htTerm_le_of_lastInteractionTime`,
  `abs_covariance_htTerm_le_of_not_closeBy`).
- `Papers/arxiv_2511_06685/VarianceMSE.lean` — Variance bound via average cluster degree
  (`variance_htEstimator_le_of_avgClusterDegree`), logarithmic-horizon variance corollaries
  (`variance_htEstimator_le_of_eq_two_mul_log`, `variance_htEstimator_le_of_log_le`,
  `variance_htEstimator_le_logHorizon`), exposure-probability lower bounds
  (`exposureProb_verticalDesign_ge_two_pow_neg_sum`, `exposureProb_verticalDesign_ge_of_le`), mean
  squared error bounds (`htMSE_le_of_eq_two_mul_log`, `htMSE_le_of_avgClusterDegree`,
  `htMSE_le_of_log_le`, `htMSE_le_logHorizon`), and no-interference sanity checks
  (`htMSE_le_of_noInterference`).
- `Papers/arxiv_2511_06685/Examples.lean` — Non-degenerate intended-domain models jointly
  satisfying the hypotheses of all main theorems.
- `Papers/arxiv_2511_06685/Counterexamples.lean` — Compiling counterexamples accompanying
  `## Formalization Notes`.
- Reusable library addition: `PaperLib/Probability/Moments/TvCovariance.lean` (total-variation
  conditional covariance bounds and countable conditional total-probability expansions).

## Source-to-Lean Correspondence

| Source item (`_main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2511_06685`) | Module |
|:--- |:--- |:--- |
| Sec. 2 Markov interference model (Eq. (1)) | `TreatmentMatrix`, `neighborhood`, `localTreatment`, `InterferenceModel`, `InterferenceModel.jointMeasure`, `InterferenceModel.outcome` | `Defs.lean` |
| Sec. 2 Rapid Mixing (Assumption 2.1) | `InterferenceModel.IsRapidMixing` | `Defs.lean` |
| Sec. 2 Def. *Average Treatment Effect* | `InterferenceModel.ate` | `Defs.lean` |
| Sec. 2 Proposition 2.3 (*Initial State Doesn't Matter Much*) | `abs_ate_sub_ate_le_sum`, `abs_ate_sub_ate_le_geometric`, `abs_ate_sub_ate_le_linear` | `Bias.lean` |
| Sec. 3.1 Defs. *Vertical Design*, *Spatio-temporal Neighborhood*, *Exposure Mapping*, *HT Estimator* | `VerticalDesign`, `VerticalDesign.design`, `timeWindow`, `stNeighborhood`, `exposureEvent`, `exposureProb`, `htUnitOutcome`, `htTerm`, `htEstimator` | `Defs.lean`, `Design.lean` |
| Sec. 3.1 Proposition 3.1 (*Bias bound*) | `abs_integral_htEstimator_sub_ate_le`, `abs_integral_htEstimator_verticalDesign_sub_ate_le` | `Bias.lean` |
| Sec. 3.2 Def. *Clustering-Induced Graph* & Cluster Degree | `cigRel`, `cigGraph`, `clusterDegree`, `avgClusterDegree`, `maxClusterDegree` | `Design.lean` |
| Sec. 3.3 Metric interference & Def. *Region-based Vertical Design* | `metricInterferenceGraph`, `IsRegionBasedPartition`, `VerticalDesign.IsRegionBased` | `Design.lean` |
| Sec. 4.1 Def. *Last Interaction Time* | `lastInteractionTime`, `lastInteractionTime_self`, `not_cigRel_of_lastInteractionTime_le` | `Design.lean` |
| Sec. 4.1 Proposition 4.1 (*Bounding Covariance Using LIT*) | `abs_covariance_htTerm_le_of_lastInteractionTime` | `Covariance.lean` |
| Sec. 4.1 Corollary 4.1 (*Only Close-by Pairs Have Non-negligible Covariance*) | `abs_covariance_htTerm_le_of_not_closeBy` | `Covariance.lean` |
| Sec. 4.2 Theorem 4.2 (*Bounding the Variance Using* $\overline{\mathrm{CD}}$) | `variance_htEstimator_le_of_avgClusterDegree` | `VarianceMSE.lean` |
| Sec. 4.2 Logarithmic-horizon variance corollary | `variance_htEstimator_le_of_eq_two_mul_log`, `variance_htEstimator_le_of_log_le`, `variance_htEstimator_le_logHorizon` | `VarianceMSE.lean` |
| Sec. 4.3 Prop. *Lower Bound for the Exposure Probability* & $r = \ell$ bound | `exposureProb_verticalDesign_ge_two_pow_neg_sum`, `card_touchedTimeBlocks_le_two_of_le`, `exposureProb_verticalDesign_ge_of_le` | `VarianceMSE.lean` |
| Sec. 4.3 Theorem 4.3 (*Bounding MSE Using ACD*) & No-interference remark | `htMSE`, `htMSE_eq_bias_sq_add_variance`, `htMSE_le_of_eq_two_mul_log`, `htMSE_le_of_avgClusterDegree`, `htMSE_le_of_log_le`, `htMSE_le_logHorizon`, `htMSE_le_of_noInterference` | `VarianceMSE.lean` |
| App. A Lemma A.1 (*Decaying Temporal Interference*) | `probTvDist_outcome_dirac_le`, `abs_integral_outcome_dirac_sub_le` | `Bias.lean` |
| App. B Lemma B.1 (*Covariance of HT Terms*) & Prop. *Law of Total Covariance* | `abs_covariance_htTerm_le`, `abs_covariance_htTerm_le_of_eq`, `abs_covariance_htTerm_verticalDesign_le`, `lotc_fst_jointMeasure` | `OutcomeCovariance.lean`, `Covariance.lean` |
| App. B.1 Lemma B.2 & Lemma B.3 | `ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le`, `ProbabilityTheory.cond_real_apply_eq_tsum_cond_mul_of_countable` | `PaperLib/Probability/Moments/TvCovariance.lean` |
| App. B.1 Lemma B.4 & Lemma B.5 | `tvDist_cond_state_jointMeasure_dirac_le`, `abs_covariance_outcome_dirac_of_ne`, `abs_covariance_outcome_dirac_of_lt`, `abs_covariance_outcome_dirac_le` | `OutcomeCovariance.lean` |
| App. B.1 Lemma B.6 & Proposition B.7 | `integral_condCovGiven_htTerm_eq_sum`, `abs_integral_condCovGiven_htTerm_le` | `Covariance.lean` |
| App. B.2 Proposition B.8 (*Covariance of Conditional Expectation*) | `abs_covariance_condExpGiven_htTerm_le_of_le_sub`, `abs_covariance_condExpGiven_htTerm_le` | `Covariance.lean` |
