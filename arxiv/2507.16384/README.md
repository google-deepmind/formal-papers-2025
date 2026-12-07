# Typicality with Feedback (`arXiv:2507.16384v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor boundary/notation discrepancies observed in the compiled source preprint `main.tex` (`arXiv:2507.16384v1`), together with compiling counterexamples and the sharp statements proved in the Lean 4 formalization.

### 1. Strict vs. Non-Strict Threshold Inequality in Lemma 2 (Eq. (7))

- **Compiled Location**: `main.tex`, Section 2.1.1, Lemma 2 (lines 199–206, Eq. (7)).
- **Source Statement**: Lemma 2 defines the maximizing adaptive strategy $h_k^*(y_1, \ldots, y_{k-1})$ for a fixed input-output pair $(a, b) \in \mathcal{X} \times \mathcal{Y}$ by comparing the cumulative deviation $|s_{k-1}(y^{k-1}, \mathbf{h})|$ against $n\mu$ using a **strict** inequality:
  $$h_k^*(y_1,\ldots, y_{k-1}) = \begin{cases} a, & \text{if } |s_{k-1}(y^{k-1}, \mathbf{h})| < n\mu, \\ \neq a, & \text{otherwise}, \end{cases}$$
  where $\neq a$ indicates any symbol other than $a$.
- **Note**: Because the excess-score event $\{|S_n(\mathbf{h}, a, b)| > n\mu\}$ requires $|S_n|$ to strictly exceed $n\mu$, when $|s_{k-1}| = n\mu$ holds at step $k-1$, continuing with $a$ is necessary to cross strictly above $n\mu$ (whereas switching to a symbol $\neq a$ freezes the score at $\pm n\mu$ so $|S_n| = n\mu$ fails $|S_n| > n\mu$). Both the tree characterization in Section 2.1.1 (`main.tex:279`) and the threshold comparison in Section 2.1.2 (`main.tex:349-353`) indeed use the non-strict inequality $|s_k| \le n\mu$.
- **Counterexample (`strictThresholdStrategy_not_maximizer` in [`FeedbackTypes.lean`](Papers/arxiv_2507_16384/FeedbackTypes.lean))**: For horizon $n = 2$, threshold $\mu = 1/4$, binary alphabets $\mathcal{X} = \mathcal{Y} = \mathrm{Bool}$, target pair $(a, b) = (\mathrm{true}, \mathrm{true})$, fallback symbol $a' = \mathrm{false}$, and binary symmetric channel $W = \mathrm{BSC}(1/2)$ ($W(y \mid x) = 1/2$ for all $x, y$), after step $1$ ($x_1 = \mathrm{true}$) we have $|s_1(y_1)| = |1\{y_1 = \mathrm{true}\} - 1/2| = 1/2 = n\mu$. Under the strict inequality $|s_1| < n\mu$, `strictThresholdStrategy` switches to $x_2 = \mathrm{false}$ for both $y_1 \in \{\mathrm{true}, \mathrm{false}\}$, so $|S_2| = 1/2 = n\mu$ everywhere and $\mathbb{P}_{h_{\mathrm{strict}}}[|S_2| > n\mu] = 0$, whereas the constant strategy $h_{\mathrm{const}} \equiv \mathrm{true}$ (and `optimalStrategy`, which uses $|s_{k-1}| \le n\mu$) achieves $\mathbb{P}[|S_2| > n\mu] = 1/2 > 0$.
- **Adjusted formulation (`optimalStrategy_maximizes_feedbackExceedProb` in [`OptimalStrategy.lean`](Papers/arxiv_2507_16384/OptimalStrategy.lean))**: Replacing $|s_{k-1}| < n\mu$ by $|s_{k-1}| \le n\mu$ in `optimalStrategy` makes the optimality inequality $\mathbb{P}_h[|S_n(h, a, b)| > n\mu] \le \mathbb{P}_{h^*}[|S_n(h^*, a, b)| > n\mu]$ hold unconditionally for all $n \ge 1$, $\mu \ge 0$, $a' \neq a$, and all causal feedback strategies $h$.

### 2. State-Conditioning in the Centering Product of Section 3.1 (Eq. (38))

- **Compiled Location**: `main.tex`, Section 3.1, lines 501–505, Eq. (38) (see also lines 487–488 and 493–494, Eq. (37)).
- **Source Statement**: When bounding the deviation probability of the joint empirical triple type $\pi_{X^n Y^n S^n}(a, b, c)$ for a fixed message $m$ and triple $(a, b, c) \in \mathcal{X} \times \mathcal{Y} \times \mathcal{S}$, Eq. (38) writes the centering product as $\pi_{X^n}(a) P_{Y \mid X}(b \mid a) P_S(c)$ (using the state-averaged marginal channel $P_{Y \mid X}(b \mid a) = \sum_{s'} P_S(s') P_{Y \mid X, S}(b \mid a, s')$ instead of the conditional law $P_{Y \mid X, S}(b \mid a, c)$) and bounds the exceedance probability above $\mu_n$ by $1 / (4 n \mu_n^2)$.
- **Note**: For a fixed channel input $x_i = a$, the pair $(Y_i, S_i)$ is drawn from the augmented channel $\tilde{W}(b, c \mid a) = P_S(c) P_{Y \mid X, S}(b \mid a, c)$. Thus $\pi_{X^n, Y^n, S^n}(a, b, c)$ concentrates around $\pi_{X^n}(a) P_S(c) P_{Y \mid X, S}(b \mid a, c)$ (matching Condition (29) at `main.tex:451`), which differs by a constant from $\pi_{X^n}(a) P_{Y \mid X}(b \mid a) P_S(c)$ whenever $Y$ is not conditionally independent of $S$ given $X$, causing the literal bound in Eq. (38) to fail.
- **Counterexample (`eqb_literal_counterexample` in [`FeedbackTypicality.lean`](Papers/arxiv_2507_16384/FeedbackTypicality.lean))**: On $\mathcal{X} = \mathcal{Y} = \mathcal{S} = \mathrm{Bool}$ with state distribution $P_S(\mathrm{true}) = 2/5$, $P_S(\mathrm{false}) = 3/5$, state-copying channel $W(y \mid x, s) = 1\{y = s\}$, blocklength $n = 1$, threshold $\mu = 4/5$, constant encoder $X_1 \equiv \mathrm{true}$, and triple $(a, b, c) = (\mathrm{true}, \mathrm{true}, \mathrm{true})$, we have $P_{Y \mid X}(\mathrm{true} \mid \mathrm{true}) P_S(\mathrm{true}) = (2/5)(2/5) = 4/25$, whereas $\pi_{X^1, Y^1, S^1}(\mathrm{true}, \mathrm{true}, \mathrm{true}) = 1$ with probability $P_S(\mathrm{true}) = 2/5$. Since $|1 - 4/25| = 21/25 > 4/5$, the literal Eq. (38) exceedance probability equals $2/5$, strictly exceeding $1 / (4 n \mu^2) = 25/64$.
- **Adjusted formulation (`sdmc_triple_type_concentrate` in [`FeedbackTypicality.lean`](Papers/arxiv_2507_16384/FeedbackTypicality.lean))**: Centering around the true augmented single-letter law $\pi_{x^n}(a) P_S(c) P_{Y \mid X, S}(b \mid a, c)$ (matching Condition (29) at `main.tex:451`) yields the Chebyshev/Kolmogorov bound $1 / (4 n \mu^2)$ for every triple $(a, b, c)$, feeding directly into `delta_lower_bound` (`isacTypicalSet` in [`ISACConverse.lean`](Papers/arxiv_2507_16384/ISACConverse.lean)) and Theorem 1.

## Source & Attribution

- **Title**: *Typicality with Feedback*
- **Author(s)**: Thomas Sturma, Michèle Wigger
- **Copyright**: Copyright © 2025 Thomas Sturma, Michèle Wigger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16384 (`arXiv:2507.16384v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and appendix proofs of *Typicality with Feedback* (`arXiv:2507.16384v1`, Sections 1–4 and Appendices A–D) are formalized in Lean 4 inside `namespace Papers.arxiv_2507_16384` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Two minor boundary/index discrepancies in the compiled source preprint (the strict vs. non-strict threshold inequality `< n\mu` vs. `\le n\mu` in Lemma 2 / Eq. (7), and the state-conditioning factor in the centering product of Eq. (38)) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and proved adjusted formulations.

## Module Structure

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`FeedbackTypes.lean`](Papers/arxiv_2507_16384/FeedbackTypes.lean) | Notation & Section 2 (`main.tex:121-206`) | `empCount`, `empType`, `jointEmpType`, `tripleEmpType`, `FeedbackStrategy`, `feedbackOutputPMF`, `prefixScore`, `feedbackScore`, `feedbackExceedProb`, `optimalStrategy`, `strictThresholdStrategy_not_maximizer` |
| [`TreeOptimality.lean`](Papers/arxiv_2507_16384/TreeOptimality.lean) | Section 2.1.1 & Appendix A (`main.tex:207-310`, `597-659`) | `LabeledTree`, `strategyTreeEquiv`, `IsWellOrdered`, `augmentTree`, `expected_treeSuccessProb_augmentTree`, `wellOrderedPotential`, `exists_isWellOrdered_treeSuccessProb_le` |
| [`OptimalStrategy.lean`](Papers/arxiv_2507_16384/OptimalStrategy.lean) | Section 2.1.1, Lemma 2 (`main.tex:199-206`, `320-331`) | `treeSuccessProb_le_optimalStrategy_of_isWellOrdered`, `optimalStrategy_maximizes_feedbackExceedProb` |
| [`FeedbackTypicality.lean`](Papers/arxiv_2507_16384/FeedbackTypicality.lean) | Section 2, Proposition 1, Lemma 1 & Section 3.1 (`main.tex:154-160`, `334-363`, `501-505`) | `kolmogorov_maximal_ineq_bernoulli`, `prop1_optimalStrategy_exceed_le`, `lemma1_feedback_typicality`, `sdmc_triple_type_concentrate`, `eqb_literal_counterexample` |
| [`ISACModel.lean`](Papers/arxiv_2507_16384/ISACModel.lean) | Section 3, Definition 1 & Appendix B (`main.tex:375-467`, `743-758`) | `ISACCode`, `augSDMCChannel`, `liftFeedbackStrategy`, `isacJointPMF`, `IsISACAchievable`, `optimalStateEstimator`, `isacExcessDistProb_optimalStateEstimator_le`, `goodMessages`, `card_goodMessages_ge` |
| [`ISACConverse.lean`](Papers/arxiv_2507_16384/ISACConverse.lean) | Section 3.1 & Appendix C (`main.tex:448-510`, `772-801`) | `isacTypicalSet`, `isacTypicalProb`, `delta_lower_bound`, `expurgatedJointPMF`, `tildeYAvgPMF`, `rate_fano_upper_bound` |
| [`ISACSubsequenceLimit.lean`](Papers/arxiv_2507_16384/ISACSubsequenceLimit.lean) | Section 3.1, Lemma 3 & Appendix D (`main.tex:525-533`, `805-910`) | `expurgatedAvgTripleType`, `abs_expurgatedAvgTripleType_sub_le`, `condEntropyRVReal_tildeY_ge`, `lemma3_subsequence_limit` |
| [`ISACMainTheorem.lean`](Papers/arxiv_2507_16384/ISACMainTheorem.lean) | Section 3, Theorem 1 & Remark 2 (`main.tex:414-428`, `433-554`) | `isac_converse`, `isac_converse_eq`, `isac_converse_fails_when_eps_add_delta_ge_one` |
| [`ISACDegradedFeedback.lean`](Papers/arxiv_2507_16384/ISACDegradedFeedback.lean) | Section 3, Remark 3 (`main.tex:430-432`) | `DegradedISACCode`, `IsDegradedISACAchievable`, `IsDetDegradedISACAchievable`, `degraded_isac_converse`, `degraded_isac_converse_eq`, `det_degraded_isac_converse`, `det_degraded_isac_converse_eq`, `det_degraded_isac_converse_fails_when_eps_add_delta_ge_one`, `degraded_isac_converse_fails_when_eps_add_delta_ge_one` |

## Upstream Carrier Reuse

Channel and information-theoretic quantities are built directly on canonical `PaperLib.InformationTheory` and `TauCeti.Probability` carriers:
- `InformationTheory.DiscreteChannel` (`X → PMF Y`)
- `InformationTheory.marginalStateChannel`, `InformationTheory.stateAwareChannel`, `InformationTheory.channelOutputPMF`, `InformationTheory.channelMutualInfo`
- `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.shannonEntropyRVReal`, `InformationTheory.condEntropyRVReal`, `InformationTheory.mutualInfoRV`
- `TauCeti.Probability.ProbabilityMassFunction.Finite`
