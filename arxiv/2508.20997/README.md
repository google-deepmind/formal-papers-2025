# Formalization of `arXiv:2508.20997v1`: Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, dynamic programming outer bound,
memoryless single-slot reductions, and posterior coded beam acquisition inner bound in
`arXiv:2508.20997v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms or unproven assumptions.

> **Important scope note (refuted multi-slot and general claims)**: While all definitions,
> single-slot ($\mathsf{Q} = 1$) results, per-belief dynamic programming optimality, and sufficient
> conditions are formally proved, several key claims of `arXiv:2508.20997v1` are **formally
> refuted** in their stated generality under standard Lean axioms — in particular Proposition 1
> (Section III-B) for $\mathsf{Q} \ge 2$, the equivalence between Algorithm 1's per-belief DP value
> and Definition 2's marginal-constraint sensing capacity for $\mathsf{Q} \ge 2$, the
> adaptive-feedback entropy identity (`lines 266–268`) for $\mathsf{Q} \ge 2$, the
> alignment-indicator data-processing inequality (`line 332`) for unequal per-beam powers, and the
> zero-mean Gaussian-input miss-detection distribution claim (`line 702`). See
> `## Formalization Notes` below for exact theorem statements and source line references.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source
`GBP-ISIT2025-v3.tex` of `arXiv:2508.20997v1` (*On the Sensing
Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback*, Siyao Li, Shuangyang
Li, and Giuseppe Caire). Every mathematical claim discrepancy (Items 2–7) is paired with both the
exact validity theorem and a verified counterexample in `namespace Papers.arxiv_2508_20997` under
standard Lean axioms.

### 1. Notation in Equation (6) vs. Definition 2 (`GBP-ISIT2025-v3.tex:250`, `GBP-ISIT2025-v3.tex:255`, `GBP-ISIT2025-v3.tex:308`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:250`, `GBP-ISIT2025-v3.tex:255`, `GBP-ISIT2025-v3.tex:308`)**:
  Definition 2 denotes the sensing rate of a given policy by
  $\Upsilon(B, \mathsf{Q})$ (line 250) and the maximized sensing capacity by
  $\Omega(B, \mathsf{Q})$ (line 255), whereas Equation (6) (line 308)
  writes $\Upsilon(B, \mathsf{Q}) = \max_{P_{\underline{X}^{\mathsf{Q}} \| Z^{\mathsf{Q}}} \in
  \mathcal{B}} I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$ for the
  single-block capacity.
- **Formalization (`SystemModel.lean`)**:
  `blockSensingRate` and `multiBlockSensingRate` formalize the unmaximized sensing rate, while
  `sensingCapacity` formalizes $\Omega(B, \mathsf{Q})$, and `sensingCapacity_eq_sSup_multiBlock`
  proves that the $\ell$-block supremum of Definition 2 equals the single-block supremum of
  Equation (6) for every $\ell > 0$.

### 2. Adaptive Feedback Conditioning in $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$ (`GBP-ISIT2025-v3.tex:266`, `GBP-ISIT2025-v3.tex:490`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:266–268`, `GBP-ISIT2025-v3.tex:490–494`, Equation (10))**:
  Lines 266–268 state that since $\underline{S} \sim P_{\underline{S}}$ is independent of
  $\underline{X}^{\mathsf{Q}}$, one has $I(\underline{S}; Z^{\mathsf{Q}} \mid
  \underline{X}^{\mathsf{Q}}) = H(\underline{S}) - H(\underline{S} \mid Z^{\mathsf{Q}},
  \underline{X}^{\mathsf{Q}})$, and Section III-A optimizes $H(\underline{S}) - H(\underline{S}
  \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}}) = I(\underline{S}; \underline{X}^{\mathsf{Q}},
  Z^{\mathsf{Q}})$. Under strictly causal feedback (Equation (1)) with $\mathsf{Q} \ge 2$,
  later inputs $\underline{X}_j$ depend on $Z^{j-1}$, which depends on $\underline{S}$, so
  $\underline{S}$ and $\underline{X}^{\mathsf{Q}}$ need not be marginally independent.
- **Formalization (`ChannelIdentities.lean`, `PowerConstraints.lean`)**:
  - `blockSensingRate_le_log_sub_condEntropy` proves the general upper bound
    $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}}) \le \log M - H(\underline{S}
    \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$ for all causal policies.
  - `blockSensingRate_eq_log_sub_condEntropy_of_indep`,
    `blockSensingRate_singleSlot_eq_log_sub_condEntropy`, and `blockJointPMF_indep_of_openLoop`
    establish exact equality whenever $\underline{S} \perp \underline{X}^{\mathsf{Q}}$ (in
    particular for $\mathsf{Q} = 1$ and for open-loop policies).
  - `Papers.arxiv_2508_20997.exists_adaptive_blockSensingRate_lt_log_sub_condEntropy` constructs a
    physical GBP AWGN two-slot ($M = 2$, $\mathsf{Q} = 2$, $q = 1$, $\nu = 3$, $B = 16$, $0 <
    P_{\mathrm{FA}}, P_{\mathrm{MD}} < 1/2$) codebook and admissible adaptive causal feedback policy
    on `gbpMatrixFeedbackPMF 3` and `gbpMatrixPower` where $I(\underline{S}; Z^2 \mid
    \underline{X}^2) < \log 2 - H(\underline{S} \mid \underline{X}^2, Z^2)$.

### 3. True Alignment Indicator Data-Processing Inequality (`GBP-ISIT2025-v3.tex:332`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:332`, `GBP-ISIT2025-v3.tex:317`)**:
  Line 332 states $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}}) \le
  I(\underline{S}; T^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$, where Equation (7)
  (line 317) defines the binary indicator $T_j = \mathbbm{1}\{\frac{1}{q}
  \|\underline{S}^T \underline{X}_j\| > 0\}$. Because $T_j$ records only whether the aligned row of
  $\underline{X}_j$ is nonzero, whereas $Z_j = \mathbbm{1}\{\|\underline{Y}_j\|^2 > \nu\}$ depends
  on the magnitude $\|\underline{S}^T \underline{X}_j\|^2$, the conditional Markov chain
  $\underline{S} - (\underline{X}^{\mathsf{Q}}, T^{\mathsf{Q}}) - Z^{\mathsf{Q}}$ requires $Z_j$ to
  depend on $\underline{S}$ only through $(\underline{X}_j, T_j)$ (e.g., equal per-beam power across
  all active beams).
- **Formalization (`ChannelIdentities.lean`)**:
  - `condMutualInfo_le_indicator_of_markov` and `blockSensingRate_le_indicator_of_factor` prove the
    inequality whenever the feedback channel factors through $(\underline{X}_j, T_j)$.
  - `Papers.arxiv_2508_20997.exists_unequal_power_dpi_counterexample` exhibits a single-slot ($M =
    2$, $\mathsf{Q} = 1$, $q = 1$, $\nu = 3$, $P_{\mathrm{FA}} < 1/2$) matrix $\underline{X}_1$
    assigning distinct nonzero amplitudes ($1$ and $4$) to the two beams on
    `gbpMatrixFeedbackPMF 3`, so that $T_1 \equiv 1$ gives $I(\underline{S}; T_1 \mid
    \underline{X}_1) = 0$ while the energy-threshold feedback satisfies $I(\underline{S}; Z_1 \mid
    \underline{X}_1) > 0$.

### 4. Complex AWGN Normalization and Gaussian-Input Chi-Squared Law (`GBP-ISIT2025-v3.tex:181`, `GBP-ISIT2025-v3.tex:336`, `GBP-ISIT2025-v3.tex:343`, `GBP-ISIT2025-v3.tex:702`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:181`, `GBP-ISIT2025-v3.tex:215`, `GBP-ISIT2025-v3.tex:336`, `GBP-ISIT2025-v3.tex:343`, `GBP-ISIT2025-v3.tex:702`)**:
  1. Line 181 defines $\mathcal{CN}(\mu, \sigma^2)$ via density $(\pi \sigma^2)^{-1}
     e^{-\|x - \mu\|^2 / \sigma^2}$, so for $\underline{N} \sim \mathcal{CN}(\mathbf{0},
     \mathbb{I}_q)$ (line 215) each real and imaginary coordinate has variance $1/2$. Consequently,
     $2\|\underline{Y}\|^2$ (rather than $\|\underline{Y}\|^2$) follows the standard chi-squared
     law $\chi^2_{2q}$ under $\mathcal{H}_0$ and $\chi^2_{2q}(2\|\underline{\mu}\|^2)$ under a
     deterministic pilot vector $\underline{\mu}$ (Equations (8)–(9)).
  2. Line 702 states that the miss-detection probability in Equation (9) ($F_{\chi^2_{2q}
     (\sigma_m^2)}(\nu)$) remains unchanged when the transmitted signal on the selected beam follows
     zero-mean Gaussian $\mathcal{CN}(\mathbf{0}, \frac{\sigma_m^2}{q}\mathbb{I}_q)$. Under i.i.d.
     zero-mean circular complex Gaussian input plus independent $\mathcal{CN}(\mathbf{0},
     \mathbb{I}_q)$ noise, however, $\underline{Y} \sim \mathcal{CN}(\mathbf{0}, (1 +
     \frac{\sigma_m^2}{q})\mathbb{I}_q)$ has scaled central chi-squared energy $(1 +
     \frac{\sigma_m^2}{q})\chi^2_{2q}$ rather than a noncentral chi-squared distribution.
- **Formalization (`PhysicalChannel.lean`)**:
  - `map_two_mul_normSq_properComplexGaussianMeasure_zero`,
    `map_two_mul_normSq_shift_properComplexGaussianMeasure`, `falseAlarmProb_eq_one_sub_cdf`, and
    `missDetectionProb_eq_cdf` establish the exact $2\|\underline{Y}\|^2$ central and noncentral
    chi-squared identities on `properComplexGaussianMeasure` and `noncentralChiSquaredMeasure`,
    while `Papers.arxiv_2508_20997.falseAlarmProb_ne_unscaled_chiSquared_cdf` ($q = 1$, $\nu = 3$,
    $P_{\mathrm{FA}} < 1/2$) verifies the strict discrepancy from the unscaled expression $1 -
    F_{\chi^2_{2q}}(\nu)$.
  - `map_two_mul_normSq_gaussianInput_eq` and `map_two_mul_normSq_gaussianInput_conv_eq` derive the
    scaled central law $(1 + \frac{\sigma_m^2}{q})\chi^2_{2q}$ for zero-mean Gaussian inputs plus
    independent AWGN, and
    `Papers.arxiv_2508_20997.gaussianInput_chiSquared_variance_ne_noncentral` together with
    `Papers.arxiv_2508_20997.gaussianInput_chiSquared_cdf_ne_noncentral_witness` ($q = 1$, $\nu =
    3$, $2\nu = 6$, $P_{\mathrm{FA}} < 1/2$, comparing $\chi^2_2(32)$ against both unscaled
    $\sigma_m^2 = 32$ and equal-mean $2\sigma_m^2$-repaired $\sigma_m^2 = 16$) prove that its
    variance and CDF differ strictly from $\chi^2_{2q}(\sigma_m^2)$.

### 5. Marginal vs. Per-Belief Power Constraints in Dynamic Programming (`GBP-ISIT2025-v3.tex:262` vs. `GBP-ISIT2025-v3.tex:613`, `GBP-ISIT2025-v3.tex:637`, `GBP-ISIT2025-v3.tex:651`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:262`, `GBP-ISIT2025-v3.tex:613–663`)**:
  Definition 2 (line 262) imposes the marginal per-slot expected cost
  constraint $\mathbb{E}[b(\underline{X}_j)] \le B$, whereas Section III-A and Algorithm 1
  (lines 613, 624, 637, 651) restrict each stage action at
  posterior belief $\underline{k}_{t-1}$ to satisfy $\pi_t \in \mathcal{B}$ pointwise in
  $\underline{k}_{t-1}$ (conditional per-belief cost $\mathbb{E}_{\pi_t(\cdot \mid
  \underline{k}_{t-1})}[b(\underline{X}_t)] \le B$). In addition, Equation (10) (line 494) has a
  minor subscript typo $z_i$ for $z_j$ inside $\prod_{j=1}^{\mathsf{Q}}$, and Algorithm 1
  (lines 637–638, 648, 656) omits the stage reward $r_{\mathsf{Q}}$ at initialization, writes a
  forward loop index $t = 1 : \mathsf{Q}$ in line 648 instead of backward recursion, and writes
  $\max$ for $\arg\max$ in line 656.
- **Formalization (`DynamicProgramming.lean`, `HistoryPolicies.lean`, `PowerConstraints.lean`, `SingleSlotBound.lean`)**:
  - `dpBellmanValue`, `sSup_dpMarkovPolicyValue_eq_dpBellmanValue`,
    `sSup_dpHistoryPolicyValue_eq_dpBellmanValue`,
    `exists_optimal_stagePolicy_of_admissibleStagePolicies`, and
    `Papers.arxiv_2508_20997.exists_optimal_markovPolicy_eq_dpBellmanValue` formalize the backward
    Bellman recursion and prove exact optimality and attainment by an optimal belief-Markov policy
    sequence $\underline{\pi}^\star$ over all per-belief admissible history-dependent and
    belief-Markov policies.
  - `admissibleHistoryPolicies_subset_admissibleMarginalPolicies` proves that per-belief
    admissibility implies marginal admissibility, and `sensingCapacity_singleSlot_eq_dpBellmanValue`
    proves that the two optima coincide when $\mathsf{Q} = 1$.
  - For $\mathsf{Q} \ge 2$,
    `Papers.arxiv_2508_20997.exists_marginalPolicy_strictly_beats_dpBellmanValue` ($M = 3$,
    $\mathsf{Q} = 2$, $B = 1$) and
    `Papers.arxiv_2508_20997.exists_physical_marginalPolicy_strictly_beats_dpBellmanValue` ($M = 2$,
    $\mathsf{Q} = 2$, $q = 1$, $\nu = 3$, $B = 8$, $0 < P_{\mathrm{FA}}, P_{\mathrm{MD}} < 1/2$ on
    `gbpMatrixFeedbackPMF 3` and `gbpMatrixPower`) construct marginally admissible open-loop
    policies whose `blockSensingRate` (and `sensingCapacity`) strictly exceeds the per-belief
    Bellman value `dpBellmanValue`. Downstream results not formalized (depending on Algorithm 1's
    marginal-constraint equivalence for $\mathsf{Q} \ge 2$): None.

### 6. Detection Inequality Direction at $\nu \ge 2q$ (`GBP-ISIT2025-v3.tex:736` vs. `GBP-ISIT2025-v3.tex:339`, `GBP-ISIT2025-v3.tex:786`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:736`, `GBP-ISIT2025-v3.tex:339`, `GBP-ISIT2025-v3.tex:745`, `GBP-ISIT2025-v3.tex:749`, `GBP-ISIT2025-v3.tex:786`)**:
  Line 736 states that $n_{z^0}$ is selected so that both the FA and MD probabilities are greater
  than $0.5$ and that $\nu > 2q$ ensures $P_{\mathrm{FA}} > 0.5$, whereas lines 339 and 786 state
  the intended condition $P_{\mathrm{FA}} < 0.5$ and $P_{\mathrm{MD}} < 0.5$ (equivalently
  $P_{Z_j \mid T_j}(t_j \mid t_j) > 0.5 > P_{Z_j \mid T_j}(\bar{t}_j \mid t_j)$). In addition,
  Equation (16) (lines 745, 749) writes $d_{z^j}$ for the
  previous candidate count $d_{z^{j-1}}$.
- **Formalization (`PosteriorCoding.lean`)**:
  - `Papers.arxiv_2508_20997.binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le` proves
    via the Chen–Rubin gamma median inequality that for every integer $q \ge 1$ and threshold $\nu
    \ge 2q$, $P_{\mathrm{FA}} = 1 - F_{\chi^2_{2q}}(\nu) < 1/2$.
  - `posterior_strictly_maximized_on_matching_branch` and `eq_trueAlignmentCandidateSet_of_max_posterior`
    prove that $P_{Z_k \mid T_k}(t_k \mid t_k) > 1/2$ strictly maximizes the posterior beam
    probability on the matching candidate branch $t^j = z^j$ (yielding $\mathcal{B}_{z^j} =
    \mathcal{B}_{t^j = z^j}$ and $\mathcal{B}_{z^j}^{t^j} = \emptyset$ for $t^j \ne z^j$), whereas
    `Papers.arxiv_2508_20997.prod_binaryFeedbackTransition_reversed_of_gt_one_half` shows that
    $P_{\mathrm{FA}} > 1/2$ and $P_{\mathrm{MD}} > 1/2$ strictly reverse this ordering.

### 7. Multi-Slot ($\mathsf{Q} \ge 2$) Off-Branch Cardinalities and Sensing Rate in Proposition 1 (`GBP-ISIT2025-v3.tex:804`, `GBP-ISIT2025-v3.tex:817`)

- **Source (`arXiv:2508.20997v1`, `GBP-ISIT2025-v3.tex:804–832`, Proposition 1)**:
  Line 804 applies the symmetric binary tree recurrence $m_{t^j} = (2 t_j - 1) n_{t^{j-1}} +
  (1 - t_j) m_{t^{j-1}}$ to every $t^j \in \{0, 1\}^j$, and Proposition 1 expresses the sensing
  rate $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})$ as a sum over all
  $(z^{\mathsf{Q}}, t^{\mathsf{Q}}) \in \{0, 1\}^{\mathsf{Q}} \times \{0, 1\}^{\mathsf{Q}}$ weighted
  by $m_{t^{\mathsf{Q}}} / M$. For $\mathsf{Q} \ge 2$:
  1. Along the active feedback branch $t^j = z^j$, $|\mathcal{B}_{z^j}| = m_{z^j}$ holds, but on any
     mismatched branch $t^{j-1} \ne z^{j-1}$, the next probed subset $\mathcal{B}_j^e \subseteq
     \mathcal{B}_{z^{j-1}}$ is disjoint from $\mathcal{B}_{t^{j-1}}$, giving
     $|\mathcal{B}_{(t^{j-1}, 1)}| = 0$ and $|\mathcal{B}_{(t^{j-1}, 0)}| = |\mathcal{B}_{t^{j-1}}|$.
  2. Moreover, probing a nonempty subset inside $\mathcal{B}_{Z_1}(\underline{X}_1)$ at slot 2
     (whether deterministically or via the randomized uniform selection described in lines 736–737)
     has disjoint support between $Z_1 = 1$ and $Z_1 = 0$, so conditioning on
     $(\underline{X}_1, \underline{X}_2)$ determines $Z_1$ almost surely and bounds
     $I(\underline{S}; Z^2 \mid \underline{X}^2) \le H(Z_2) \le \log 2$.
- **Formalization (`CandidateTree.lean`, `InnerBound.lean`, `MultiSlotSeparation.lean`)**:
  - `beamProbingMatrix`, `gbpMatrixPower_beamProbingMatrix`, and
    `gbpMatrixFeedbackPMF_beamProbingMatrix` realize `probedBeamChannelKernel` on the physical GBP
    AWGN channel (`gbpMatrixFeedbackPMF` and `gbpMatrixPower`), and for $\mathsf{Q} = 1$,
    `blockSensingRate_closedLoopProbingPolicy_singleSlot_eq`,
    `closedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff`,
    `blockSensingRate_uniformClosedLoopProbingPolicy_singleSlot_eq`, and
    `uniformClosedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff` prove exact
    equality between Definition 2's `blockSensingRate` / `admissibleMarginalPolicies` on both
    deterministic `closedLoopProbingPolicy` and the literal randomized uniform
    `uniformClosedLoopProbingPolicy` and Proposition 1's `posteriorCodedSensingRate` /
    `IsPosteriorPowerFeasible`.
  - For $\mathsf{Q} \ge 2$, `card_trueAlignmentCandidateSet_active_branch`,
    `card_trueAlignmentCandidateSet_off_branch_true`,
    `card_trueAlignmentCandidateSet_off_branch_false`, and
    `Papers.arxiv_2508_20997.exists_off_branch_card_ne_candidateCountSeq` formalize the active vs.
    off-branch cardinalities, while `blockSensingRate_twoSlot_le_log_two_of_disjoint_support`,
    `Papers.arxiv_2508_20997.exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`, and
    `Papers.arxiv_2508_20997.exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate` ($M =
    4$, $q = 1$, $\mathsf{Q} = 2$, $\nu = 6$, $B = 64$, $n_0 = 2$, $b \equiv 32$, realized on
    `gbpMatrixFeedbackPMF 3` via `beamProbingMatrix (q := 1) E 16`, with non-vacuity witness
    `Papers.arxiv_2508_20997.exists_nondegenerate_posteriorCodedScheme`) prove that under all
    standing assumptions `blockSensingRate` is at most $\log 2$ whereas `posteriorCodedSensingRate`
    strictly exceeds $\log 2$. Downstream results not formalized (depending on Proposition 1 for
    $\mathsf{Q} \ge 2$): None (Section IV contains only concluding prose with no additional theorem
    statements).

## Source & Attribution

- **Title**: *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback*
- **Author(s)**: Siyao Li, Shuangyang Li, Giuseppe Caire
- **Copyright**: Copyright © 2025 Siyao Li, Shuangyang Li, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20997 (`arXiv:2508.20997v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2508_20997` and are exported by
[`Papers/arxiv_2508_20997.lean`](Papers/arxiv_2508_20997/). Every compiled definition, equation,
lemma, algorithm, and proposition in Sections II–III of
`GBP-ISIT2025-v3.tex` is either formally proved (under exact
sufficient hypotheses) or formally refuted with verified counterexamples under standard Lean axioms
(Section I is introductory prose and Section IV is a concluding summary containing no additional
mathematical definitions, figures, or theorem statements):

1. **Physical GBP AWGN Channel & Chi-Squared Feedback Laws**
   ([`PhysicalChannel.lean`](Papers/arxiv_2508_20997/PhysicalChannel.lean)):
   - Forward model $\underline{Y} = \underline{S}^T \underline{X} + \underline{N}$
     (`oneHotState`, `gbpChannelOutput`, `gbpMatrixPower`, Equation (2)),
     energy-threshold feedback $Z = \mathbbm{1}\{\|\underline{Y}\|^2 > \nu\}$
     (`energyThresholdFeedback`, `gbpMatrixFeedbackPMF`, Equation (3)), and true alignment
     indicator $T_j = \mathbbm{1}\{\frac{1}{q}\|\underline{S}^T \underline{X}_j\| > 0\}$
     (`trueAlignmentIndicator`, `trueAlignmentSeq`, Equation (7)).
   - Measure-theoretic derivation from `properComplexGaussianMeasure` to `chiSquaredMeasure` and
     `noncentralChiSquaredMeasure` (`falseAlarmProb_eq_one_sub_cdf`, `missDetectionProb_eq_cdf`,
     `falseAlarmProb_ne_unscaled_chiSquared_cdf`, Definition 3, Equations (8)–(9)), plus exact
     scaled central chi-squared laws under zero-mean Gaussian signaling
     (`map_two_mul_normSq_gaussianInput_eq`, `map_two_mul_normSq_gaussianInput_conv_eq`).

2. **Causal Directed Policies, Estimators & Sensing Capacity**
   ([`SystemModel.lean`](Papers/arxiv_2508_20997/SystemModel.lean), [`ChannelIdentities.lean`](Papers/arxiv_2508_20997/ChannelIdentities.lean)):
   - Directed feedback policies (`CausalInputPolicy`, `directedPolicyProb`, Equation (1)),
     single- and $\ell$-block joint laws (`blockJointPMF`, `multiBlockJointPMF`), causal Markov
     property $\underline{S}_i - (\underline{X}_i^{j-1}, Z_i^{j-1}) - \underline{X}_{i,j}$
     (`blockJointPMF_condIndep_state_input`), per-block state estimators (`PerBlockEstimator`,
     Definition 1), and sensing rate and sensing capacity via
     `condMutualInfoRVReal` (`blockSensingRate`, `multiBlockSensingRate`, `sensingCapacity`,
     `sensingCapacity_eq_sSup_multiBlock`, Definition 2, Equation (6)).
   - Conditional-entropy bound $I(\underline{S}; Z^{\mathsf{Q}} \mid \underline{X}^{\mathsf{Q}})
     \le \log M - H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$ with equality
     under $\underline{S} \perp \underline{X}^{\mathsf{Q}}$
     (`blockSensingRate_le_log_sub_condEntropy`, `blockSensingRate_eq_log_sub_condEntropy_of_indep`)
     and alignment-indicator data-processing inequality (`condMutualInfo_le_indicator_of_markov`,
     `blockSensingRate_le_indicator_of_factor`).

3. **Posterior Belief Tracking, Dynamic Programming & Memoryless $\mathsf{Q} = 1$ Bound**
   ([`PosteriorBelief.lean`](Papers/arxiv_2508_20997/PosteriorBelief.lean),
   [`DynamicProgramming.lean`](Papers/arxiv_2508_20997/DynamicProgramming.lean),
   [`HistoryPolicies.lean`](Papers/arxiv_2508_20997/HistoryPolicies.lean),
   [`PowerConstraints.lean`](Papers/arxiv_2508_20997/PowerConstraints.lean),
   [`SingleSlotBound.lean`](Papers/arxiv_2508_20997/SingleSlotBound.lean)):
   - Simplified posterior distribution and block conditional entropy (`posteriorStateSimplified`,
     `blockCondEntropyExpansion`, `condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion`,
     Equations (10)–(11)), posterior belief vector and recursive Bayes update
     (`uniformInitialBelief`, `bayesStepFunc`, `iteratedPosteriorBelief`,
     `blockJointPMF_posterior_eq_iteratedPosteriorBelief`, Definition 4, Equation (12)).
   - Sufficiency of the posterior belief state (`stageReward_depends_only_on_belief`,
     `sSup_dpHistoryPolicyValue_eq_sSup_dpMarkovPolicyValue`, Lemma 1),
     Bellman value-iteration verification and exact optimal policy sequence attainment
     (`sSup_dpMarkovPolicyValue_eq_dpBellmanValue`, `sSup_dpHistoryPolicyValue_eq_dpBellmanValue`,
     `exists_optimal_stagePolicy_of_admissibleStagePolicies`,
     `exists_optimal_markovPolicy_eq_dpBellmanValue`, Algorithm 1), and
     marginal vs. per-belief power constraint analysis
     (`admissibleHistoryPolicies_subset_admissibleMarginalPolicies`,
     `exists_physical_marginalPolicy_strictly_beats_dpBellmanValue`).
   - Memoryless single-slot ($\mathsf{Q} = 1$) conditional entropy, binary-entropy rate formula,
     Jensen upper bound, beam-index permutation invariance, and equivalence between
     `sensingCapacity` and `dpBellmanValue` (`condEntropy_singleSlot_eq`,
     `sensingRate_singleSlot_eq`, `sensingRate_singleSlot_le_jensen`,
     `blockSensingRate_singleSlot_le_jensen`, `sensingCapacity_singleSlot_eq_dpBellmanValue`,
     Section III-A).

4. **Posterior Coded Beam Acquisition Inner Bound**
   ([`PosteriorCoding.lean`](Papers/arxiv_2508_20997/PosteriorCoding.lean),
   [`CandidateTree.lean`](Papers/arxiv_2508_20997/CandidateTree.lean),
   [`InnerBound.lean`](Papers/arxiv_2508_20997/InnerBound.lean),
   [`MultiSlotSeparation.lean`](Papers/arxiv_2508_20997/MultiSlotSeparation.lean)):
   - Semi-bisection beam count (`semiBisectionBeamCount`, Equation (16)),
     true-alignment partition (`trueAlignmentCandidateSet`, `posteriorTrueInterSet`,
     Section III-B), chi-squared binary feedback kernel (`binaryFeedbackTransition`,
     `gbpMatrixFeedbackPMF_eq_binaryFeedbackTransition_PMF`, Section III-B), median
     bound $2q \le \nu \Rightarrow P_{\mathrm{FA}} < 1/2$
     (`binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le`), and posterior likelihood
     dominance on the matching branch (`posterior_strictly_maximized_on_matching_branch`,
     `eq_trueAlignmentCandidateSet_of_max_posterior`).
   - Candidate-count recurrence (`candidateCountSeq`), active vs. off-branch cardinalities
     (`card_trueAlignmentCandidateSet_active_branch`,
     `card_trueAlignmentCandidateSet_off_branch_true`), short-term power constraint
     (`slotExpectedProbingEnergy`, `IsPosteriorPowerFeasible`, Section III-B), and
     both deterministic (`closedLoopProbingPolicy`) and literal randomized uniform
     (`uniformClosedLoopProbingPolicy`) closed-loop policies with physical pilot matrix bridges
     (`probedBeamChannelKernel`, `beamProbingMatrix`, `gbpMatrixPower_beamProbingMatrix`,
     `gbpMatrixFeedbackPMF_beamProbingMatrix`).
   - Proposition 1 optimization objective (`posteriorCodedSensingRate`,
     `posteriorCodedMaxSensingRate`, Proposition 1), exact $\mathsf{Q} = 1$
     equivalence with `singleSlotSensingRate` and `blockSensingRate` for both deterministic and
     randomized uniform policies (`blockSensingRate_closedLoopProbingPolicy_singleSlot_eq`,
     `blockSensingRate_uniformClosedLoopProbingPolicy_singleSlot_eq`,
     `posteriorCodedSensingRate_singleSlot_le_sensingCapacity`), and non-degenerate $\mathsf{Q} = 2$
     inhabitation and multi-slot separation (`exists_nondegenerate_posteriorCodedScheme`,
     `exists_multiSlot_closedLoop_lt_posteriorCodedSensingRate`,
     `exists_multiSlot_uniformClosedLoop_lt_posteriorCodedSensingRate`).
