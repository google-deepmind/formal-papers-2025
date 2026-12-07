# Analysis of Semantic Communication for Logic-based Hypothesis Deduction (`arXiv:2508.21755v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, lemmas, and theorems of
Ahmet Faruk Saz, Siheng Xiong, and Faramarz Fekri, *Analysis of Semantic Communication for
Logic-based Hypothesis Deduction*, `arXiv:2508.21755v2` (`cs.IT`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Analysis of Semantic Communication for Logic-based Hypothesis Deduction*
- **Author(s)**: Ahmet Faruk Saz, Siheng Xiong, Faramarz Fekri
- **Copyright**: Copyright © 2025 Ahmet Faruk Saz, Siheng Xiong, Faramarz Fekri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21755 (`arXiv:2508.21755v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Paper**: Ahmet Faruk Saz, Siheng Xiong, and Faramarz Fekri, *Analysis of Semantic
  Communication for Logic-based Hypothesis Deduction*, `arXiv:2508.21755v2` (`cs.IT`).

### 1. Theorem 1 (`main.tex`, lines 175–188, Equation 3)

- **Source location**: `main.tex:175-188` (Theorem 1, and Equation 3), building on Definitions 1–3 (`main.tex:104-165`), in
  `arXiv:2508.21755v2`.
- **Statement in compiled TeX**:
  $$\varphi \;\equiv\; \bigvee_{\substack{C^{w,k} \in \mathcal{C} \\ C^{w,k} \models \varphi}} C^{w,k} \qquad (3)$$
  stated for every closed first-order general sentence $\varphi \in \mathcal{L}$ over countably
  infinite relational models $\mathcal{M} = \langle \mathbf{E}, J \rangle$.
- **Discrepancy (depth-2 constituent-fragment restriction)**:
  Definitions 1–3 (`main.tex:104-165`) define depth-2 binary relational constituents without
  equality (`QSentenceIndex`, `AttributiveIndex`, `ConstituentIndex`), including both positive
  ($\delta_{k, C_A} = +1$) and negative ($\delta_{k, C_A} = -1$) polarity clauses so that every
  model satisfies a unique constituent (`existsUnique_constituentHolds`). However, depth-2
  constituents without equality only distinguish sentences in the Boolean constituent fragment
  `IsConstituentFragment`, rather than arbitrary closed first-order sentences $\varphi \in \mathcal{L}$
  (cf. Hintikka's full distributive normal forms, which require increasing quantifier depth $d$
  matching the quantifier rank of $\varphi$ as well as equality/identity atoms). On the countably
  infinite domain $\mathbf{E} = \mathbb{N}$ (`Infinite ℕ`) with a single binary predicate
  $\mathcal{I}_P = \mathrm{Unit}$, both
  $\varphi_{\mathrm{refl}} = \exists x, R(x, x)$ and
  $\varphi_{\mathrm{tri}} = \exists x\, y\, z, (R(x, y) \land R(y, z) \land R(z, x))$ (even
  restricted to irreflexive symmetric graphs) separate relational worlds realizing the exact same
  depth-2 constituent `worldConstituent R₁ = worldConstituent R₂`, and therefore cannot be
  equivalent to any disjunction of depth-2 constituents.
- **Compiling Lean counterexamples and amended theorems** (`Papers/arxiv_2508_21755/FOLWorld.lean`):
  - Depth-2 representability counterexamples on $\mathbf{E} = \mathbb{N}$:
    `Papers.arxiv_2508_21755.theorem1_reflexive_loop_not_constituent_representable` and
    `Papers.arxiv_2508_21755.theorem1_triangle_not_constituent_representable`.
  - Sharp Hintikka constituent representation theorem on `IsConstituentFragment` /
    `IsConstituentDetermined` (including the exact necessity-and-sufficiency characterization):
    `Papers.arxiv_2508_21755.fol_representation_in_infinite_world`,
    `Papers.arxiv_2508_21755.fol_representation_in_infinite_world_of_isConstituentDetermined`,
    `Papers.arxiv_2508_21755.fol_representation_in_infinite_world_iff`, and
    `Papers.arxiv_2508_21755.fol_representation_in_infinite_world_semantic`.

### 2. Section V Optimization Equivalence, KKT Uniqueness, and Remark 5 (`main.tex`, lines 310–317, 332–336, and 355–357)

- **Compiled source locations**: `main.tex:310-317` (Eqs. 14–15), `main.tex:332-336` (Eq. 19), and
  `main.tex:355-357` (Remark 5, *Symmetry Assumption*), in `arXiv:2508.21755v2`.
- **Statements in compiled TeX**:
  - `main.tex:314-317`: "minimizing $\mathcal{L}_{\text{KL}}$ is equivalent to minimizing
    $\mathbb{C}(p_t, p_r)$, or (after simplifying logarithm) maximizing:
    $\max_{\{n_j'\}} \sum_{w=f}^K p_t(w) \cdot p_r(w)$."
  - `main.tex:332-336`: "Therefore, the unique solution satisfying all KKT conditions
    simultaneously must be symmetric: $n_j'^* = B / f$, for all $j = 1, \dots, f$ ... Given the
    symmetry, this stationary point corresponds to the global optimum of the relaxed problem."
  - `main.tex:355-357` (Remark 5): "The global optimality of the symmetric allocation in (19)
    follows under the assumption that the feasible set is permutation invariant..."
- **Discrepancies**:
  1. **Cross-entropy vs. alignment inner product (`main.tex:314-317`, Eqs. 14–15)**:
     Minimizing cross-entropy $\mathbb{C}(p_t, p_r) = -\sum_{w=f}^K p_t(w) \log p_r(w)$ is not
     equivalent to maximizing the inner product $\sum_{w=f}^K p_t(w) p_r(w)$. For $f = 2$,
     $K = 3$, $p_t = (2/3, 1/3)$, $p_{r,A} = (2/3, 1/3)$, and $p_{r,B} = (9/10, 1/10)$, $p_{r,A}$
     has strictly smaller KL divergence and cross-entropy, while $p_{r,B}$ has strictly larger
     inner product $\sum_w p_t(w) p_r(w)$.
  2. **Non-uniqueness of symmetric KKT points (`main.tex:332-335`, Eq. 19)**:
     Permutation invariance implies that all partial derivatives $\partial \mathcal{L} / \partial n_k'$
     agree at symmetric allocations (`kkt_stationary_symmetricAllocation`), not that every KKT
     stationary point is symmetric. When $f = 2$, $K = 3$, $\lambda = 6$, $\alpha_t = 5$,
     $n_t = (1, 4)$ ($p_t(2) = p_t(3) = 1/2$), $B = 2$, and $\alpha_r > 0$, the alignment
     objective is constant on positive allocations and the asymmetric feasible point $(1/2, 3/2)$
     satisfies every KKT stationarity condition with $\mu = 0$.
  3. **Non-concavity and non-optimality of symmetric KKT points (`main.tex:336, 355-357`)**:
     Because `alignmentObjective` is not concave in $n'$ for general $p_t$, permutation invariance
     of the objective and box-simplex constraint set does not imply global optimality of the
     symmetric stationary point. For $f = 2$, $K = 3$, $\lambda = 6$, $\alpha_t = 3$, $n = (1, 1)$
     (identical symmetric capacities matching the transmitter counts), $B = 1$, any $\alpha_r > 0$,
     and $p_t = \mathrm{hintikkaPosterior}\, 3\, 3\, 6\, (1, 1)$
     ($p_t(2) = 45/101 < 56/101 = p_t(3)$), the asymmetric feasible allocation $(1/4, 3/4)$
     achieves a strictly higher alignment objective than $(1/2, 1/2)$.
- **Compiling Lean counterexamples and amended theorems**
  (`Papers/arxiv_2508_21755/SingleRoundWaterFilling.lean`):
  - Counterexamples:
    `Papers.arxiv_2508_21755.widthCrossEntropy_alignmentObjective_discrepancy`,
    `Papers.arxiv_2508_21755.kkt_stationary_asymmetric_counterexample`, and
    `Papers.arxiv_2508_21755.symmetricAllocation_not_global_max_counterexample`.
  - Repaired optimality in the minimal-width ($w = f$) and product-maximization regimes (for
    alignment objective, cross-entropy, and KL divergence), plus exact Euclidean box-simplex
    projection equivalence:
    `Papers.arxiv_2508_21755.alignmentObjective_le_symmetricAllocation_of_eq_f`,
    `Papers.arxiv_2508_21755.prod_le_prod_continuousWaterFill`,
    `Papers.arxiv_2508_21755.alignmentObjective_le_continuousWaterFill_of_eq_f`,
    `Papers.arxiv_2508_21755.widthCrossEntropy_continuousWaterFill_le_of_eq_f`,
    `Papers.arxiv_2508_21755.widthKLDiv_continuousWaterFill_le_of_eq_f`,
    `Papers.arxiv_2508_21755.continuousWaterFill_eq_boxSimplexProj_symmetricAllocation`, and
    `Papers.arxiv_2508_21755.isMinOn_half_norm_sq_continuousWaterFill`.

### 3. Lemma 2 (`main.tex`, lines 397–405, Equation 24)

- **Source location**: `main.tex:397-405` (Lemma 2 and Equation 24), in `arXiv:2508.21755v2`.
- **Statement in compiled TeX**:
  $$\max_{j=1,\dots,f} \left| N_j^{(T')} - \mathrm{WF}_j^{(T')} \right| = \mathcal{O}\left(\frac{f}{T'}\right). \qquad (24)$$
- **Note**:
  Equation (24) writes the $\mathcal{O}(f / T')$ bound for the unnormalized cumulative count
  difference $N_j^{(T')} - \mathrm{WF}_j^{(T')}$ (both summing to $T' B$) rather than for the
  per-round normalized empirical allocation $\frac{1}{T'} N_j^{(T')} - \frac{1}{T'} \mathrm{WF}_j^{(T')}$,
  and omits the hypothesis that the candidate pool $\mathbf{M}$ contains messages able to track the
  per-round water-filling target:
  1. In the integer allocation model of Section V (`main.tex:319`, $n_j' \in \mathbb{Z}_{\ge 0}$),
     each cumulative count $N_j^{(T')}$ is an integer, whereas the continuous water-filling target
     $\mathrm{WF}_j^{(T')}$ for budget $T' B$ need not be an integer. For $f = 2$, $B = 1$,
     $n_1 = n_2 \ge T'$, and $T' = 2k + 1$, $\mathrm{WF}_1^{(T')} = \mathrm{WF}_2^{(T')} = T' / 2$,
     so every integer cumulative vector $N^{(T')} \in \mathbb{Z}^2$ satisfies
     $\max_j |N_j^{(T')} - \mathrm{WF}_j^{(T')}| \ge 1/2$, which does not converge to $0$ as
     $T' \to \infty$.
  2. If the candidate pool $\mathbf{M}$ is an arbitrary finite set of valid budget-$B$ messages
     without a pool-diversity condition (e.g., every candidate in $\mathbf{M}$ equals $(B, 0)$),
     then every greedy schedule incurs $\max_j |N_j^{(T')} - \mathrm{WF}_j^{(T')}| = T' B / 2$,
     which grows linearly with $T'$.
  When $\mathbf{M}$ is complete over feasible single-round integer allocations (`IsCompleteIntegerPool`),
  greedy selection maintains a cumulative rounding invariant (`< 1 ≤ f`), and dividing by $T'$
  yields the $\mathcal{O}(f / T')$ per-round normalized convergence rate. (In addition, the
  parenthetical cross-references to Section VII.a and Section VII.b in the prose of Lemma 2 on
  `main.tex:398` and Lemma 3 on `main.tex:408` are transposed relative to the headings in
  Section VII on `main.tex:381` and `main.tex:388`.)
- **Compiling Lean counterexamples and amended theorems**
  (`Papers/arxiv_2508_21755/MultiRoundConvergence.lean`):
  - Counterexamples to the unnormalized literal bound:
    `Papers.arxiv_2508_21755.lemma2_unnormalized_integer_counterexample` and
    `Papers.arxiv_2508_21755.lemma2_arbitrary_pool_counterexample`.
  - Repaired unnormalized cumulative bound ($< 1 \le f$) and per-round normalized convergence rate
    ($\max_j |N_j^{(T')} / T' - \mathrm{WF}_j^{(T')} / T'| \le 1 / T' \le f / T'$):
    `Papers.arxiv_2508_21755.lemma2_shortTerm_cumulative_bound` and
    `Papers.arxiv_2508_21755.lemma2_shortTerm_normalized_rate`.

### 4. Lemma 3 (`main.tex`, lines 407–414, Equation 25)

- **Source location**: `main.tex:407-414` (Lemma 3 and Equation 25), in `arXiv:2508.21755v2`.
- **Statement in compiled TeX**:
  $$\max_{j=1,\dots,f} \left| N_j^{\text{final}} - \mathrm{WF}_j^{\text{final}} \right| = \mathcal{O}(1). \qquad (25)$$
- **Discrepancy (missing pool-diversity hypothesis and capacity-bound scaling)**:
  1. Without a pool-diversity/completeness assumption on the candidate pool $\mathbf{M}$, literal
     Lemma 3 ($\mathcal{O}(1)$ error as $T' \to \infty$) is false for the same reason as Lemma 2:
     for every $T' \ge 1$, $M \ge T'$, $f = 2$, $B \ge 0$, capacities $n_0, n_1 \ge T' B$, and valid
     candidate pool `pool _ = ![B, 0]`, an optimal $T'$-subset $\mathcal{S}^*$ exists yet every
     feasible $T'$-subset (and hence $\mathcal{S}^*$) incurs
     $\max_j |N_j^{\mathrm{final}} - \mathrm{WF}_j^{\mathrm{final}}| = T' B / 2$, which grows
     linearly in $T'$ whenever $B > 0$ (`lemma3_arbitrary_pool_counterexample`). Moreover, a
     finite-capacity box bound $\le C_{\max} = \max_j n_j$ (`lemma3_longTerm_uniform_bound`,
     `lemma3_longTerm_optimal_uniform_bound`) cannot remain $\mathcal{O}(1)$ as $T' \to \infty$,
     since candidate validity (`IsValidCandidate`) and subset feasibility force
     $T' B \le \sum_j n_j \le f C_{\max}$, i.e. $T' B / f \le C_{\max}$
     (`cmax_ge_mul_budget_div_of_isFeasibleCandidateSubset`).
  2. When $\mathbf{M}$ is complete over feasible single-round integer allocations
     (`IsIntegerPool` and `IsCompleteIntegerPool` with $T' B \le \sum_j n_j$), every optimal
     long-term $T'$-subset $\mathcal{S}^*$ satisfies the genuine $T'$- and capacity-independent
     bound $\max_j |N_j^{\mathrm{final}} - \mathrm{WF}_j^{\mathrm{final}}| < 1$ (and $\le 1$),
     which pairs with the $\ge 1/2$ granularity lower-bound witness for odd $T' = 2k + 1$
     (`lemma3_longTerm_granularity_witness`) to yield a sharp $\Theta(1)$ rate as $T' \to \infty$.
- **Compiling Lean counterexamples and amended theorems**
  (`Papers/arxiv_2508_21755/MultiRoundConvergence.lean`):
  - Arbitrary-pool counterexample and linear capacity lower bound:
    `Papers.arxiv_2508_21755.lemma3_arbitrary_pool_counterexample` and
    `Papers.arxiv_2508_21755.cmax_ge_mul_budget_div_of_isFeasibleCandidateSubset`.
  - Repaired $T'$-independent $\mathcal{O}(1)$ bound ($< 1$ and $\le 1$) under complete pools,
    existence, finite-capacity box bounds, and $\Omega(1)$ granularity floor:
    `Papers.arxiv_2508_21755.lemma3_longTerm_optimal_bound_of_complete`,
    `Papers.arxiv_2508_21755.exists_lemma3_longTerm_optimal_of_complete`,
    `Papers.arxiv_2508_21755.lemma3_longTerm_uniform_bound`,
    `Papers.arxiv_2508_21755.lemma3_longTerm_optimal_uniform_bound`,
    `Papers.arxiv_2508_21755.lemma3_longTerm_optimal_le_feasible`,
    `Papers.arxiv_2508_21755.lemma3_longTerm_granularity_lower_bound`, and
    `Papers.arxiv_2508_21755.lemma3_longTerm_granularity_witness`.

## Scope

- **Formalized version**: `arXiv:2508.21755v2`.
- **Covered sections**:
  - **Section III & Appendix C** (*Background on FOL, Inductive Probabilities, Semantic Information, and Model-Space Events*):
    Definitions 1–5 (Eqs. 1–2, 4–5) and Appendix C event probabilities wired to syntactic
    `FirstOrder.Language` formulas/sentences and `MeasureTheory.Measure` on relational models
    (`constituentHolds_iff_polarity`, `natCard_constituentIndex`, `sentenceEvent`, `sentenceProb`,
    `entailingConstituents`, `inductiveLogicalProb`, `sum_inductiveLogicalProb_constituent_eq_one`,
    `inductiveLogicalProb_eq_sum_entailingConstituents`, `contInfo`, `confirmingCount`,
    `entityTypeCount`), plus Theorem 1 (Eq. 3, with the depth-2 constituent-fragment restriction
    `IsConstituentFragment` proved, counterexampled on $\mathbb{N}$, and repaired in
    `## Formalization Notes`).
  - **Section IV** (*Node-to-Node Semantic Communication and Deductive Inference of Hypothesis*):
    SCLD message selection (Eq. 6) and receiver MAP deduction (Eq. 8) wired to
    `contInfo`/`inductiveLogicalProb` over syntactic conjunctions of messages
    (`isSCLDOptimalMessage_contInfo_iff`, `isMAPHypothesis_inductiveLogicalProb_iff`,
    `exists_isMAPHypothesis_inductiveLogicalProb`), width-indexed KL divergence bridged to
    `InformationTheory.discreteKLDiv` (Eq. 7), constituent count $K = 2^{4^{|\mathbf{P}|}}$
    (`totalAttributiveConstituentCount`, `totalAttributiveConstituentCount_eq_natCard_attributiveIndex`),
    Bayes' rule and Hintikka's Pochhammer–Gamma posterior over constituent widths (Eqs. 9–12),
    and the full Stirling asymptotic limit `hintikkaPosterior / approxPosterior → 1` along
    $\alpha \to \infty$ and $n_j \to \infty$ (Eqs. 13 and 17).
  - **Section V** (*Single Round Semantic Communication as Distribution Approximation*):
    KL divergence decomposition into cross-entropy and Shannon entropy (Eq. 14), permutation
    invariance, coordinatewise differentiability and KKT stationarity of $n_j'^* = B / f$
    (Eqs. 15–19), counterexamples to the KL/inner-product equivalence, KKT uniqueness, and
    unconditional global optimality of $n_j'^* = B / f$ (Remark 5, documented and repaired in
    `## Formalization Notes`), minimal-width ($w = f$) and product global optimality, truncated
    water-filling bridged to Euclidean box-simplex projection (`BoxProjection.boxSimplexProj`),
    and Lemma 1 ($\ell_\infty \le 1$ and $\ell_1 \le f$ rounding bounds, Eqs. 20–21).
  - **Section VI** (*Multi-Round Semantic Communication*):
    Long-term multi-round water-filling with budget $TB$, recursive short-term iterative
    water-filling against remaining capacities $r_j(t) = n_j - \sum_{\tau=1}^{t-1} n_j'^{(\tau)}$
    (Eq. 22), and exact additivity proving that $t$ consecutive continuous short-term rounds sum to
    a single-shot water-filling allocation for budget $tB$.
  - **Section VII** (*Message Selection Algorithm from Candidates*):
    Long-term subset selection from a candidate pool $\mathbf{M}$ minimizing
    $\|\sum_{m \in \mathcal{S}} \mathcal{A}^{(m)} - \mathrm{WF}^{\mathrm{final}}\|_\infty$ (Eq. 23)
    and greedy per-round sequential selection (`IsGreedyShortTermStep`, `exists_greedySchedule`).
  - **Section VIII** (*Convergence Analysis*):
    Lemma 2 (with the normalization and complete-pool repair documented in `## Formalization Notes`,
    Eq. 24) and Lemma 3 (arbitrary-pool counterexample, repaired $T'$-independent $< 1$ bound under
    `IsCompleteIntegerPool`, finite-capacity box bounds, optimal subset dominance, and $\Omega(1)$
    granularity lower-bound witness, Eq. 25, documented in `## Formalization Notes`), plus an
    end-to-end infinite-world non-vacuity witness (`intended_domain_pipeline_nonvacuity`).
  - **Section IX** (*Simulation Results and Discussion*): Empirical simulation plots over synthetic
    Dirichlet–multinomial runs (`plotty.png`) contain no additional mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section III.A | Definitions 1–3, Theorem 1 (Eqs. 1–3) | `Papers/arxiv_2508_21755/FOLWorld.lean` | `binaryRelLanguage`, `relWorldStructure`, `QSentenceIndex`, `qSentence`, `qSentenceFormula`, `AttributiveIndex`, `attributiveConstituent`, `attributiveConstituentFormula`, `ConstituentIndex`, `constituentWidth`, `conjunctiveConstituent`, `constituentHolds`, `constituentHolds_iff_polarity`, `constituentSentence`, `worldConstituent`, `existsUnique_constituentHolds`, `natCard_constituentIndex`, `IsConstituentFragment`, `fol_representation_in_infinite_world`, `fol_representation_in_infinite_world_iff`, `theorem1_reflexive_loop_not_constituent_representable`, `theorem1_triangle_not_constituent_representable` |
| Section III.B & App. C | Definitions 4–5 (Eqs. 4–5), Model Events | `Papers/arxiv_2508_21755/FOLWorld.lean` | `sentenceEvent`, `sentenceProb`, `sentenceProb_not`, `sentenceProb_sup`, `entailingConstituents`, `inductiveLogicalProb`, `sum_inductiveLogicalProb_constituent_eq_one`, `inductiveLogicalProb_eq_sum_entailingConstituents`, `contInfo`, `contInfoOfProb`, `inductiveLogicalProb_add_contInfo`, `confirmingCount`, `entityTypeCount`, `sum_entityTypeCount_worldConstituent_eq_length` |
| Section IV | Eqs. 6–13 | `Papers/arxiv_2508_21755/PosteriorDistribution.lean` | `IsSCLDOptimalMessage`, `exists_isSCLDOptimalMessage`, `isSCLDOptimalMessage_contInfo_iff`, `widthKLDiv`, `IsMAPHypothesis`, `isMAPHypothesis_inductiveLogicalProb_iff`, `exists_isMAPHypothesis_inductiveLogicalProb`, `totalAttributiveConstituentCount`, `totalAttributiveConstituentCount_eq_natCard_attributiveIndex`, `bayesPosterior`, `pochhammer`, `pochhammer_eq_Gamma_div_Gamma`, `realPochhammer`, `hintikkaPosterior`, `sum_choose_mul_hintikkaPosterior_eq_one`, `hintikkaPosterior_eq_bayesPosterior`, `stirlingPochhammer`, `approxExponent`, `approxCoeff`, `approxPosterior`, `hintikkaPosterior_stirling_eq_approxPosterior`, `tendsto_hintikkaPosterior_div_approxPosterior` |
| Section V | Eqs. 14–21, Lemma 1, Remark 5 | `Papers/arxiv_2508_21755/SingleRoundWaterFilling.lean` | `widthCrossEntropy`, `widthShannonEntropy`, `widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy`, `widthCrossEntropy_alignmentObjective_discrepancy`, `alignmentObjective`, `IsIntegerAllocationFeasible`, `IsContinuousAllocationFeasible`, `alignmentLagrangian`, `alignmentObjective_comp_perm`, `differentiableAt_alignmentObjective`, `symmetricAllocation`, `kkt_stationary_symmetricAllocation`, `kkt_stationary_asymmetric_counterexample`, `symmetricAllocation_not_global_max_counterexample`, `waterFillAtLevel`, `waterFillLevel`, `continuousWaterFill`, `continuousWaterFill_eq_boxSimplexProj_symmetricAllocation`, `prod_le_prod_continuousWaterFill`, `alignmentObjective_le_continuousWaterFill_of_eq_f`, `widthCrossEntropy_continuousWaterFill_le_of_eq_f`, `widthKLDiv_continuousWaterFill_le_of_eq_f`, `IsRoundedAllocation`, `exists_isRoundedAllocation`, `lemma1_rounding_linf_bound`, `lemma1_rounding_l1_bound`, `exists_lemma1_waterFill_rounding` |
| Sections VI–VIII | Eqs. 22–25, Lemmas 2–3 | `Papers/arxiv_2508_21755/MultiRoundConvergence.lean` | `longTermWaterFillLevel`, `longTermWaterFill`, `remainingCapacity`, `shortTermRemaining`, `shortTermWaterFill`, `shortTerm_cumulative_eq_longTermWaterFill`, `IsValidCandidate`, `subsetCumulativeAlloc`, `IsFeasibleCandidateSubset`, `IsLongTermOptimalSubset`, `exists_isLongTermOptimalSubset`, `scheduleCumulativeAlloc`, `IsGreedyShortTermStep`, `exists_greedySchedule_of_completeIntegerPool`, `lemma2_unnormalized_integer_counterexample`, `lemma2_arbitrary_pool_counterexample`, `lemma2_shortTerm_cumulative_bound`, `lemma2_shortTerm_normalized_rate`, `lemma3_longTerm_uniform_bound`, `lemma3_longTerm_optimal_uniform_bound`, `cmax_ge_mul_budget_div_of_isFeasibleCandidateSubset`, `lemma3_longTerm_optimal_le_feasible`, `lemma3_arbitrary_pool_counterexample`, `lemma3_longTerm_optimal_bound_of_complete`, `exists_lemma3_longTerm_optimal_of_complete`, `lemma3_longTerm_granularity_lower_bound`, `lemma3_longTerm_granularity_witness`, `intended_domain_pipeline_nonvacuity` |
