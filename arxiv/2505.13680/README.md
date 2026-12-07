# Weakest Bidder Types and New Core-Selecting Combinatorial Auctions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`, `arxiv.tex`), together with explicit counterexamples and exact repairs proved in `Papers/arxiv_2505_13680/CoreSlacks.lean` and `Papers/arxiv_2505_13680/DeviationProfiles.lean` (with downstream consequences in `Papers/arxiv_2505_13680/OptimalIncentives.lean`).

### 1. Theorem 3.1 (Second Part): Core-Membership Condition for Perturbed Weakest-Type Payments

- **Source Location**: `arxiv.tex`, Section 3, Theorem 3.1, lines 136–139 (`\label{theorem:impossibility}` in `arXiv:2505.13680v1`).
- **Formalization Declarations** (`Papers/arxiv_2505_13680/CoreSlacks.lean`, upstream Part 1 in `Papers/arxiv_2505_13680/RevenueEquivalence.lean`):
  - `Papers.arxiv_2505_13680.coreSlack_univ_eq_zero`
  - `Papers.arxiv_2505_13680.disjointFromBindingCoalitions_eq_singleton_empty`
  - `Papers.arxiv_2505_13680.counterexample_theorem_3_1_unamended`
  - `Papers.arxiv_2505_13680.perturbedWTPayment_mem_corePolytope_iff`
  - `Papers.arxiv_2505_13680.perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le`
  - `Papers.arxiv_2505_13680.exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`

#### Compiled Source Statement

The first sentence of Theorem 3.1 holds as stated (proved in `Papers.arxiv_2505_13680.not_exists_isIncentiveCompatibleOn_mem_corePolytope`): on a convex type space $\mathbf{\Theta}$, if $\vec{p}^{\mathrm{WT}}(\vec{v}) \notin \mathsf{Core}(\vec{v})$, then no efficient, incentive-compatible, individually rational core-selecting combinatorial auction exists.

The second part of Theorem 3.1 (`arxiv.tex`, lines 138–139 in `arXiv:2505.13680v1`) states verbatim:

> *"Otherwise, let $\mathfrak{C}\subseteq 2^N$ be the set of core constraints that $\vec{p}^{\mathrm{WT}}$ satisfies with equality. Let $\mathfrak{C}' = \{C'\subseteq N : C'\cap C=\emptyset~\forall C\in\mathfrak{C}\}$ and for $C'\in\mathfrak{C}'$ let $$s(C') = \sum_{i\in W\setminus C'}p_i^{\mathrm{WT}} - w(\vec{0},\vec{v}_{C'}) + \sum_{j\in C'}v_j(S_j^*)$$ be the slack of the $C'$-core constraint. Then for any $C'\in\mathfrak{C}'$ all prices in the set $$\left\{\left(\vec{p}^{\mathrm{WT}}_{W\cap C'}-\vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W\setminus C'}\right) : \|\vec{\varepsilon}\|_1\le s(C'),\vec{\varepsilon}\in\mathbb{R}_{\ge 0}^{W\cap C'}\right\}$$ are in the core and are attainable via an incentive compatible CA."*

#### Discrepancy and Concrete Counterexample (`counterexample_theorem_3_1_unamended`)

Two coupled issues arise in the compiled second part:
1. **Grand-coalition degeneracy**: At any efficient allocation $\vec{S}^*$, the grand coalition $C = N$ satisfies $W \setminus N = \emptyset$ and $w(\vec{0}, \vec{v}_N) = w(\vec{v}) = \sum_{j \in N} v_j(S_j^*)$, so $s(N) = 0$ identically (`coreSlack_univ_eq_zero`) and $N \in \mathfrak{C}$ (`univ_mem_bindingCoreCoalitions`). Consequently, the literal set $\mathfrak{C}' = \{C' \subseteq N : C' \cap C = \emptyset \;\forall C \in \mathfrak{C}\}$ collapses to $\{\emptyset\}$ (`disjointFromBindingCoalitions_eq_singleton_empty`), for which $W \cap \emptyset = \emptyset$.
2. **Insufficient slack bound even restricting $\mathfrak{C}$ to proper coalitions $C \subsetneq N$**: Reducing prices by $\vec{\varepsilon} \in \mathbb{R}_{\ge 0}^{W \cap C'}$ leaves $\sum_{i \in W \setminus C'} p_i$ unchanged, so $s(C')$ does not constrain $\vec{\varepsilon}$ at all; instead, the reduction decreases the left-hand side $\sum_{i \in W \setminus D} p_i$ of every *other* coalition $D \subseteq N$ with $(W \setminus D) \cap C' \neq \emptyset$.

In `counterexample_theorem_3_1_unamended`, consider the 2-item ($M = \{0, 1\}$), 2-bidder ($N = \{0, 1\}$) single-minded combinatorial auction with $B_0 = \{\emptyset, \{0\}\}$, $B_1 = \{\emptyset, \{1\}\}$, true valuations $v_0(\{0\}) = v_1(\{1\}) = 10$, and closed convex type space
$$
\mathbf{\Theta} = \{\vec{w} \in \mathbb{R}_{\ge 0}^{N \times 2^M} \mid w_0(\emptyset) = w_1(\emptyset) = 0,\; w_0(\{0\}) \in [5, 10],\; w_1(\{1\}) = 10,\; w_i(S) = 0 \text{ for } S \neq \{i\}\}.
$$
At the efficient allocation $\vec{S}^* = (\{0\}, \{1\})$ ($W = \{0, 1\}$, welfare $20$), $\vec{p}^{\mathrm{WT}}(\vec{v}) = (5, 10) \in \mathsf{Core}(\vec{v})$ and every proper coalition $C \subsetneq N$ is strictly non-binding ($s(\emptyset) = 15$, $s(\{0\}) = 10$, $s(\{1\}) = 5$). Taking $C' = \{0\}$ and $\varepsilon_0 = 8 \in [0, s(C')] = [0, 10]$ yields the perturbed price vector $(-3, 10) \notin \mathsf{Core}(\vec{v})$, violating the $D = \{1\}$ core constraint $p_0 \ge w(\vec{0}, \vec{v}_{\{1\}}) - v_1(\{1\}) = 0$.

#### Exact Repair

For $\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$, any subset $C' \subseteq N$, and any $\vec{\varepsilon} \in \mathbb{R}_{\ge 0}^{W \cap C'}$, the perturbed price vector $\big(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W \setminus C'}\big)$ belongs to $\mathsf{Core}(\vec{v})$ **if and only if**
$$
\sum_{i \in (W \setminus D) \cap C'} \varepsilon_i \le s(D) \qquad \text{for every } D \subseteq N
$$
(`perturbedWTPayment_mem_corePolytope_iff`). In particular, bounding $\|\vec{\varepsilon}\|_1 = \sum_{i \in W \cap C'} \varepsilon_i \le s(D)$ for every coalition $D \subseteq N$ overlapping $W \cap C'$ (i.e. $(W \setminus D) \cap C' \neq \emptyset$) guarantees both core membership and attainment by an efficient, incentive-compatible, individually rational interpolated Groves mechanism (`perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le`, `exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`).

---

### 2. Theorem 4.2: Boundary Tie-Breaking at $p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$

- **Source Location**: `arxiv.tex`, Section 4, Theorem 4.2, lines 178–180 (`\label{theorem:best_response}` in `arXiv:2505.13680v1`).
- **Formalization Declarations** (`Papers/arxiv_2505_13680/DeviationProfiles.lean`, with downstream results in `Papers/arxiv_2505_13680/OptimalIncentives.lean`):
  - `Papers.arxiv_2505_13680.eq_of_isEfficientAllocation_weakestTypeMisreport`
  - `Papers.arxiv_2505_13680.weakestTypeMisreport_best_response`
  - `Papers.arxiv_2505_13680.counterexample_theorem_4_2_unfavorable_tie_breaking`
  - `Papers.arxiv_2505_13680.eq_of_isEfficientAllocation_weakestTypeEpsMisreport`
  - `Papers.arxiv_2505_13680.maxMisreportUtility_eq_wtUtility`
  - `Papers.arxiv_2505_13680.deviationGain_eq_sub_wtPayment`

#### Compiled Source Statement

Theorem 4.2 (`arxiv.tex`, lines 178–180 in `arXiv:2505.13680v1`) states verbatim:

> *"Let $\hat{\vec{p}}$ be any IR payment rule that implements the efficient allocation such that $\hat{p}_i \ge p_i^{\mathrm{WT}}$. Let $v_i'$ denote the misreport for winner $i$ defined by $v_i'(S_i^*) = p_i^{\mathrm{WT}}(\vec{v})$, $v_i'(S) = 0$ for all $S\neq S_i^*$. Then, $v_i'$ is a best response for $i$ that gives her utility equal to $v_i(S_i^*) - p_i^{\mathrm{WT}}(\vec{v})$. That is, under $\hat{\vec{p}}$, winner $i$ can always guarantee herself utility equal to what her utility would have been under $\vec{p}^{\mathrm{WT}}$."*

#### Discrepancy and Concrete Counterexample (`counterexample_theorem_4_2_unfavorable_tie_breaking`)

When $p_i^{\mathrm{VCG}}(\vec{v}) < p_i^{\mathrm{WT}}(\vec{v})$, every efficient allocation at $(v_i', \vec{v}_{-i})$ strictly awards $S_i^*$ to bidder $i$ (`eq_of_isEfficientAllocation_weakestTypeMisreport`), so $v_i'$ is a best response under every efficient allocation rule. At the boundary $p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$ (which includes all unrestricted type spaces), however, the welfare of $\vec{S}^*$ at $(v_i', \vec{v}_{-i})$ equals $p_i^{\mathrm{VCG}}(\vec{v}) + \sum_{j \neq i} v_j(S_j^*) = w(0, \vec{v}_{-i})$, tying with an efficient allocation that excludes bidder $i$.

In `counterexample_theorem_4_2_unfavorable_tie_breaking`, consider a 1-item ($M = \{0\}$), 2-bidder ($N = \{0, 1\}$) auction with $B_0 = B_1 = \{\emptyset, \{0\}\}$, unrestricted type space $\mathbf{\Theta}$, true bids $v_0(\{0\}) = 10$ and $v_1(\{0\}) = 4$, efficient allocation rule $S_{\mathrm{rule}}$ breaking welfare ties in favor of bidder $1$, and $\hat{\vec{p}} = \vec{p}^{\mathrm{WT}} = \vec{p}^{\mathrm{VCG}}$. At $\vec{v}$, bidder $0$ wins $\{0\}$ with $p_0^{\mathrm{WT}}(\vec{v}) = 4$ and truthful utility $10 - 4 = 6$. At the exact misreport $v_0'(\{0\}) = 4$, total welfare $4$ ties between $(\{0\}, \emptyset)$ and $(\emptyset, \{0\})$, so $S_{\mathrm{rule}}$ assigns $\emptyset$ to bidder $0$ with payment $0$ and utility $0 < 6$.

#### Exact Repair

1. **Exact boundary characterization (`weakestTypeMisreport_best_response`)**: Whenever either $p_i^{\mathrm{VCG}}(\vec{v}) < p_i^{\mathrm{WT}}(\vec{v})$ or the efficient allocation rule breaks ties in favor of keeping $S_i(v_i', \vec{v}_{-i}) = S_i(\vec{v})$, $v_i'$ is a best response achieving exact utility $v_i(S_i^*) - p_i^{\mathrm{WT}}(\vec{v})$.
2. **Tie-breaking-free supremum identities (`eq_of_isEfficientAllocation_weakestTypeEpsMisreport`, `maxMisreportUtility_eq_wtUtility`, `deviationGain_eq_sub_wtPayment`)**: For every $\varepsilon > 0$, the $\varepsilon$-perturbed single-bundle report $v_i^{(\varepsilon)}(S_i^*) = p_i^{\mathrm{WT}}(\vec{v}) + \varepsilon$ ($0$ elsewhere) strictly exceeds $w(0, \vec{v}_{-i})$ and therefore preserves $S_i^*$ under *every* efficient allocation rule without any tie-breaking assumption. Taking $\varepsilon \downarrow 0$ yields $\mu_i^{\hat{\vec{p}}}(\vec{v}) = v_i(S_i^*) - p_i^{\mathrm{WT}}(\vec{v})$, $\delta_i^{\hat{\vec{p}}}(\vec{v}) = \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$, Theorem 4.3 (`minRevenueAbove_subset_argmin_sum_deviationGain`), Corollary 4.4 (`minRevenueCoreAbove_subset_argmin_sum_deviationGain`), and Pareto efficiency (`minRevenueCoreAbove_paretoOptimal`) unconditionally.

## Source & Attribution

- **Title**: *Weakest Bidder Types and New Core-Selecting Combinatorial Auctions*
- **Author(s)**: Siddharth Prasad, Maria-Florina Balcan, Tuomas Sandholm
- **Copyright**: Copyright © 2025 Siddharth Prasad, Maria-Florina Balcan, Tuomas Sandholm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13680 (`arXiv:2505.13680v1`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, corollary, and example in `Papers.arxiv_2505_13680` is proved completely without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven conjecture hypotheses.
- **Formalized Scope**: Covers the mathematical content of `arXiv:2505.13680v1` across Sections 1.1, 2, 3, 4 (including Example 4.5 / Figure 1), 5.1, 5.2, 6 (lines 378–392), 6.1 (footnote on zero-VCG box cores, line 471), and 6.2 (lines 486–495), including explicit counterexamples and adjusted formulations for two mathematical subtleties in Theorem 3.1 (Second Part) and Theorem 4.2 (documented in `## Formalization Notes`).
- **Experimental Sections (Empirical Plots & Benchmarks)**: Computational runtimes, constraint-generation iteration statistics, synthetic random linear type-space sampling, and empirical revenue/incentive/core-burden benchmark tables and plots on CATS v2.1 instances in Sections 5.3 and 6.1 (lines 307–372 and 393–485, except the theoretical footnote at line 471 formalized in `CoreTrichotomy.lean`) are experimental C++/Gurobi benchmarks rather than mathematical claims.

## Module Structure

| Source Section (`arXiv:2505.13680v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Root re-export | `Papers/arxiv_2505_13680.lean` | Public re-export of all 13 submodules under `Papers.arxiv_2505_13680` |
| Section 2 (Valuations, XOR Bids & Welfare) | `Papers/arxiv_2505_13680/AuctionModel.lean` | Normalized non-negative valuations (`IsNonnegValuation`, `IsNonnegValuationMap`), bidder-zero/coalition restrictions, XOR bid domains (`feasibleAllocations`), coalition/total welfare, and efficient allocations (`IsEfficientAllocation`, `efficientWelfare`) |
| Section 2 (Type Spaces, VCG & WT Auction) | `Papers/arxiv_2505_13680/WeakestTypeAuction.lean` | Joint and projected type spaces (`projectedTypeSpace`, `unrestrictedTypeSpace`), incentive compatibility (`IsIncentiveCompatibleOn`, bridged to `GameTheory.IsBestResponseOn`), Groves, VCG (`vcgPayment`), weakest-type payment (`wtPayment`), IC/IR, `vcgPayment_le_wtPayment`, unrestricted/singleton limits, and `MechanismDesign.clarkePayment` / `IsDSIC` / `IsExPostIROn` bridges |
| Section 2 (Core Polytope, Cooperative Core & MRC) | `Papers/arxiv_2505_13680/CorePolytope.lean` | Winning bidders (`winningBidders`), core polytope (`corePolytope`), convexity/closedness/nonemptiness, minimum-revenue core (`minRevenueCoreAbove`, `minRevenueCore`), and cooperative game bridge (`auctionCooperativeGame`, `mem_corePolytope_iff_inCore`, `mem_corePolytope_iff_mem_cooperativeCore`, `isPolytope_cooperativeCore_auctionCooperativeGame`) |
| Section 3 (Revenue Equivalence & Theorem 3.1 Part 1) | `Papers/arxiv_2505_13680/RevenueEquivalence.lean` | Convex-domain revenue equivalence (`utility_sub_efficientWelfare_eq_of_isIncentiveCompatibleOn`), WT payment optimality (`payment_le_wtPayment_of_isIncentiveCompatibleOn`), and impossibility when WT leaves the core (`not_exists_isIncentiveCompatibleOn_mem_corePolytope`) |
| Section 3 (Core Slacks, Theorem 3.1 Part 2 & Repair) | `Papers/arxiv_2505_13680/CoreSlacks.lean` | Core slacks (`coreSlack`), binding/disjoint coalitions, grand-coalition collapse (`disjointFromBindingCoalitions_eq_singleton_empty`), counterexample to the unamended second clause (`counterexample_theorem_3_1_unamended`), sharp coalitional core-slack characterization (`perturbedWTPayment_mem_corePolytope_iff`), and interpolated Groves attainment (`exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`) |
| Sections 1.1, 3 & 6.1 (Trichotomy & Box-Core Segment) | `Papers/arxiv_2505_13680/CoreTrichotomy.lean` | Complete characterization of IC core-selecting auctions (`ic_core_selecting_price_iff_mem_corePolytope_le_wtPayment`), 3-way trichotomy (`wt_core_trichotomy`), unrestricted dichotomy (`unrestricted_core_dichotomy`, `unrestrictedTypeSpace_core_dichotomy`), and Section 6.1 footnote box-core segment (`wtSegment_mem_corePolytope_and_attainable_of_boxCore`) |
| Section 4 (Deviation Profiles, Lemma 4.1 & Theorem 4.2) | `Papers/arxiv_2505_13680/DeviationProfiles.lean` | Valid bid domain `nonnegValuationSet`, utility/deviation profiles (`maxMisreportUtilityOn`, `deviationGainOn`, bridged to `GameTheory.playerRegretOn`), Lemma 4.1 (`maxMisreportUtilityOn_le_wtUtility`, `deviationGainOn_le_sub_wtPayment`), Theorem 4.2 + boundary tie-breaking counterexample (`counterexample_theorem_4_2_unfavorable_tie_breaking`), and unconditional $\varepsilon$-perturbed identities (`maxMisreportUtilityOn_eq_wtUtility`, `deviationGainOn_eq_sub_wtPayment`) |
| Sections 4 & 6.2 (Theorems 4.3–4.4 & Alternate Rules) | `Papers/arxiv_2505_13680/OptimalIncentives.lean` | Upwards-closed regions (`IsUpwardsClosedOnWinners`), WT-floor reduction (`wtFloorPaymentRule`, `deviationGainOn_wtFloorPaymentRule_le`), `IsGlobalCoreSelectingRule` / `coreSelectingPaymentRules`, Theorem 4.3 (`minRevenueAbove_subset_argmin_sum_deviationGain`), Corollary 4.4 (`minRevenueCoreAbove_subset_argmin_sum_deviationGain`), Pareto efficiency (`minRevenueCoreAbove_paretoOptimal`, bridged to `Multiobjective.IsEfficient`), proportional core-burden impossibility (`not_exists_uniform_proportional_coreBurden`), and minimax-deviation optimality (`minimaxDeviation_weaklyParetoOptimal`) |
| Section 4 (Example 4.5 & Figure 1) | `Papers/arxiv_2505_13680/ExampleCore.lean` | Explicit 3-item, 10-bidder single-minded auction (`exampleCore_4_5`), comparing VCG-nearest `(14, 14, 13)` (revenue `41`) and WT-nearest `(11, 17, 15)` (revenue `43`), plus concrete instantiations of Theorem 3.1 (`ex45_no_ic_core_selecting_auction`) and Pareto efficiency (`ex45_wtNear_paretoOptimal`) |
| Section 5.1 (Winner Determination & LP Duality) | `Papers/arxiv_2505_13680/WinnerDetermination.lean` | Winner determination IP `(WD-1)` (`efficientWelfare_eq_sSup_wd1Obj`), Bikhchandani–Ostroy LP `(WD-2)` / `(WD-2-D)` (`wd2_weak_duality`, `wd2_strong_duality_and_integrality`), and canonical `LinearProgramming.StrongDuality` LP bridge (`wd2_lp_strong_duality_via_linearProgramming`) |
| Section 5.2 (`(BPS)` & `(BO)` Constraint Generation) | `Papers/arxiv_2505_13680/ConstraintGeneration.lean` | Constrained bundle domains (`constrainedBidDomains`), `(BPS)` and `(BO)` weakest-type programs (`bpsOptValue_eq_wtPivot_constrained`, `boOptValue_eq_wtPivot_constrained`), winner-determination separation oracles and finite multi-step CG termination (`exists_bps_cg_termination`, `exists_bo_cg_termination`), and finite type-space specialization (`wtPivot_eq_finset_inf'_of_finite_typeSpace`) |
| Sections 6 & 6.2 (Core Rules, Weighted Euclidean & `LP + QP(r)`) | `Papers/arxiv_2505_13680/CoreSelection.lean` | Five core-selecting rules (`isVanillaVCGNearest`, `isVanillaZeroNearest`, `isWTNearest`, `isZeroNearest`, `isVCGNearest`), weighted sum-of-squares (`isWeightedNearestOnWinners_mrc`), unrestricted collapse, convexity uniqueness, revenue `LP` compactness (`exists_isCoreLPOptimalOn`), canonical `Optimization.QuadraticProgram` embedding (`isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt`), existence and winner-uniqueness for all five rules (`existsUnique_on_winningBidders_isWTNearest`, etc.), and necessity of the `LP` revenue bound (`exists_closer_outside_minRevenueCoreAbove`) |
| Section 6 (Day–Sandholm Core Constraint Generation) | `Papers/arxiv_2505_13680/CoreConstraintGeneration.lean` | Opportunity-cost-reduced bids (`reducedBidValuations`), exact core separation oracle (`core_separation_oracle_iff`), violated coalition extraction (`exists_efficient_winningBidders_violated_coalition`), and finite multi-step `LP + QP(r)` constraint-generation termination (`core_cg_sound_and_terminates`, `exists_core_cg_termination`) |
