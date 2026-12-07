# Positional Queuetions (`arXiv:2512.11185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of Vladimir Yankovskiy, *"Positional queuetions"*
(`arXiv:2512.11185v1`, `main.tex`), inside
`namespace Papers.arxiv_2512_11185` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Overview and Scope

The paper studies positional auctions for assigning $N$ participants with service times $t_i > 0$
and waiting-time values $w_i > 0$ (value-to-service-time ratios $v_i := w_i / t_i$) to positions in
a service queue under a slot-to-participant permutation $\sigma \in S_N$:

1. **Section 2 — General setting of positional queuetions (`main.tex:65-85`)**:
   - **Definition 1 (`main.tex:73-85`)**: $N$-player mechanism (`Mechanism`), quasilinear utility
     $u_i(t_i, x) = V_i(t_i, a(x)) - p_i(x)$ (`Mechanism.utility`), induced strategic-form game
     (`Mechanism.inducedGame`), and bridges to `GameTheory.IsBestResponse` and
     `GameTheory.IsNashEquilibrium` (`Mechanism.isBestResponse_inducedGame_iff`,
     `Mechanism.isNashEquilibrium_inducedGame_iff`).
   - **Queue waiting model (`main.tex:67-69, 91`)**: cumulative waiting time (`waitingTime`),
     individual waiting gain (`waitingGain`), waiting loss (`waitingLoss`), aggregate waiting loss
     (`totalWaitingLoss`), and value-to-service-time ratio $v_i := w_i / t_i$ (`timeValueRatio`).
   - **Canonical descending bid sorting (`Tuple.sortDesc`)**: explicit slot-insertion permutation
     (`slotInsertPerm`), single-entry update identity (`sortDesc_update_eq_mul_slotInsertPerm`),
     and tie-block boundary reachability (`exists_update_sortDesc_symm_eq_left`,
     `exists_update_sortDesc_symm_eq_right`).
2. **Section 3 — Optimal sorting of customers (`main.tex:87-98`)**:
   - **Lemma 1 (`main.tex:89-98`)**: exact adjacent-slot swap identity
     (`totalWaitingLoss_mul_swap_adj`), strict reduction of aggregate waiting loss when swapping an
     adjacent out-of-order pair $v_{\sigma(k)} < v_{\sigma(k+1)}$
     (`totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`), global optimality of sorting customers
     in non-ascending order of $v_i = w_i / t_i$ over all permutations in $S_N$
     (`totalWaitingLoss_le_of_antitone_timeValueRatio`, `exists_antitone_timeValueRatio_and_isMin`),
     and concrete $N = 2$ non-vacuity witness (`exists_two_participant_strict_sorting_gain`).
3. **Section 4 — VCG queuetions (`main.tex:100-170`)**:
   - **Definition 2 (`main.tex:102-110`)**: VCG positional queue auction payment
     $t_{\sigma(i)} \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$ (`vcgSlotPayment`), participant slot
     loss (`vcgSlotLoss`), organizer revenue (`vcgRevenue`), and mechanism instance (`vcgMechanism`,
     using canonical `Tuple.sortDesc`).
   - **Lemma 2 (`main.tex:111-143`)**: slot-deviation loss (`vcgDeviatedSlotLoss`), unilateral bid
     update identity (`vcgMechanism_utility_update`), VCG Nash equilibrium predicate
     (`IsVCGNashEquilibrium`), exact strategic-form game equivalence
     `isNashEquilibrium_vcgMechanism_iff` with
     `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b`, interval-sum and quotient
     characterizations (`isVCGNashEquilibrium_iff_interval_sums`,
     `isVCGNashEquilibrium_iff_quotient_bounds`), local neighbor characterizations
     $v_{\sigma(k+1)} \le b_{\sigma(k)} \le v_{\sigma(k-1)}$ (`isVCGNashEquilibrium_iff_bid_bounds`,
     `isNashEquilibrium_vcgMechanism_iff_bid_bounds`) and
     $b_{\sigma(k+1)} \le v_{\sigma(k)} \le b_{\sigma(k-1)}$
     (`isVCGNashEquilibrium_iff_value_bounds`), and truthful equilibrium
     (`isVCGNashEquilibrium_truthful_of_antitone`, `isNashEquilibrium_vcgMechanism_truthful`).
   - **Theorem 1 (`main.tex:145-151`)**: in any VCG Nash equilibrium (equivalently, any
     `GameTheory.IsNashEquilibrium` of `(vcgMechanism t).inducedGame v`) with $t_i > 0$,
     $v_{\sigma(i)} \ge v_{\sigma(j)}$ for all slots $j > i + 1$
     (`timeValueRatio_ge_of_isVCGNashEquilibrium`,
     `timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`), together with its exact converse
     `exists_isVCGNashEquilibrium_iff_dist2_antitone` via `vcgPrefixMinBid`.
   - **Theorem 2 (`main.tex:155-169` and `## Formalization Notes` Item 1)**: sharp maximum VCG equilibrium
     revenue `vcgFixedPermMaxRevenue` for any fixed equilibrium permutation $\sigma$
     (`vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`), sorted-order specialization
     to $b_{\sigma(k)} = v_{\sigma(k-1)}$ (`vcgMaxBid`, `isVCGNashEquilibrium_vcgMaxBid`) and
     $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$ (`vcgMaxRevenue`,
     `isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`), truthful equilibrium revenue
     (`vcgPrintedRevenue`, `vcgRevenue_truthful`), and three compiling counterexamples
     (`exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`,
     `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`,
     `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax`).
4. **Section 5 — Generalized second-price auctions with preference (`main.tex:171-238`)**:
   - **Definition 3 (`main.tex:175-181`)**: GSP next-slot bid (`gspNextBid`), extended bid sequence
     on `Fin (N + 1)` (`gspExtBid`), participant payment $t_{\sigma(i)} B_{\sigma(i+1)}$
     (`gspSlotPayment`), participant slot loss (`gspSlotLoss`), organizer revenue (`gspRevenue`),
     mechanism instance (`gspMechanism`), and VCG-to-GSP bid transformation
     $B_{\sigma(k)} = \sum_{j \ge k} t_{\sigma(j)} b_{\sigma(j)}$ (`gspBidOfVCG`,
     `gspSlotPayment_gspBidOfVCG`, `gspSlotLoss_gspBidOfVCG`, `gspRevenue_gspBidOfVCG`).
   - **Lemma 3 (`main.tex:183-224` and `## Formalization Notes` Item 2)**: GSP slot-deviation loss
     (`gspDeviatedSlotLoss`), unilateral bid update identity (`gspMechanism_utility_update`), GSP
     Nash equilibrium predicate (`IsGSPNashEquilibrium`), exact strategic-form game equivalence
     `isNashEquilibrium_gspMechanism_iff` for $t_i > 0, v_i \ge 0$, interval-sum and quotient
     characterizations (`isGSPNashEquilibrium_iff_interval_sums`,
     `isGSPNashEquilibrium_iff_quotient_bounds`), VCG-to-GSP equilibrium mapping
     (`isGSPNashEquilibrium_gspBidOfVCG`), exact bilateral extended-bid characterization
     (`isGSPNashEquilibrium_iff_extBid_sub_bounds`,
     `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`), interior pairwise bounds
     (`isGSPNashEquilibrium_bid_sub_bounds`), and compiling $N = 3$ counterexample
     (`exists_gspNashEquilibrium_not_printedLemma3`).
   - **Theorem 3 (`main.tex:226-238` and `## Formalization Notes` Item 3)**: extremal GSP equilibrium bid profile
     $B_{\sigma(k)} = \sum_{i \ge k} t_{\sigma(i)} v_{\sigma(i-1)}$ (`gspMaxBid`,
     `strictAnti_gspMaxBid`, `sortDesc_gspMaxBid`, `isGSPNashEquilibrium_gspMaxBid`,
     `isNashEquilibrium_gspMechanism_gspMaxBid`), sharp upper bound across all GSP Nash equilibria
     and attainment of `vcgMaxRevenue` (`gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium`,
     `gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`, `gspRevenue_gspMaxBid`,
     `isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`), and compiling counterexamples
     (`exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`,
     `exists_monotone_no_gspNashEquilibrium`).

All definitions, lemmas, and theorems are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms and zero imported megatheorems.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2512_11185`) |
|:--- |:--- |:--- |
| Section 2 (`main.tex:65-85`) | `Papers/arxiv-2512.11185/Defs.lean` | `Mechanism`, `Mechanism.utility`, `Mechanism.inducedGame`, `Mechanism.isBestResponse_inducedGame_iff`, `Mechanism.isNashEquilibrium_inducedGame_iff`, `waitingTime`, `waitingGain`, `waitingLoss`, `totalWaitingLoss`, `timeValueRatio`, `slotInsertPerm`, `sortDesc_update_eq_mul_slotInsertPerm`, `exists_update_sortDesc_symm_eq_left`, `exists_update_sortDesc_symm_eq_right` |
| Section 3 (`main.tex:87-98`) | `Papers/arxiv-2512.11185/OptimalSorting.lean` | `totalWaitingLoss_mul_swap_adj`, `totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`, `totalWaitingLoss_le_of_antitone_timeValueRatio`, `exists_antitone_timeValueRatio_and_isMin`, `exists_two_participant_strict_sorting_gain` |
| Section 4 (`main.tex:100-143`) | `Papers/arxiv-2512.11185/VCGQueuetion.lean` | `vcgSlotPayment`, `vcgSlotLoss`, `vcgRevenue`, `vcgMechanism`, `vcgDeviatedSlotLoss`, `vcgMechanism_utility_update`, `IsVCGNashEquilibrium`, `isVCGNashEquilibrium_iff_interval_sums`, `isVCGNashEquilibrium_iff_quotient_bounds`, `isVCGNashEquilibrium_iff_bid_bounds`, `isVCGNashEquilibrium_iff_value_bounds`, `isNashEquilibrium_vcgMechanism_iff`, `isNashEquilibrium_vcgMechanism_iff_bid_bounds`, `isNashEquilibrium_vcgMechanism_truthful` |
| Section 4 (`main.tex:145-169`) | `Papers/arxiv-2512.11185/VCGRevenue.lean` | `timeValueRatio_ge_of_isVCGNashEquilibrium`, `timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`, `vcgPrevSlot`, `vcgPrefixMinBid`, `vcgFixedPermMaxRevenue`, `exists_isVCGNashEquilibrium_iff_dist2_antitone`, `vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`, `vcgMaxBid`, `vcgMaxRevenue`, `isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`, `vcgPrintedRevenue`, `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`, `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`, `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax` |
| Section 5 (`main.tex:171-224`) | `Papers/arxiv-2512.11185/GSPQueuetion.lean` | `gspNextBid`, `gspExtBid`, `gspSlotPayment`, `gspSlotLoss`, `gspRevenue`, `gspMechanism`, `gspBidOfVCG`, `gspRevenue_gspBidOfVCG`, `gspDeviatedSlotLoss`, `gspMechanism_utility_update`, `IsGSPNashEquilibrium`, `isGSPNashEquilibrium_iff_interval_sums`, `isGSPNashEquilibrium_iff_quotient_bounds`, `isNashEquilibrium_gspMechanism_iff`, `isGSPNashEquilibrium_gspBidOfVCG`, `isGSPNashEquilibrium_iff_extBid_sub_bounds`, `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`, `isGSPNashEquilibrium_bid_sub_bounds` |
| Section 5 (`main.tex:226-238`) | `Papers/arxiv-2512.11185/GSPRevenue.lean` | `gspMaxBid`, `strictAnti_gspMaxBid`, `sortDesc_gspMaxBid`, `isGSPNashEquilibrium_gspMaxBid`, `isNashEquilibrium_gspMechanism_gspMaxBid`, `gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`, `gspRevenue_gspMaxBid`, `isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`, `gspPrintedTheorem3Revenue`, `exists_gspNashEquilibrium_not_printedLemma3`, `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`, `exists_monotone_no_gspNashEquilibrium` |
| Top-level export | `Papers/arxiv-2512.11185.lean` | Re-exports `Defs`, `OptimalSorting`, `VCGQueuetion`, `VCGRevenue`, `GSPQueuetion`, and `GSPRevenue` |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Queue waiting model (`main.tex:67-69, 91`) | `waitingTime`, `waitingGain`, `waitingLoss`, `totalWaitingLoss`, `timeValueRatio` | Source assumes $N$ participants with service times $t_i > 0$, waiting-time values $w_i > 0$, and queue permutation $\sigma \in S_N$; Lean defines these functions for general `(t w : Fin N → ℝ)` and `(σ : Equiv.Perm (Fin N))` and supplies positivity hypotheses `(ht : ∀ i, 0 < t i)` on order/division lemmas. | Waiting time $\sum_{j < i} t_{\sigma(j)}$, participant waiting gain $-w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$, participant loss $w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$, aggregate loss $\sum_i w_{\sigma(i)} \sum_{j < i} t_{\sigma(j)}$, and $v_i = w_i / t_i$ match the source formulas verbatim. | Canonical `Fin N → ℝ` vectors, `Equiv.Perm (Fin N)` permutations, and `Finset` sums over `{j : Fin N \mid j < i}`. | Division by $t_i$ in `timeValueRatio` is guarded by `hti : t i ≠ 0` / `0 < t i` in `mul_timeValueRatio` and `cross_lt_iff_timeValueRatio_lt`; concrete $N = 2$ witness `exists_two_participant_strict_sorting_gain`. | `FAITHFUL` |
| Definition 1 (`main.tex:73-85`) | `Mechanism`, `Mechanism.utility`, `Mechanism.inducedGame`, `Mechanism.isBestResponse_inducedGame_iff`, `Mechanism.isNashEquilibrium_inducedGame_iff` | Source defines an $n$-player mechanism with type spaces $T_i$, action spaces $X_i$, alternative set $A$, valuations $V_i : T_i \times A \to \mathbb{R}$, outcome function $a : \prod_i X_i \to A$, and payments $p_i : \prod_i X_i \to \mathbb{R}$; Lean generalizes the player index set to universe-polymorphic `(ι : Type*)` with `(T X : ι → Type*)` and `(A : Type*)`. | Quasilinear utility $u_i(t_i, x) = V_i(t_i, a(x)) - p_i(x)$ and induced game utility profile match lines 83–84 and connect directly to `GameTheory.IsBestResponse` and `GameTheory.IsNashEquilibrium`, which are proved equivalent to the VCG and GSP slot-deviation equilibria in `isNashEquilibrium_vcgMechanism_iff` and `isNashEquilibrium_gspMechanism_iff`. | Shared `GameTheory.IsBestResponse` and `GameTheory.IsNashEquilibrium` predicates from `PaperLib.Optimization.GameTheory.Basic` and `Function.update`. | Universe-polymorphic structure with `@[ext]`, `_def`, and `@[simp]` evaluation lemmas; instantiated on concrete queue mechanisms `vcgMechanism` and `gspMechanism` and connected end-to-end to all equilibrium theorems. | `GENERALIZES` |
| Lemma 1 (`main.tex:89-98`) | `totalWaitingLoss_mul_swap_adj`, `cross_lt_of_timeValueRatio_lt`, `totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`, `totalWaitingLoss_le_of_antitone_timeValueRatio`, `exists_antitone_timeValueRatio_and_isMin` | Source assumes positive service times $t_i > 0$ and a permutation $\sigma$ sorting participants in non-ascending order of $v_i = w_i / t_i$; Lean takes `(ht : ∀ i, 0 < t i)` and `(hσ : Antitone (timeValueRatio t w ∘ σ))`. | Proves both the paper's adjacent-swap reduction step (`totalWaitingLoss_mul_swap_lt_of_timeValueRatio_lt`) and global minimization `totalWaitingLoss t w σ ≤ totalWaitingLoss t w τ` across all $\tau \in S_N$, plus existence via `Tuple.sortDesc`. | Canonical `Equiv.Perm (Fin N)`, `Equiv.swap`, `Antitone`, and `Tuple.sortDesc` from Mathlib. | Non-vacuity and strict separation verified on $N = 2$ with $t = (1, 1) > 0, w = (2, 1) > 0$ in `exists_two_participant_strict_sorting_gain`. | `FAITHFUL` |
| Definition 2 (`main.tex:102-110`) | `vcgSlotPayment`, `vcgSlotLoss`, `vcgSlotLoss_eq_waitingLoss_add_vcgSlotPayment`, `vcgRevenue`, `vcgRevenue_eq_sum_sum`, `vcgMechanism`, `vcgMechanism_utility_slot`, `vcgMechanism_utility_update` | Source takes participant bids $b_j$, queue order $\sigma$ with $b_{\sigma(i)}$ non-increasing, service times $t$, and ratios $v$; Lean takes `(t v b : Fin N → ℝ)` and `(σ : Equiv.Perm (Fin N))`. | Slot payment $t_{\sigma(i)} \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)}$, slot loss $t_{\sigma(i)}(v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} + \sum_{j > i} t_{\sigma(j)} b_{\sigma(j)})$, and organizer revenue $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} b_{\sigma(j)}$ match lines 104–109. | Canonical `Fin N → ℝ`, `Equiv.Perm (Fin N)`, `Tuple.sortDesc`, and `Mechanism`. | Connects `vcgSlotLoss` to `waitingLoss + vcgSlotPayment`, `-(vcgMechanism t).utility`, and unilateral bid deviations via `vcgMechanism_utility_update`. | `FAITHFUL` |
| Lemma 2 (`main.tex:111-143`) | `vcgDeviatedSlotLoss`, `IsVCGNashEquilibrium`, `isVCGNashEquilibrium_iff_interval_sums`, `isVCGNashEquilibrium_iff_quotient_bounds`, `isVCGNashEquilibrium_iff_bid_bounds`, `isVCGNashEquilibrium_iff_value_bounds`, `isNashEquilibrium_vcgMechanism_iff`, `isNashEquilibrium_vcgMechanism_iff_bid_bounds`, `isVCGNashEquilibrium_truthful_of_antitone`, `isNashEquilibrium_vcgMechanism_truthful` | Source assumes $t_i > 0$ and non-increasing sorted bids $b_{\sigma(i)}$; Lean takes `(ht : ∀ i, 0 < t i)` and proves exact equivalence between `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b` and `IsVCGNashEquilibrium t v b (Tuple.sortDesc b)`. | Proves equivalence between strategic-form Nash equilibrium of `vcgMechanism`, slot-deviation equilibrium, the interval-sum bounds of lines 122–126, the quotient bounds of lines 132 & 138 (noting the intermediate sign reversal in line 132), the bid-centered bounds $v_{\sigma(k+1)} \le b_{\sigma(k)} \le v_{\sigma(k-1)}$ of line 114, and the value-centered bounds $b_{\sigma(k+1)} \le v_{\sigma(k)} \le b_{\sigma(k-1)}$ of lines 136 & 140. | Canonical `Finset.filter` interval sums over `Fin N`, `Tuple.sortDesc`, `GameTheory.IsNashEquilibrium`, and `Equiv.Perm (Fin N)`. | Division in `isVCGNashEquilibrium_iff_quotient_bounds` is guarded by `sum_t_Ico_pos` and `sum_t_Ioc_pos` from `ht : ∀ i, 0 < t i`; inhabited by `isNashEquilibrium_vcgMechanism_truthful` and `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`. | `FAITHFUL` |
| Theorem 1 (`main.tex:145-151`) | `timeValueRatio_ge_of_isVCGNashEquilibrium`, `timeValueRatio_ge_of_isNashEquilibrium_vcgMechanism`, `isVCGNashEquilibrium_vcgPrefixMinBid`, `exists_isVCGNashEquilibrium_iff_dist2_antitone` | Source assumes a VCG Nash equilibrium and indices $j > i + 1$; Lean takes `(ht : ∀ i, 0 < t i)`, a VCG Nash equilibrium (in either slot-deviation or `vcgMechanism` strategic-form form), and `(hij : i.1 + 1 < j.1)`. | Concludes $v_{\sigma(j)} \le v_{\sigma(i)}$ via the paper's exact three-step chain $v_{\sigma(j)} \le b_{\sigma(j-1)} \le b_{\sigma(i+1)} \le v_{\sigma(i)}$, and additionally proves sufficiency (`exists_isVCGNashEquilibrium_iff_dist2_antitone`) via `vcgPrefixMinBid`. | `IsVCGNashEquilibrium`, `vcgMechanism`, `Tuple.sortDesc`, and `vcgPrefixMinBid`. | Index arithmetic $i + 1 \le j - 1$ in `Fin N` verified from `i.1 + 1 < j.1` without wrap-around. | `FAITHFUL` |
| Theorem 2 (`main.tex:155-169`) | `vcgPrevSlot`, `vcgPrefixMinBid`, `vcgFixedPermMaxRevenue`, `vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`, `vcgMaxBid`, `isVCGNashEquilibrium_vcgMaxBid`, `vcgMaxRevenue`, `vcgRevenue_vcgMaxBid`, `vcgFixedPermMaxRevenue_eq_vcgMaxRevenue_of_antitone`, `vcgRevenue_le_vcgMaxRevenue_of_isVCGNashEquilibrium`, `isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le`, `vcgPrintedRevenue`, `vcgRevenue_truthful`, `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`, `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`, `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax` | Source assumes $t_i > 0$ and a fixed equilibrium queue order $\sigma$ (with `Antitone (v ∘ σ)` needed for `vcgMaxBid` to be antitone); Lean proves the exact fixed-$\sigma$ maximum `vcgFixedPermMaxRevenue` for any distance-2 monotone $\sigma$ and specializes to `vcgMaxBid` / `vcgMaxRevenue` under `(ht : ∀ i, 0 < t i)` and `(hσ : Antitone (v ∘ σ))`. | Proves that $b_{\sigma(k)} = \min_{r < k} v_{\sigma(r)}$ (`vcgPrefixMinBid`) achieves the sharp maximum revenue for any fixed equilibrium $\sigma$, simplifying to $b_{\sigma(k)} = v_{\sigma(k-1)}$ (`vcgMaxBid`, line 164) and $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$ (`vcgMaxRevenue`) when `Antitone (v ∘ σ)`; proves the printed sum $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j)}$ equals truthful revenue; provides compiling counterexamples to the unshifted formula, to omitting `Antitone (v ∘ σ)` for `vcgMaxBid`, and to reading Theorem 2 as a global maximum over all permutations $\sigma'$ (`## Formalization Notes` Item 1). | `IsVCGNashEquilibrium`, `vcgMechanism`, `vcgRevenue`, `vcgPrevSlot`, `vcgPrefixMinBid`, `vcgMaxBid`, `vcgMaxRevenue`, `vcgPrintedRevenue`. | Jointly inhabited with strategic-form `GameTheory.IsNashEquilibrium` witnesses on $N = 2$ and $N = 3$ in `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue`, `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid`, and `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax`. | `SOURCE_ERRATA_REPAIRED (with counterexamples in `## Formalization Notes`)` |
| Definition 3 (`main.tex:175-181`) | `gspNextBid`, `gspExtBid`, `gspSlotPayment`, `gspSlotLoss`, `gspSlotLoss_eq_waitingLoss_add_gspSlotPayment`, `gspRevenue`, `gspMechanism`, `gspMechanism_utility_slot`, `gspMechanism_utility_update`, `gspBidOfVCG`, `gspSlotPayment_gspBidOfVCG`, `gspSlotLoss_gspBidOfVCG`, `gspRevenue_gspBidOfVCG` | Source takes GSP bids $B_j$, queue order $\sigma$ with $B_{\sigma(i)}$ non-increasing, service times $t$, and ratios $v$; Lean takes `(t v B : Fin N → ℝ)` and `(σ : Equiv.Perm (Fin N))`. | Slot payment $t_{\sigma(i)} B_{\sigma(i+1)}$ (with $0$ at the last slot), slot loss $t_{\sigma(i)}(v_{\sigma(i)} \sum_{j < i} t_{\sigma(j)} + B_{\sigma(i+1)})$, organizer revenue $\sum_i t_{\sigma(i)} B_{\sigma(i+1)}$, unilateral bid deviation identity, and revenue equality with VCG under `gspBidOfVCG` match lines 175–180. | `gspNextBid`, `gspExtBid`, `waitingTime`, `waitingLoss`, `Tuple.sortDesc`, `Mechanism`, `vcgSlotPayment`, `vcgRevenue`. | Last-slot boundary $i.1 + 1 = N$ explicitly guarded in `gspNextBid` and unified via `gspExtBid` on `Fin (N + 1)` without out-of-bounds indexing. | `FAITHFUL` |
| Lemma 3 (`main.tex:183-224`) | `gspDeviatedSlotLoss`, `IsGSPNashEquilibrium`, `isGSPNashEquilibrium_iff_interval_sums`, `isGSPNashEquilibrium_iff_quotient_bounds`, `isNashEquilibrium_gspMechanism_iff`, `isGSPNashEquilibrium_gspBidOfVCG`, `isGSPNashEquilibrium_iff_extBid_sub_bounds`, `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`, `isGSPNashEquilibrium_bid_sub_bounds`, `IsGSPPrintedLemma3Condition`, `exists_gspNashEquilibrium_not_printedLemma3` | Source assumes $t_i > 0$ (and $v_i \ge 0$ for the strategic-form mechanism equivalence) and non-increasing GSP bids $B_{\sigma(i)}$; Lean takes `(ht : ∀ i, 0 < t i)` (plus `(hv : ∀ i, 0 ≤ v i)` for `gspMechanism`). | Proves exact `iff` characterizations via interval sums, quotients (noting the intermediate sign reversal in line 219), strategic-form `GameTheory.IsNashEquilibrium` on `gspMechanism`, and bilateral extended-bid differences on `Fin (N + 1)`, plus interior pairwise bounds and a compiling $N = 3$ counterexample (witnessing `GameTheory.IsNashEquilibrium`) to the mis-indexed upper bound in line 186 (`## Formalization Notes` Item 2). | `IsGSPNashEquilibrium`, `gspMechanism`, `gspDeviatedSlotLoss`, `gspExtBid`, `vcgPrevSlot`, `gspBidOfVCG`, `gspMaxBid`. | Jointly inhabited and counterexample verified on $N = 3$ with $t = (1, 1, 1) > 0, w = (3, 2, 1) > 0, v = (3, 2, 1), \sigma = 1$ in `exists_gspNashEquilibrium_not_printedLemma3`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 3 (`main.tex:226-238`) | `gspMaxBid`, `strictAnti_gspMaxBid`, `sortDesc_gspMaxBid`, `isGSPNashEquilibrium_gspMaxBid`, `isNashEquilibrium_gspMechanism_gspMaxBid`, `gspNextBid_le_gspMaxBid_of_isGSPNashEquilibrium`, `gspRevenue_gspMaxBid`, `gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`, `isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le`, `gspPrintedTheorem3Revenue`, `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3`, `exists_monotone_no_gspNashEquilibrium` | Source assumes $t_i > 0, v_i \ge 0$ ($w_i > 0$) and queue order $\sigma$ sorting $v_{\sigma(i)}$ in non-increasing order (repaired from the printed "non-descending" typo in line 227); Lean takes `(ht : ∀ i, 0 < t i)`, `(hv : ∀ i, 0 ≤ v i)` (or `0 < v i` for `StrictAnti` / `Tuple.sortDesc = σ`), and `(hσ : Antitone (v ∘ σ))`. | Proves that `gspMaxBid t v σ` ($B_{\sigma(k)} = \sum_{i \ge k} t_{\sigma(i)} v_{\sigma(i-1)}$, line 233) is a GSP Nash equilibrium (and strategic-form `GameTheory.IsNashEquilibrium` of `gspMechanism` when $v > 0$) achieving the sharp maximum revenue `vcgMaxRevenue t v σ` ($\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$), equal to maximum VCG equilibrium revenue, and provides compiling counterexamples to the printed formulas in lines 227 & 237 and to the literal "non-descending" wording (`## Formalization Notes` Item 3). | `IsGSPNashEquilibrium`, `gspMechanism`, `gspRevenue`, `gspMaxBid`, `vcgMaxRevenue`, `vcgPrintedRevenue`, `gspPrintedTheorem3Revenue`. | Jointly inhabited on $N = 2$ and $N = 3$ with strategic-form `GameTheory.IsNashEquilibrium` witnesses in `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3` and `exists_monotone_no_gspNashEquilibrium`. | `SOURCE_ERRATA_REPAIRED (with counterexamples in `## Formalization Notes`)` |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Vladimir
Yankovskiy, *"Positional queuetions"* (`arXiv:2512.11185v1`,
`main.tex`), together with their compiling Lean 4 counterexamples
and amended theorem statements inside `namespace Papers.arxiv_2512_11185`.

---

### Item 1 — Theorem 2 (`main.tex`, lines 155–169, `arXiv:2512.11185v1`)

#### Source statement and proof step

In Section 4 (`main.tex:109`), the organizer's revenue in the VCG positional queue auction at bid
vector $b$ and queue permutation $\sigma$ is defined as

$$\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} b_{\sigma(j)}.$$

In the proof of Theorem 2 (`main.tex:160-169`), line 164 constructs the maximum VCG Nash
equilibrium bid profile for a fixed queue order $\sigma$ via Lemma 2 (`main.tex:114`,
$v_{\sigma(k+1)} \le b_{\sigma(k)} \le v_{\sigma(k-1)}$) by setting

$$b_{\sigma(k)} = v_{\sigma(k-1)}.$$

Three distinct discrepancies arise in Theorem 2 and its proof:

1. **Unshifted index in the displayed revenue formula (`main.tex:156, 168`)**: Substituting
   $b_{\sigma(j)} = v_{\sigma(j-1)}$ into $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} b_{\sigma(j)}$
   yields $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}$, whereas lines 156 and 168
   print the unshifted sum $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j)}$ (which is the
   organizer's revenue at the truthful equilibrium $b = v$).
2. **Omitted sorting hypothesis `Antitone (v ∘ σ)` for $b_{\sigma(k)} = v_{\sigma(k-1)}$
   (`main.tex:162-164`)**: Theorem 1 permits non-antitone equilibrium permutations $\sigma$ satisfying
   distance-2 monotonicity ($v_{\sigma(i)} \ge v_{\sigma(j)}$ for all $j > i + 1$). For such a
   fixed non-antitone $\sigma$, setting $b_{\sigma(k)} = v_{\sigma(k-1)}$ need not even be
   non-increasing (`Antitone (b ∘ σ)`), so it is not a VCG Nash equilibrium; the sharp maximal bid
   profile for a general fixed equilibrium $\sigma$ is instead the prefix minimum
   $b^*_{\sigma(k)} = \min_{r < k} v_{\sigma(r)}$ (`vcgPrefixMinBid`), which reduces to
   $v_{\sigma(k-1)}$ when `Antitone (v ∘ σ)`.
3. **Fixed-$\sigma$ versus global maximum across all permutations (`main.tex:155-157`)**: The
   statement of Theorem 2 omits "for a fixed sorted $\sigma$" and states the bound for "the maximum
   possible organizer's revenue in a Nash equilibrium in VCG". Across all equilibrium permutations
   $\sigma'$ permitted by Theorem 1, a non-sorted VCG Nash equilibrium can strictly exceed the
   maximum revenue achievable under the sorted order $\sigma$ (both `vcgMaxRevenue t v σ` and
   `vcgPrintedRevenue t v σ`).

*(Note: in the intermediate quotient display of Lemma 2 at `main.tex:132`, the inequality direction
is also printed reversed as $\max_j \dots \le v_{\sigma(k)} \le \min_j \dots$ instead of
$\max_j (\text{right}) \le v_{\sigma(k)} \le \min_j (\text{left})$, though the final stated
characterization $v_{\sigma(k+1)} \le b_{\sigma(k)} \le v_{\sigma(k-1)}$ in `main.tex:114` and
lines 136/140 is correct.)*

#### Compiling counterexamples and amended theorems

In `Papers/arxiv-2512.11185/VCGRevenue.lean` (`namespace Papers.arxiv_2512_11185`):

- `exists_vcgNashEquilibrium_vcgRevenue_gt_vcgPrintedRevenue` (Item 1a): on $N = 2$ with
  $t = (1, 1) > 0$, $w = (2, 1) > 0$, $v = (2, 1)$, and $b = (2, 2)$, we have
  $\sigma = \mathrm{Tuple.sortDesc}\, b = 1$,
  `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b`, and
  `vcgRevenue t b 1 = 2 > 1 = vcgPrintedRevenue t v 1`.
- `exists_nonAntitone_vcgEquilibrium_not_vcgMaxBid` (Item 1b): on $N = 3$ with $t = (1, 1, 1) > 0$,
  $w = (10, 2, 1) > 0$, $v = (10, 2, 1)$, and $\sigma = \mathrm{swap}(0, 1)$, $\sigma$ admits VCG
  Nash equilibria (realized by `vcgPrefixMinBid`), yet `vcgMaxBid v σ` fails
  `IsVCGNashEquilibrium` and `vcgFixedPermMaxRevenue t v σ = 6 < 22 = vcgMaxRevenue t v σ`.
- `exists_vcgNashEquilibrium_nonSorted_revenue_gt_sortedMax` (Item 1c): on $N = 3$ with
  $t = (1, 1, 100) > 0$, $w = (10, 2, 100) > 0$, $v = (10, 2, 1)$ (sorted by $\sigma = 1$), the bid
  profile $b = (10, 1, 10)$ has $\sigma' = \mathrm{Tuple.sortDesc}\, b = \mathrm{swap}(1, 2)$,
  satisfies `GameTheory.IsNashEquilibrium ((vcgMechanism t).inducedGame v) b`, and achieves
  organizer revenue $1101 > 410 = \mathrm{vcgMaxRevenue}(t, v, 1) > 202 =
  \mathrm{vcgPrintedRevenue}(t, v, 1)$.
- `exists_isVCGNashEquilibrium_iff_dist2_antitone`,
  `vcgRevenue_le_vcgFixedPermMaxRevenue_of_isVCGNashEquilibrium`,
  `vcgFixedPermMaxRevenue_eq_vcgMaxRevenue_of_antitone`, and
  `isVCGNashEquilibrium_vcgMaxBid_and_vcgRevenue_le` prove the exact general fixed-$\sigma$
  characterization and its sorted-order specialization to `vcgMaxRevenue t v σ`.

---

### Item 2 — Lemma 3 (`main.tex`, lines 183–224, `arXiv:2512.11185v1`)

#### Source statement and proof step

In the proof of Lemma 3 (`main.tex:219`, noting the same reversed quotient inequality direction as
in Lemma 2), the GSP no-deviation inequalities for the participant in queue slot $k$ are:

- no profitable deviation to an earlier slot $j < k$:
  $$v_{\sigma(k)} \sum_{j \le i < k} t_{\sigma(i)} \le B_{\sigma(j)} - B_{\sigma(k+1)},$$
- no profitable deviation to a later slot $j > k$:
  $$B_{\sigma(k+1)} - B_{\sigma(j+1)} \le v_{\sigma(k)} \sum_{k < i \le j} t_{\sigma(i)}.$$

Re-indexing the first inequality by $k + 1 \mapsto k$ gives the lower bound
$v_{\sigma(k-1)} \sum_{j \le i < k-1} t_{\sigma(i)} \le B_{\sigma(j)} - B_{\sigma(k)}$ (including
the boundary slot $k = N$ with sentinel bid $B_{\sigma(N)} = 0$). Re-indexing the second inequality
by $(k + 1, j + 1) \mapsto (j, k)$ (for $1 \le j < k \le N$) gives the upper bound

$$B_{\sigma(j)} - B_{\sigma(k)} \le v_{\sigma(j-1)} \sum_{j \le i < k} t_{\sigma(i)},$$

where the valuation prefactor is $v_{\sigma(j-1)}$ (the ratio of the deviating participant in slot
$j - 1$) and the service-time sum runs over $j \le i < k$. In lines 186 and 222 of `main.tex`, the
upper bound is instead printed with prefactor $v_{\sigma(k-1)}$ and index range
$j - 1 \le i < k - 1$:

$$v_{\sigma(k-1)}\left(\sum_{j \le i < k-1} t_{\sigma(i)}\right) \le B_{\sigma(j)} - B_{\sigma(k)}
  \le v_{\sigma(k-1)}\left(\sum_{j-1 \le i < k-1} t_{\sigma(i)}\right).$$

#### Compiling counterexample and amended theorems

In `Papers/arxiv-2512.11185/GSPQueuetion.lean` and `Papers/arxiv-2512.11185/GSPRevenue.lean`
(`namespace Papers.arxiv_2512_11185`):

- `exists_gspNashEquilibrium_not_printedLemma3` constructs a $3$-participant instance with
  $t = (1, 1, 1) > 0$, $w = (3, 2, 1) > 0$, $v = (3, 2, 1)$, and sorted queue order $\sigma = 1$,
  for which $B = \mathrm{gspMaxBid}(t, v, 1) = (8, 5, 2)$ satisfies
  $\mathrm{Tuple.sortDesc}\, B = 1$,
  `GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B`, and
  `IsGSPNashEquilibrium t v B 1`, yet at interior slots $j = 1 < k = 2$ we have
  $$B_{\sigma(1)} - B_{\sigma(2)} = 5 - 2 = 3 > 2 = v_{\sigma(1)} t_{\sigma(0)},$$
  violating `IsGSPPrintedLemma3Condition t v B 1`.
- `isGSPNashEquilibrium_iff_interval_sums`, `isGSPNashEquilibrium_iff_quotient_bounds`,
  `isGSPNashEquilibrium_iff_extBid_sub_bounds`,
  `isNashEquilibrium_gspMechanism_iff_extBid_sub_bounds`, and
  `isGSPNashEquilibrium_bid_sub_bounds` prove the exact necessary and sufficient GSP Nash
  equilibrium characterizations and repaired pairwise bid-difference bounds.

---

### Item 3 — Theorem 3 (`main.tex`, lines 226–238, `arXiv:2512.11185v1`)

#### Source statement and proof step

In the proof of Theorem 3 (`main.tex:231-237`), telescoping the adjacent downward-deviation bounds
$B_{\sigma(m)} - B_{\sigma(m+1)} \le v_{\sigma(m-1)} t_{\sigma(m)}$ yields the extremal GSP Nash
equilibrium bid profile

$$B_{\sigma(j)} = \sum_{i \ge j} t_{\sigma(i)} v_{\sigma(i-1)},$$

which achieves organizer GSP revenue equal to the maximum sorted-order VCG equilibrium revenue

$$\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j-1)}.$$

Two discrepancies appear in Theorem 3 (`main.tex:227, 237`):

1. **Printed revenue formulas (`main.tex:227, 237`)**: Line 237 at the end of the proof prints the
   unshifted sum $\sum_{j > i} t_{\sigma(i)} t_{\sigma(j)} v_{\sigma(j)}$, while line 227 in the
   theorem statement prints $\sum_{j \le i} t_{\sigma(j)} t_{\sigma(i)} v_{\sigma(i)}$ (including
   diagonal terms $j = i$).
2. **"Non-descending" monotonicity direction (`main.tex:227`)**: Line 227 states "in case when all
   $v_{\sigma(i)}$-s are sorted in non-descending order", whereas equilibrium existence and the
   optimal queue order require $v_{\sigma(i)}$ sorted in **non-increasing** (`Antitone (v ∘ σ)`)
   order; under a strictly increasing (non-descending) order, no GSP Nash equilibrium need exist.

#### Compiling counterexamples and amended theorems

In `Papers/arxiv-2512.11185/GSPRevenue.lean` (`namespace Papers.arxiv_2512_11185`):

- `exists_gspNashEquilibrium_gspRevenue_ne_printedTheorem3` (Item 3a): on $N = 2$ with
  $t = (1, 1) > 0$, $w = (2, 1) > 0$, $v = (2, 1)$, and $\sigma = 1$, $B = \mathrm{gspMaxBid}(t,
  v, 1) = (4, 2)$ satisfies $\mathrm{Tuple.sortDesc}\, B = 1$ and
  `GameTheory.IsNashEquilibrium ((gspMechanism t).inducedGame v) B`, achieving maximum GSP
  equilibrium revenue `gspRevenue t B 1 = vcgMaxRevenue t v 1 = 2`, whereas the proof display
  (`main.tex:237`) gives `vcgPrintedRevenue t v 1 = 1` and the statement display (`main.tex:227`)
  gives `gspPrintedTheorem3Revenue t v 1 = 4`.
- `exists_monotone_no_gspNashEquilibrium` (Item 3b): on $N = 3$ with $t = (1, 1, 1) > 0$,
  $w = (1, 2, 3) > 0$, $v = (1, 2, 3)$, and $\sigma = 1$, $v \circ \sigma$ is non-descending
  (`Monotone (v ∘ σ)`), yet no bid vector $B : \mathrm{Fin}\, 3 \to \mathbb{R}$ satisfies
  `IsGSPNashEquilibrium t v B 1`.
- `isGSPNashEquilibrium_gspMaxBid`, `isNashEquilibrium_gspMechanism_gspMaxBid`,
  `gspRevenue_le_vcgMaxRevenue_of_isGSPNashEquilibrium`, `gspRevenue_gspMaxBid`, and
  `isGSPNashEquilibrium_gspMaxBid_and_gspRevenue_le` prove that `gspMaxBid t v σ` is a GSP Nash
  equilibrium (and strategic-form Nash equilibrium of `gspMechanism t` when $v > 0$) under
  $t > 0$, $v \ge 0$, and `Antitone (v ∘ σ)`, attaining the sharp maximum revenue
  `vcgMaxRevenue t v σ` across all GSP Nash equilibria with queue order $\sigma$.

## Source & Attribution

- **Title**: *Positional queuetions*
- **Author(s)**: Vladimir Yankovskiy
- **Copyright**: Copyright © 2025 Vladimir Yankovskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11185 (`arXiv:2512.11185v1`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
