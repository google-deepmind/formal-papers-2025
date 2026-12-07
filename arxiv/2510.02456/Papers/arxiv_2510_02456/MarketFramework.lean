module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Jha, Valentin Leplat, and Anh Huy
   Phan, "Market-Driven Subset Selection for Budgeted Training", arXiv:2510.02456 (v2),
   https://arxiv.org/abs/2510.02456v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation

/-!
# Market-Based Data Selection Framework via Logarithmic Market Scoring Rules

This module formalizes Section 3 of Ashish Jha, Valentin Leplat, and
Anh Huy Phan, *"Market-Driven Subset Selection for Budgeted Training"* (`arXiv:2510.02456v2`):

1. **Subset selection as LMSR market pricing**: the Logarithmic Market Scoring Rule cost function
   `Papers.arxiv_2510_02456.lmsrCost` ($C(q) = \beta \log \sum_{j \in s} \exp(q_j / \beta)$) and
   implied equilibrium price distribution `Papers.arxiv_2510_02456.lmsrPrice`
   ($p_i(q) = \partial C / \partial q_i = [\mathrm{softmax}(q / \beta)]_i$), simplex membership,
   chain-rule and coordinate partial derivative theorems, shift invariance, bounded market-maker
   loss, global convexity, order preservation, share-difference log-odds recovery, proper scoring
   rule optimality of truthful belief reporting, binary LMSR mechanics, and high-liquidity uniform
   smoothing as $\beta \to +\infty$.
2. **Aggregating heterogeneous signals**: linear signal aggregation
   `Papers.arxiv_2510_02456.aggregateShare`
   ($q_i = \sum_{m \in \mathcal{M}} w_m \tilde{s}^{(m)}_i$) and uniform signal weights
   `Papers.arxiv_2510_02456.uniformSignalWeight` ($w_m = 1 / M$).
3. **Token-aware selection under budget constraints**: length-penalized price-per-token selection
   scores `Papers.arxiv_2510_02456.tokenSelectionScore` ($\rho_i = p_i / \ell_i^\gamma$) and the
   special cases $\gamma = 0$ (raw price ranking) and $\gamma = 1$ (price-per-token ranking).
4. **Topic-separable LMSR markets**: topic fibers `Papers.arxiv_2510_02456.topicGroup`,
   topic-separable cost `Papers.arxiv_2510_02456.topicLmsrCost` and gradient prices
   `Papers.arxiv_2510_02456.topicLmsrPrice`, coordinate partial derivative theorem, within-topic
   budget normalization, global probability simplex membership, and empirical topic distribution
   preservation via `Papers.arxiv_2510_02456.proportionalTopicBudget`.
5. **Market-based greedy token-budgeted selection algorithm**:
   `Papers.arxiv_2510_02456.greedyTokenSelectAux`,
   `Papers.arxiv_2510_02456.greedyTokenSelect`, and
   `Papers.arxiv_2510_02456.greedyTokenSelectFinset`, together with subset, nodup,
   head-inclusion, and token-budget feasibility guarantees ($\sum_{i \in \mathcal{S}} \ell_i \le
   B$).

## Main declarations

- `Papers.arxiv_2510_02456.lmsrCost`, `Papers.arxiv_2510_02456.lmsrCost_def`,
  `Papers.arxiv_2510_02456.lmsrCost_eq_mul_log_sum_exp`, `Papers.arxiv_2510_02456.lmsrPrice`,
  `Papers.arxiv_2510_02456.lmsrPrice_def`, `Papers.arxiv_2510_02456.lmsrPrice_apply`,
  `Papers.arxiv_2510_02456.lmsrPrice_eq_exp_div_sum_exp`,
  `Papers.arxiv_2510_02456.lmsrCost_empty`, `Papers.arxiv_2510_02456.lmsrCost_singleton`,
  `Papers.arxiv_2510_02456.lmsrPrice_empty`,
  `Papers.arxiv_2510_02456.lmsrPrice_singleton_self`: LMSR cost and price functionals and basic
  evaluations.
- `Papers.arxiv_2510_02456.lmsrPrice_nonneg`, `Papers.arxiv_2510_02456.lmsrPrice_pos`,
  `Papers.arxiv_2510_02456.lmsrPrice_le_one`, `Papers.arxiv_2510_02456.sum_lmsrPrice`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_lmsrPrice`,
  `Papers.arxiv_2510_02456.log_lmsrPrice`: simplex membership and logarithmic price identity.
- `Papers.arxiv_2510_02456.hasDerivAt_lmsrCost_comp`,
  `Papers.arxiv_2510_02456.hasDerivAt_lmsrPrice_comp`,
  `Papers.arxiv_2510_02456.hasDerivAt_lmsrCost_update`,
  `Papers.arxiv_2510_02456.deriv_lmsrCost_update`,
  `Papers.arxiv_2510_02456.hasDerivAt_lmsrPrice_update`: chain-rule and coordinate partial
  derivative identities realizing $p_i(q) = \partial C / \partial q_i$.
- `Papers.arxiv_2510_02456.lmsrCost_add_const`, `Papers.arxiv_2510_02456.lmsrPrice_add_const`,
  `Papers.arxiv_2510_02456.lmsrPrice_const`, `Papers.arxiv_2510_02456.sup'_le_lmsrCost`,
  `Papers.arxiv_2510_02456.lmsrCost_le_sup'_add_mul_log_card`,
  `Papers.arxiv_2510_02456.convexOn_univ_lmsrCost`,
  `Papers.arxiv_2510_02456.lmsrPrice_le_lmsrPrice_iff`,
  `Papers.arxiv_2510_02456.lmsrPrice_lt_lmsrPrice_iff`,
  `Papers.arxiv_2510_02456.sub_eq_mul_log_div_lmsrPrice`,
  `Papers.arxiv_2510_02456.eq_add_const_of_lmsrPrice_eq`,
  `Papers.arxiv_2510_02456.expectedTraderUtility_le`,
  `Papers.arxiv_2510_02456.expectedTraderUtility_eq_iff`: shift invariance, sandwich bounds,
  convexity, monotonicity, price uniqueness up to additive constants, and proper scoring rule
  optimality.
- `Papers.arxiv_2510_02456.binaryLmsrCost`, `Papers.arxiv_2510_02456.binaryLmsrPrice`,
  `Papers.arxiv_2510_02456.binaryLmsrPrice_eq_inv_one_add_exp_neg`,
  `Papers.arxiv_2510_02456.hasDerivAt_binaryLmsrCost`,
  `Papers.arxiv_2510_02456.lmsrCost_univ_bool`,
  `Papers.arxiv_2510_02456.lmsrPrice_univ_bool_true`,
  `Papers.arxiv_2510_02456.lmsrPrice_univ_bool_false`,
  `Papers.arxiv_2510_02456.tendsto_lmsrPrice_atTop`: two-outcome LMSR mechanics and
  high-liquidity uniform smoothing limit.
- `Papers.arxiv_2510_02456.aggregateShare`, `Papers.arxiv_2510_02456.uniformSignalWeight`,
  `Papers.arxiv_2510_02456.sum_uniformSignalWeight`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_uniformSignalWeight`,
  `Papers.arxiv_2510_02456.aggregateShare_uniformSignalWeight`: multi-signal linear share
  aggregation.
- `Papers.arxiv_2510_02456.tokenSelectionScore`,
  `Papers.arxiv_2510_02456.tokenSelectionScore_zero`,
  `Papers.arxiv_2510_02456.tokenSelectionScore_one`,
  `Papers.arxiv_2510_02456.tokenSelectionScore_nonneg`,
  `Papers.arxiv_2510_02456.tokenSelectionScore_pos`,
  `Papers.arxiv_2510_02456.tokenSelectionScore_le_of_le_of_ge`: length-penalized price-per-token
  selection score.
- `Papers.arxiv_2510_02456.topicGroup`, `Papers.arxiv_2510_02456.topicLmsrCost`,
  `Papers.arxiv_2510_02456.topicLmsrPrice`,
  `Papers.arxiv_2510_02456.proportionalTopicBudget`,
  `Papers.arxiv_2510_02456.hasDerivAt_topicLmsrCost_update`,
  `Papers.arxiv_2510_02456.deriv_topicLmsrCost_update`,
  `Papers.arxiv_2510_02456.sum_topicLmsrPrice_topicGroup`,
  `Papers.arxiv_2510_02456.sum_topicLmsrPrice`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_topicLmsrPrice`,
  `Papers.arxiv_2510_02456.sum_proportionalTopicBudget`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_proportionalTopicBudget`,
  `Papers.arxiv_2510_02456.sum_topicLmsrPrice_proportionalTopicBudget`: topic-separable LMSR
  markets and topic-budget preservation.
- `Papers.arxiv_2510_02456.greedyTokenSelectAux`, `Papers.arxiv_2510_02456.greedyTokenSelect`,
  `Papers.arxiv_2510_02456.greedyTokenSelectFinset`,
  `Papers.arxiv_2510_02456.greedyTokenSelect_sublist`,
  `Papers.arxiv_2510_02456.greedyTokenSelect_nodup`,
  `Papers.arxiv_2510_02456.greedyTokenSelectFinset_subset`,
  `Papers.arxiv_2510_02456.sum_greedyTokenSelect_le_budget`,
  `Papers.arxiv_2510_02456.sum_greedyTokenSelectFinset_le_budget`,
  `Papers.arxiv_2510_02456.head_mem_greedyTokenSelect`: greedy token-budgeted selection and
  budget feasibility guarantees.

## Source correspondence

- Section: market-based data selection framework overview.
- Equation: `lmsrCost`, `lmsrCost_def`, `lmsrCost_eq_mul_log_sum_exp`,
  `lmsrCost_empty`, `lmsrCost_singleton`, `lmsrCost_add_const`, `sup'_le_lmsrCost`,
  `lmsrCost_le_sup'_add_mul_log_card`, `convexOn_univ_lmsrCost`, `expectedTraderUtility_le`,
  `expectedTraderUtility_eq_iff`.
- Equation: `lmsrPrice`, `lmsrPrice_def`, `lmsrPrice_apply`,
  `lmsrPrice_eq_exp_div_sum_exp`, `lmsrPrice_empty`, `lmsrPrice_singleton_self`,
  `lmsrPrice_nonneg`, `lmsrPrice_pos`, `lmsrPrice_le_one`, `sum_lmsrPrice`,
  `isSimplexWeightOn_lmsrPrice`, `log_lmsrPrice`, `hasDerivAt_lmsrCost_comp`,
  `hasDerivAt_lmsrPrice_comp`, `hasDerivAt_lmsrCost_update`, `deriv_lmsrCost_update`,
  `hasDerivAt_lmsrPrice_update`, `lmsrPrice_add_const`, `lmsrPrice_const`,
  `lmsrPrice_le_lmsrPrice_iff`, `lmsrPrice_lt_lmsrPrice_iff`, `sub_eq_mul_log_div_lmsrPrice`,
  `eq_add_const_of_lmsrPrice_eq`.
- Figure: `binaryLmsrCost`, `binaryLmsrCost_def`, `binaryLmsrPrice`,
  `binaryLmsrPrice_def`, `binaryLmsrPrice_eq_inv_one_add_exp_neg`, `hasDerivAt_binaryLmsrCost`,
  `binaryLmsrPrice_zero`, `binaryLmsrPrice_pos`, `binaryLmsrPrice_lt_one`, `lmsrCost_univ_bool`,
  `lmsrPrice_univ_bool_true`, `lmsrPrice_univ_bool_false`.
- Figure: `tendsto_lmsrPrice_atTop`.
- Equation: `aggregateShare`, `aggregateShare_def`, `aggregateShare_apply`,
  `aggregateShare_empty`, `aggregateShare_singleton`, `uniformSignalWeight`,
  `uniformSignalWeight_def`, `uniformSignalWeight_apply`, `sum_uniformSignalWeight`,
  `isSimplexWeightOn_uniformSignalWeight`, `aggregateShare_uniformSignalWeight`.
- Equation: `tokenSelectionScore`, `tokenSelectionScore_def`,
  `tokenSelectionScore_apply`, `tokenSelectionScore_zero`, `tokenSelectionScore_one`,
  `tokenSelectionScore_nonneg`, `tokenSelectionScore_pos`, `tokenSelectionScore_le_of_le_of_ge`.
- Section, Equation, and
  Equation: `topicGroup`, `topicGroup_def`, `mem_topicGroup`,
  `topicLmsrCost`, `topicLmsrCost_def`, `topicLmsrPrice`, `topicLmsrPrice_def`,
  `topicLmsrPrice_apply`, `proportionalTopicBudget`, `proportionalTopicBudget_def`,
  `hasDerivAt_topicLmsrCost_update`, `deriv_topicLmsrCost_update`, `topicLmsrPrice_nonneg`,
  `sum_topicLmsrPrice_topicGroup`, `sum_topicLmsrPrice`, `isSimplexWeightOn_topicLmsrPrice`,
  `sum_proportionalTopicBudget`, `isSimplexWeightOn_proportionalTopicBudget`,
  `sum_topicLmsrPrice_proportionalTopicBudget`.
- Algorithm: `greedyTokenSelectAux`, `greedyTokenSelect`,
  `greedyTokenSelect_def`, `greedyTokenSelect_nil`, `greedyTokenSelectFinset`,
  `greedyTokenSelectFinset_def`, `greedyTokenSelect_sublist`, `mem_greedyTokenSelect`,
  `greedyTokenSelect_nodup`, `greedyTokenSelectFinset_subset`, `sum_greedyTokenSelect_le_budget`,
  `sum_greedyTokenSelectFinset_le_budget`, `head_mem_greedyTokenSelect`.
-/

public section

open Finset Filter Real Set
open scoped Topology

namespace Papers.arxiv_2510_02456

section LMSR

variable {ι : Type*}

/-! ### Subset selection as LMSR market pricing -/

/-- The Logarithmic Market Scoring Rule (LMSR) cost function
$C_\beta(q) = \beta \log \sum_{j \in s} \exp(q_j / \beta)$ over a finite pool of examples
`s : Finset ι` with liquidity parameter `β : ℝ` and share vector `q : ι → ℝ`. -/
@[expose] noncomputable def lmsrCost (s : Finset ι) (β : ℝ) (q : ι → ℝ) : ℝ :=
  β * s.logSumExp (fun j ↦ q j / β)

/-- The LMSR implied equilibrium price vector
$p_i(q) = [\mathrm{softmax}(q / \beta)]_i = \exp(q_i / \beta) / \sum_{j \in s} \exp(q_j / \beta)$
for example `i : ι` in pool `s : Finset ι` at liquidity `β : ℝ` and shares `q : ι → ℝ`. -/
@[expose] noncomputable def lmsrPrice (s : Finset ι) (β : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  s.softmax (fun j ↦ q j / β) i

/-- Definitional expansion of `lmsrCost` in terms of `Finset.logSumExp`. -/
lemma lmsrCost_def (s : Finset ι) (β : ℝ) (q : ι → ℝ) :
    lmsrCost s β q = β * s.logSumExp (fun j ↦ q j / β) :=
  rfl

/-- Expansion of `lmsrCost` as $\beta \log \sum_{j \in s} \exp(q_j / \beta)$. -/
lemma lmsrCost_eq_mul_log_sum_exp (s : Finset ι) (β : ℝ) (q : ι → ℝ) :
    lmsrCost s β q = β * Real.log (∑ j ∈ s, Real.exp (q j / β)) := by
  rw [lmsrCost_def, Finset.logSumExp_def]

/-- Function-level definitional expansion of `lmsrPrice` via `Finset.softmax`. -/
lemma lmsrPrice_def (s : Finset ι) (β : ℝ) (q : ι → ℝ) :
    lmsrPrice s β q = s.softmax (fun j ↦ q j / β) :=
  rfl

/-- Pointwise evaluation of `lmsrPrice` via `Finset.softmax`. -/
lemma lmsrPrice_apply (s : Finset ι) (β : ℝ) (q : ι → ℝ) (i : ι) :
    lmsrPrice s β q i = s.softmax (fun j ↦ q j / β) i :=
  rfl

/-- Explicit exponential ratio formula for `lmsrPrice`:
$p_i(q) = \exp(q_i / \beta) / \sum_{j \in s} \exp(q_j / \beta)$. -/
lemma lmsrPrice_eq_exp_div_sum_exp (s : Finset ι) (β : ℝ) (q : ι → ℝ) (i : ι) :
    lmsrPrice s β q i = Real.exp (q i / β) / ∑ j ∈ s, Real.exp (q j / β) := by
  rw [lmsrPrice_apply, Finset.softmax_apply]

/-- On the empty example pool `∅`, `lmsrCost` evaluates to `0`. -/
@[simp, grind =]
lemma lmsrCost_empty (β : ℝ) (q : ι → ℝ) :
    lmsrCost (∅ : Finset ι) β q = 0 := by
  simp [lmsrCost_def]

/-- On a singleton pool `{a}` with nonzero liquidity `β ≠ 0`, `lmsrCost` evaluates to
`q a`. -/
theorem lmsrCost_singleton (a : ι) {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) :
    lmsrCost ({a} : Finset ι) β q = q a := by
  rw [lmsrCost_def, Finset.logSumExp_singleton, mul_div_cancel₀ _ hβ]

/-- On the empty example pool `∅`, `lmsrPrice` evaluates to `0`. -/
@[simp, grind =]
lemma lmsrPrice_empty (β : ℝ) (q : ι → ℝ) (i : ι) :
    lmsrPrice (∅ : Finset ι) β q i = 0 := by
  simp [lmsrPrice_apply]

/-- On a singleton pool `{a}`, the LMSR price at `a` equals `1`. -/
@[simp, grind =]
lemma lmsrPrice_singleton_self (a : ι) (β : ℝ) (q : ι → ℝ) :
    lmsrPrice ({a} : Finset ι) β q a = 1 := by
  simp [lmsrPrice_apply]

/-- LMSR prices are nonnegative for all pools `s`, liquidities `β`, shares `q`, and examples `i`. -/
theorem lmsrPrice_nonneg (s : Finset ι) (β : ℝ) (q : ι → ℝ) (i : ι) :
    0 ≤ lmsrPrice s β q i :=
  s.softmax_nonneg (fun j ↦ q j / β) i

/-- On a nonempty pool `s`, every LMSR price `lmsrPrice s β q i` is strictly positive. -/
theorem lmsrPrice_pos {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (q : ι → ℝ) (i : ι) :
    0 < lmsrPrice s β q i :=
  s.softmax_pos hs (fun j ↦ q j / β) i

/-- For any member `i ∈ s`, the LMSR price `lmsrPrice s β q i` is at most `1`. -/
theorem lmsrPrice_le_one {s : Finset ι} (β : ℝ) (q : ι → ℝ) {i : ι} (hi : i ∈ s) :
    lmsrPrice s β q i ≤ 1 :=
  s.softmax_le_one (fun j ↦ q j / β) hi

/-- On any nonempty pool `s`, the LMSR prices sum to `1`. -/
@[simp, grind =]
theorem sum_lmsrPrice {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (q : ι → ℝ) :
    ∑ i ∈ s, lmsrPrice s β q i = 1 :=
  s.sum_softmax hs (fun j ↦ q j / β)

/-- On any nonempty pool `s`, `lmsrPrice s β q` forms a probability distribution in the simplex
(`s.IsSimplexWeightOn`). -/
theorem isSimplexWeightOn_lmsrPrice {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (q : ι → ℝ) :
    s.IsSimplexWeightOn (lmsrPrice s β q) :=
  s.isSimplexWeightOn_softmax hs (fun j ↦ q j / β)

/-- Logarithmic LMSR price identity: on a nonempty pool `s` with `β ≠ 0`,
$\log p_i(q) = (q_i - C_\beta(q)) / \beta$. -/
theorem log_lmsrPrice {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) (i : ι) :
    Real.log (lmsrPrice s β q i) = (q i - lmsrCost s β q) / β := by
  rw [lmsrPrice_apply, s.log_softmax hs (fun j ↦ q j / β) i, lmsrCost_def, sub_div,
    mul_div_cancel_left₀ _ hβ]

/-! ### Exact gradient and coordinate partial derivative theorems -/

/-- Chain rule for `lmsrCost` along a differentiable share path `q : ι → ℝ → ℝ`:
on a nonempty pool `s` with `β ≠ 0`, the derivative of `x ↦ lmsrCost s β (fun j ↦ q j x)` at `z`
is the LMSR price-weighted sum $\sum_{j \in s} p_j(q(z))\, q'_j$. -/
theorem hasDerivAt_lmsrCost_comp {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0)
    {q : ι → ℝ → ℝ} {q' : ι → ℝ} {z : ℝ} (hq : ∀ j ∈ s, HasDerivAt (q j) (q' j) z) :
    HasDerivAt (fun x ↦ lmsrCost s β (fun j ↦ q j x))
      (∑ j ∈ s, lmsrPrice s β (fun k ↦ q k z) j * q' j) z := by
  have hcomp :=
    (ProbabilityTheory.hasDerivAt_logSumExp_comp hs
      (fun j hj ↦ (hq j hj).div_const β)).const_mul β
  have heq :
      β * ∑ j ∈ s, s.softmax (fun k ↦ q k z / β) j * (q' j / β) =
        ∑ j ∈ s, lmsrPrice s β (fun k ↦ q k z) j * q' j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lmsrPrice_apply, ← mul_assoc, mul_comm β, mul_assoc, mul_div_cancel₀ _ hβ]
  simpa only [lmsrCost_def, heq] using hcomp

/-- Chain rule for `lmsrPrice` along a differentiable share path `q : ι → ℝ → ℝ`:
for `i ∈ s` and `β ≠ 0`, the derivative of `x ↦ lmsrPrice s β (fun j ↦ q j x) i` at `z` is
$\beta^{-1} p_i(q(z)) (q'_i - \sum_{j \in s} p_j(q(z)) q'_j)$. -/
theorem hasDerivAt_lmsrPrice_comp {s : Finset ι} {i : ι} (hi : i ∈ s) {β : ℝ} (hβ : β ≠ 0)
    {q : ι → ℝ → ℝ} {q' : ι → ℝ} {z : ℝ} (hq : ∀ j ∈ s, HasDerivAt (q j) (q' j) z) :
    HasDerivAt (fun x ↦ lmsrPrice s β (fun j ↦ q j x) i)
      (β⁻¹ * lmsrPrice s β (fun k ↦ q k z) i *
        (q' i - ∑ j ∈ s, lmsrPrice s β (fun k ↦ q k z) j * q' j)) z := by
  have hcomp :=
    ProbabilityTheory.hasDerivAt_softmax_comp hi fun j hj ↦ (hq j hj).div_const β
  have heq :
      s.softmax (fun k ↦ q k z / β) i *
          (q' i / β - ∑ j ∈ s, s.softmax (fun k ↦ q k z / β) j * (q' j / β)) =
        β⁻¹ * lmsrPrice s β (fun k ↦ q k z) i *
          (q' i - ∑ j ∈ s, lmsrPrice s β (fun k ↦ q k z) j * q' j) := by
    have hsum :
        ∑ j ∈ s, s.softmax (fun k ↦ q k z / β) j * (q' j / β) =
          (∑ j ∈ s, lmsrPrice s β (fun k ↦ q k z) j * q' j) / β := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [lmsrPrice_apply, mul_div_assoc]
    rw [hsum, lmsrPrice_apply, ← sub_div, div_eq_inv_mul]
    have hβ' : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    linarith [hβ']
  simpa only [lmsrPrice_apply, heq] using hcomp

private lemma hasDerivAt_update_apply [DecidableEq ι] (q : ι → ℝ) (i j : ι) (x : ℝ) :
    HasDerivAt (fun y ↦ Function.update q i y j) (if j = i then 1 else 0) x := by
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, ↓reduceIte]
    exact hasDerivAt_id' x
  · simp only [Function.update_of_ne hji, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
    exact hasDerivAt_const x (q j)

/-- Exact partial derivative identity $p_i(q) = \partial C_\beta(q) / \partial q_i$: for `i ∈ s`
and `β ≠ 0`, the partial derivative of `lmsrCost` with respect to coordinate `q i`
equals `lmsrPrice s β q i`. -/
theorem hasDerivAt_lmsrCost_update [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) :
    HasDerivAt (fun x ↦ lmsrCost s β (Function.update q i x)) (lmsrPrice s β q i) (q i) := by
  have hcomp :=
    hasDerivAt_lmsrCost_comp ⟨i, hi⟩ hβ fun j _ ↦ hasDerivAt_update_apply q i j (q i)
  have hval : (fun k ↦ Function.update q i (q i) k) = q := by rw [Function.update_eq_self]
  simpa only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ↓reduceIte] using hcomp

/-- `deriv` form of the LMSR gradient identity $\partial C_\beta(q) / \partial q_i = p_i(q)$ for
`i ∈ s` and `β ≠ 0`. -/
theorem deriv_lmsrCost_update [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) :
    deriv (fun x ↦ lmsrCost s β (Function.update q i x)) (q i) = lmsrPrice s β q i :=
  (hasDerivAt_lmsrCost_update hi hβ q).deriv

/-- Coordinate partial derivative of the LMSR price `lmsrPrice s β q i` with respect to `q j` for
`i, j ∈ s` and `β ≠ 0`:
$\partial p_i(q) / \partial q_j = \beta^{-1} p_i(q) (\delta_{i, j} - p_j(q))$. -/
theorem hasDerivAt_lmsrPrice_update [DecidableEq ι] {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) :
    HasDerivAt (fun x ↦ lmsrPrice s β (Function.update q j x) i)
      (β⁻¹ * lmsrPrice s β q i * ((if i = j then 1 else 0) - lmsrPrice s β q j)) (q j) := by
  have hcomp :=
    hasDerivAt_lmsrPrice_comp hi hβ fun k _ ↦ hasDerivAt_update_apply q j k (q j)
  have hval : (fun k ↦ Function.update q j (q j) k) = q := by rw [Function.update_eq_self]
  simpa only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj, ↓reduceIte] using hcomp

/-! ### Shift invariance, bounded loss, convexity, monotonicity, and proper scoring rule -/

/-- Adding a constant `c` to all shares shifts `lmsrCost` by `c` when `s` is nonempty
and `β ≠ 0`. -/
theorem lmsrCost_add_const {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0)
    (q : ι → ℝ) (c : ℝ) :
    lmsrCost s β (fun i ↦ q i + c) = lmsrCost s β q + c := by
  have hdiv : (fun i ↦ (q i + c) / β) = fun i ↦ q i / β + c / β := by
    ext i
    exact add_div (q i) c β
  rw [lmsrCost_def, lmsrCost_def, hdiv, s.logSumExp_add_const hs (fun i ↦ q i / β) (c / β),
    mul_add, mul_div_cancel₀ c hβ]

/-- `lmsrPrice` is invariant under adding a uniform shift `c` to all shares. -/
@[simp]
theorem lmsrPrice_add_const (s : Finset ι) {β : ℝ} (hβ : β ≠ 0) (q : ι → ℝ) (c : ℝ) :
    lmsrPrice s β (fun i ↦ q i + c) = lmsrPrice s β q := by
  have hdiv : (fun i ↦ (q i + c) / β) = fun i ↦ q i / β + (β * c) / (β * β) := by
    ext i
    rw [mul_div_mul_left c β hβ, ← add_div]
  rw [lmsrPrice_def, lmsrPrice_def, hdiv, s.softmax_add_const]

/-- On a nonempty pool `s`, equal shares `fun _ ↦ c` produce the uniform price `(s.card : ℝ)⁻¹`. -/
theorem lmsrPrice_const {s : Finset ι} (hs : s.Nonempty) (β : ℝ) (c : ℝ) (i : ι) :
    lmsrPrice s β (fun _ ↦ c) i = (s.card : ℝ)⁻¹ :=
  s.softmax_const hs (c / β) i

/-- Lower sandwich bound on `lmsrCost`: for nonempty `s` and `0 < β`,
$\max_{i \in s} q_i \le C_\beta(q)$. -/
theorem sup'_le_lmsrCost {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 < β) (q : ι → ℝ) :
    s.sup' hs q ≤ lmsrCost s β q := by
  refine s.sup'_le hs q fun i hi ↦ ?_
  have hle := s.le_logSumExp (fun j ↦ q j / β) hi
  have hmul := mul_le_mul_of_nonneg_left hle hβ.le
  rwa [mul_div_cancel₀ _ hβ.ne', ← lmsrCost_def] at hmul

/-- Upper sandwich bound on `lmsrCost` (bounded market-maker loss): for nonempty `s`
and `0 < β`, $C_\beta(q) \le \max_{i \in s} q_i + \beta \log |s|$. -/
theorem lmsrCost_le_sup'_add_mul_log_card {s : Finset ι} (hs : s.Nonempty) {β : ℝ}
    (hβ : 0 < β) (q : ι → ℝ) :
    lmsrCost s β q ≤ s.sup' hs q + β * Real.log s.card := by
  have hsup_le : s.sup' hs (fun j ↦ q j / β) ≤ s.sup' hs q / β :=
    s.sup'_le hs _ fun j hj ↦ div_le_div_of_nonneg_right (s.le_sup' q hj) hβ.le
  have hlog : s.logSumExp (fun j ↦ q j / β) ≤ s.sup' hs q / β + Real.log s.card := by
    linarith [s.logSumExp_le_sup'_add_log_card hs (fun j ↦ q j / β), hsup_le]
  have hmul := mul_le_mul_of_nonneg_left hlog hβ.le
  rw [mul_add, mul_div_cancel₀ _ hβ.ne', ← lmsrCost_def] at hmul
  exact hmul

/-- On a nonempty pool `s` with positive liquidity `0 < β`, `lmsrCost s β` is convex
on `Set.univ`. -/
theorem convexOn_univ_lmsrCost {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ Set.univ (lmsrCost s β) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  have hconv :=
    (s.convexOn_univ_logSumExp hs).2 (Set.mem_univ (fun j ↦ q₁ j / β))
      (Set.mem_univ (fun j ↦ q₂ j / β)) ha hb hab
  have hlin :
      (fun j ↦ (a • q₁ + b • q₂) j / β) =
        a • (fun j ↦ q₁ j / β) + b • (fun j ↦ q₂ j / β) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmul := mul_le_mul_of_nonneg_left (hlin ▸ hconv) hβ.le
  simp only [lmsrCost_def, smul_eq_mul] at hmul ⊢
  linarith

/-- For `0 < β` on a nonempty pool `s`, LMSR prices preserve weak share order:
`lmsrPrice s β q i ≤ lmsrPrice s β q j ↔ q i ≤ q j`. -/
theorem lmsrPrice_le_lmsrPrice_iff {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 < β)
    (q : ι → ℝ) (i j : ι) :
    lmsrPrice s β q i ≤ lmsrPrice s β q j ↔ q i ≤ q j := by
  rw [lmsrPrice_eq_exp_div_sum_exp, lmsrPrice_eq_exp_div_sum_exp,
    div_le_div_iff_of_pos_right (s.sum_exp_pos hs (fun k ↦ q k / β)),
    Real.exp_le_exp, div_le_div_iff_of_pos_right hβ]

/-- For `0 < β` on a nonempty pool `s`, LMSR prices preserve strict share order:
`lmsrPrice s β q i < lmsrPrice s β q j ↔ q i < q j`. -/
theorem lmsrPrice_lt_lmsrPrice_iff {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : 0 < β)
    (q : ι → ℝ) (i j : ι) :
    lmsrPrice s β q i < lmsrPrice s β q j ↔ q i < q j := by
  rw [lmsrPrice_eq_exp_div_sum_exp, lmsrPrice_eq_exp_div_sum_exp,
    div_lt_div_iff_of_pos_right (s.sum_exp_pos hs (fun k ↦ q k / β)),
    Real.exp_lt_exp, div_lt_div_iff_of_pos_right hβ]

/-- Share-difference recovery from LMSR log-price ratios: on a nonempty pool `s` with `β ≠ 0`,
$q_i - q_j = \beta \log(p_i(q) / p_j(q))$. -/
theorem sub_eq_mul_log_div_lmsrPrice {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0)
    (q : ι → ℝ) (i j : ι) :
    q i - q j = β * Real.log (lmsrPrice s β q i / lmsrPrice s β q j) := by
  rw [Real.log_div (lmsrPrice_pos hs β q i).ne' (lmsrPrice_pos hs β q j).ne',
    log_lmsrPrice hs hβ q i, log_lmsrPrice hs hβ q j, ← sub_div, sub_sub_sub_cancel_right,
    mul_div_cancel₀ _ hβ]

/-- Uniqueness of shares up to an additive constant: on a nonempty pool `s` with `β ≠ 0`, if two
share vectors `q₁` and `q₂` induce the same LMSR prices on `s`, then `q₁ - q₂` is constant on
`s`. -/
theorem eq_add_const_of_lmsrPrice_eq {s : Finset ι} (hs : s.Nonempty) {β : ℝ} (hβ : β ≠ 0)
    {q₁ q₂ : ι → ℝ} (h : ∀ i ∈ s, lmsrPrice s β q₁ i = lmsrPrice s β q₂ i)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    q₁ i - q₂ i = q₁ j - q₂ j := by
  have h₁ := sub_eq_mul_log_div_lmsrPrice hs hβ q₁ i j
  have h₂ := sub_eq_mul_log_div_lmsrPrice hs hβ q₂ i j
  rw [h i hi, h j hj] at h₁
  linarith

/-- Proper scoring rule upper bound for LMSR: for any true belief distribution `r : ι → ℝ` on `s`
(`hr : s.IsSimplexWeightOn r`) and liquidity `0 < β`, the expected trader utility
$\sum_{i \in s} r_i q_i - C_\beta(q)$ is bounded above by the scaled negative Shannon entropy
$\beta \sum_{i \in s} r_i \log r_i$. -/
theorem expectedTraderUtility_le {s : Finset ι} {r : ι → ℝ} (hr : s.IsSimplexWeightOn r)
    {β : ℝ} (hβ : 0 < β) (q : ι → ℝ) :
    ∑ i ∈ s, r i * q i - lmsrCost s β q ≤ β * ∑ i ∈ s, r i * Real.log (r i) := by
  have hvar := s.sum_mul_sub_sum_mul_log_le_logSumExp hr (fun i ↦ q i / β)
  have hmul := mul_le_mul_of_nonneg_left hvar hβ.le
  have hsum :
      β * ∑ i ∈ s, r i * (q i / β) = ∑ i ∈ s, r i * q i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm β, mul_assoc, mul_div_cancel₀ _ hβ.ne']
  rw [mul_sub, hsum, ← lmsrCost_def] at hmul
  linarith

/-- Proper scoring rule incentive-compatibility characterization for LMSR: for any true belief
distribution `r : ι → ℝ` on `s` (`hr : s.IsSimplexWeightOn r`) and `0 < β`, expected trader
utility $\sum_{i \in s} r_i q_i - C_\beta(q)$ achieves its maximum
$\beta \sum_{i \in s} r_i \log r_i$ if and only if the market prices match the true beliefs
(`∀ i ∈ s, r i = lmsrPrice s β q i`). -/
theorem expectedTraderUtility_eq_iff {s : Finset ι} {r : ι → ℝ} (hr : s.IsSimplexWeightOn r)
    {β : ℝ} (hβ : 0 < β) (q : ι → ℝ) :
    ∑ i ∈ s, r i * q i - lmsrCost s β q = β * ∑ i ∈ s, r i * Real.log (r i) ↔
      ∀ i ∈ s, r i = lmsrPrice s β q i := by
  have hsum :
      ∑ i ∈ s, r i * q i = β * ∑ i ∈ s, r i * (q i / β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm β, mul_assoc, mul_div_cancel₀ _ hβ.ne']
  have hiff :
      ∑ i ∈ s, r i * q i - lmsrCost s β q = β * ∑ i ∈ s, r i * Real.log (r i) ↔
        ∑ i ∈ s, r i * (q i / β) - ∑ i ∈ s, r i * Real.log (r i) =
          s.logSumExp (fun i ↦ q i / β) := by
    rw [hsum, lmsrCost_def]
    constructor <;> intro h
    · exact mul_left_cancel₀ hβ.ne' (by linarith)
    · linarith [congrArg (β * ·) h]
  rw [hiff, s.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hr (fun i ↦ q i / β)]
  rfl

/-! ### Binary LMSR mechanics and high-liquidity smoothing limit -/

/-- Binary LMSR cost function $C_\beta(z) = \beta \log(1 + \exp(z / \beta))$ for a two-outcome
market with net share difference `z : ℝ` and liquidity `β : ℝ`. -/
@[expose] noncomputable def binaryLmsrCost (β z : ℝ) : ℝ :=
  β * Real.log (1 + Real.exp (z / β))

/-- Binary LMSR implied price $p_\beta(z) = \exp(z / \beta) / (1 + \exp(z / \beta))$ for a
two-outcome market with net share difference `z : ℝ` and liquidity `β : ℝ`. -/
@[expose] noncomputable def binaryLmsrPrice (β z : ℝ) : ℝ :=
  Real.exp (z / β) / (1 + Real.exp (z / β))

/-- Definitional expansion of `binaryLmsrCost`. -/
lemma binaryLmsrCost_def (β z : ℝ) :
    binaryLmsrCost β z = β * Real.log (1 + Real.exp (z / β)) :=
  rfl

/-- Definitional expansion of `binaryLmsrPrice`. -/
lemma binaryLmsrPrice_def (β z : ℝ) :
    binaryLmsrPrice β z = Real.exp (z / β) / (1 + Real.exp (z / β)) :=
  rfl

/-- Logistic sigmoid representation of `binaryLmsrPrice`:
$p_\beta(z) = (1 + \exp(-z / \beta))^{-1}$. -/
theorem binaryLmsrPrice_eq_inv_one_add_exp_neg (β z : ℝ) :
    binaryLmsrPrice β z = (1 + Real.exp (-(z / β)))⁻¹ := by
  rw [binaryLmsrPrice_def, Real.exp_neg, ← one_div (Real.exp (z / β))]
  have hexp : Real.exp (z / β) ≠ 0 := Real.exp_ne_zero _
  have h1 : 1 + Real.exp (z / β) ≠ 0 := by linarith [Real.exp_pos (z / β)]
  field_simp [hexp, h1]
  ring

/-- Compatibility between `lmsrCost` on `(Finset.univ : Finset Bool)` and
`binaryLmsrCost`. -/
theorem lmsrCost_univ_bool (β z : ℝ) :
    lmsrCost (Finset.univ : Finset Bool) β (fun b ↦ if b then z else 0) =
      binaryLmsrCost β z := by
  rw [lmsrCost_eq_mul_log_sum_exp, binaryLmsrCost_def, Fintype.sum_bool]
  simp [add_comm]

/-- Compatibility between `lmsrPrice` at `true` on `(Finset.univ : Finset Bool)` and
`binaryLmsrPrice`. -/
theorem lmsrPrice_univ_bool_true (β z : ℝ) :
    lmsrPrice (Finset.univ : Finset Bool) β (fun b ↦ if b then z else 0) true =
      binaryLmsrPrice β z := by
  rw [lmsrPrice_eq_exp_div_sum_exp, binaryLmsrPrice_def, Fintype.sum_bool]
  simp [add_comm]

/-- Compatibility between `lmsrPrice` at `false` on `(Finset.univ : Finset Bool)` and
`1 - binaryLmsrPrice β z`. -/
theorem lmsrPrice_univ_bool_false (β z : ℝ) :
    lmsrPrice (Finset.univ : Finset Bool) β (fun b ↦ if b then z else 0) false =
      1 - binaryLmsrPrice β z := by
  rw [lmsrPrice_eq_exp_div_sum_exp, binaryLmsrPrice_def, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_div, Real.exp_zero]
  have hpos : 1 + Real.exp (z / β) ≠ 0 := by linarith [Real.exp_pos (z / β)]
  rw [add_comm (Real.exp (z / β)) 1]
  field_simp [hpos]
  ring

/-- Derivative of `binaryLmsrCost` with respect to share `z` for `β ≠ 0`:
$C'_\beta(z) = p_\beta(z)$. -/
theorem hasDerivAt_binaryLmsrCost {β : ℝ} (hβ : β ≠ 0) (z : ℝ) :
    HasDerivAt (binaryLmsrCost β) (binaryLmsrPrice β z) z := by
  let q : Bool → ℝ := fun b ↦ if b then z else 0
  have hderiv :=
    hasDerivAt_lmsrCost_update (s := (Finset.univ : Finset Bool)) (Finset.mem_univ true) hβ q
  have hfun :
      (fun x ↦ lmsrCost (Finset.univ : Finset Bool) β (Function.update q true x)) =
        binaryLmsrCost β := by
    ext x
    have hupd : Function.update q true x = fun b : Bool ↦ if b then x else 0 := by
      ext b
      cases b <;> rfl
    rw [hupd, lmsrCost_univ_bool]
  have hprice :
      lmsrPrice (Finset.univ : Finset Bool) β q true = binaryLmsrPrice β z :=
    lmsrPrice_univ_bool_true β z
  simpa only [hfun, hprice, q, ↓reduceIte] using hderiv

/-- At zero net share `z = 0`, the binary LMSR price equals `2⁻¹`. -/
@[simp, grind =]
theorem binaryLmsrPrice_zero (β : ℝ) :
    binaryLmsrPrice β 0 = 2⁻¹ := by
  rw [binaryLmsrPrice_def, zero_div, Real.exp_zero]
  norm_num

/-- For all `β` and `z`, the binary LMSR price is strictly positive. -/
theorem binaryLmsrPrice_pos (β z : ℝ) :
    0 < binaryLmsrPrice β z :=
  div_pos (Real.exp_pos _) (by linarith [Real.exp_pos (z / β)])

/-- For all `β` and `z`, the binary LMSR price is strictly less than `1`. -/
theorem binaryLmsrPrice_lt_one (β z : ℝ) :
    binaryLmsrPrice β z < 1 := by
  rw [binaryLmsrPrice_def, div_lt_one (by linarith [Real.exp_pos (z / β)])]
  linarith

/-- High-liquidity smoothing limit: on a nonempty pool `s`, as the liquidity parameter
$\beta \to +\infty$, the LMSR price `lmsrPrice s β q i` converges to the uniform weight
`(s.card : ℝ)⁻¹`. -/
theorem tendsto_lmsrPrice_atTop {s : Finset ι} (hs : s.Nonempty) (q : ι → ℝ) (i : ι) :
    Filter.Tendsto (fun β : ℝ ↦ lmsrPrice s β q i) Filter.atTop (nhds ((s.card : ℝ)⁻¹)) := by
  have h0 :=
    (s.tendsto_softmax_neg_mul_nhds_zero hs (fun j ↦ -q j) i).comp tendsto_inv_atTop_zero
  have heq :
      ((fun τ : ℝ ↦ s.softmax (fun j ↦ -(τ * -q j)) i) ∘ Inv.inv) =
        fun β : ℝ ↦ lmsrPrice s β q i := by
    ext β
    simp only [Function.comp_apply, lmsrPrice_apply, mul_neg, neg_neg, div_eq_inv_mul]
  rwa [heq] at h0

end LMSR

section SignalAggregation

variable {κ ι : Type*}

/-! ### Aggregating heterogeneous signals -/

/-- Linear aggregation of heterogeneous utility signals:
$q_i = \sum_{m \in \text{signals}} w_m \tilde{s}^{(m)}_i$, combining signal weights `w : κ → ℝ` and
standardized signal scores `s : κ → ι → ℝ` over `signals : Finset κ`. -/
@[expose] def aggregateShare (signals : Finset κ) (w : κ → ℝ) (s : κ → ι → ℝ) (i : ι) : ℝ :=
  ∑ m ∈ signals, w m * s m i

/-- Equal signal weight $w_m = 1 / M$ over a finite signal set `signals : Finset κ`. -/
@[expose] noncomputable def uniformSignalWeight (signals : Finset κ) (_ : κ) : ℝ :=
  (signals.card : ℝ)⁻¹

/-- Function-level definitional expansion of `aggregateShare`. -/
lemma aggregateShare_def (signals : Finset κ) (w : κ → ℝ) (s : κ → ι → ℝ) :
    aggregateShare signals w s = fun i ↦ ∑ m ∈ signals, w m * s m i :=
  rfl

/-- Pointwise evaluation formula for `aggregateShare`. -/
lemma aggregateShare_apply (signals : Finset κ) (w : κ → ℝ) (s : κ → ι → ℝ) (i : ι) :
    aggregateShare signals w s i = ∑ m ∈ signals, w m * s m i :=
  rfl

/-- With an empty signal set `∅`, `aggregateShare` evaluates to `0`. -/
@[simp, grind =]
lemma aggregateShare_empty (w : κ → ℝ) (s : κ → ι → ℝ) (i : ι) :
    aggregateShare (∅ : Finset κ) w s i = 0 := by
  simp [aggregateShare_apply]

/-- For a single signal `{m}`, `aggregateShare` reduces to `w m * s m i`. -/
@[simp, grind =]
lemma aggregateShare_singleton (m : κ) (w : κ → ℝ) (s : κ → ι → ℝ) (i : ι) :
    aggregateShare ({m} : Finset κ) w s i = w m * s m i := by
  simp [aggregateShare_apply]

/-- Function-level definitional expansion of `uniformSignalWeight`. -/
lemma uniformSignalWeight_def (signals : Finset κ) :
    uniformSignalWeight signals = fun _ ↦ (signals.card : ℝ)⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `uniformSignalWeight`. -/
lemma uniformSignalWeight_apply (signals : Finset κ) (m : κ) :
    uniformSignalWeight signals m = (signals.card : ℝ)⁻¹ :=
  rfl

/-- On a nonempty finite set of signals, `uniformSignalWeight` sums to `1`. -/
@[simp, grind =]
theorem sum_uniformSignalWeight {signals : Finset κ} (h : signals.Nonempty) :
    ∑ m ∈ signals, uniformSignalWeight signals m = 1 := by
  have hcard : (signals.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  rw [uniformSignalWeight_def, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- On a nonempty finite set of signals, `uniformSignalWeight` is a probability
simplex weight. -/
theorem isSimplexWeightOn_uniformSignalWeight {signals : Finset κ} (h : signals.Nonempty) :
    signals.IsSimplexWeightOn (uniformSignalWeight signals) :=
  ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), sum_uniformSignalWeight h⟩

/-- Under `uniformSignalWeight`, `aggregateShare` equals the arithmetic
mean of the signals `(∑ m ∈ signals, s m i) / signals.card`. -/
theorem aggregateShare_uniformSignalWeight (signals : Finset κ) (s : κ → ι → ℝ) (i : ι) :
    aggregateShare signals (uniformSignalWeight signals) s i =
      (∑ m ∈ signals, s m i) / (signals.card : ℝ) := by
  simp only [aggregateShare_apply, uniformSignalWeight_apply, ← Finset.mul_sum, div_eq_inv_mul]

end SignalAggregation

section TokenScore

variable {ι : Type*}

/-! ### Token-aware selection score under budget constraints -/

/-- The length-bias-adjusted price-per-token selection score $\rho_i = p_i / \ell_i^\gamma$ for
example `i : ι` with price `p i`, token length `ℓ i`, and length-bias exponent `γ : ℝ`. -/
@[expose] noncomputable def tokenSelectionScore (γ : ℝ) (p ℓ : ι → ℝ) (i : ι) : ℝ :=
  p i / (ℓ i) ^ γ

/-- Function-level definitional expansion of `tokenSelectionScore`. -/
lemma tokenSelectionScore_def (γ : ℝ) (p ℓ : ι → ℝ) :
    tokenSelectionScore γ p ℓ = fun i ↦ p i / (ℓ i) ^ γ :=
  rfl

/-- Pointwise evaluation formula for `tokenSelectionScore`. -/
lemma tokenSelectionScore_apply (γ : ℝ) (p ℓ : ι → ℝ) (i : ι) :
    tokenSelectionScore γ p ℓ i = p i / (ℓ i) ^ γ :=
  rfl

/-- When `γ = 0`, `tokenSelectionScore` reduces to ranking by raw price `p i`. -/
@[simp, grind =]
theorem tokenSelectionScore_zero (p ℓ : ι → ℝ) (i : ι) :
    tokenSelectionScore 0 p ℓ i = p i := by
  simp [tokenSelectionScore_apply]

/-- When `γ = 1`, `tokenSelectionScore` reduces to the price-per-token ratio
`p i / ℓ i`. -/
@[simp, grind =]
theorem tokenSelectionScore_one (p ℓ : ι → ℝ) (i : ι) :
    tokenSelectionScore 1 p ℓ i = p i / ℓ i := by
  simp [tokenSelectionScore_apply]

/-- For nonnegative price `0 ≤ p i` and nonnegative token count `0 ≤ ℓ i`,
`tokenSelectionScore` is nonnegative. -/
theorem tokenSelectionScore_nonneg (γ : ℝ) {p ℓ : ι → ℝ} {i : ι} (hp : 0 ≤ p i) (hℓ : 0 ≤ ℓ i) :
    0 ≤ tokenSelectionScore γ p ℓ i :=
  div_nonneg hp (Real.rpow_nonneg hℓ γ)

/-- For strictly positive price `0 < p i` and token length `0 < ℓ i`,
`tokenSelectionScore` is strictly positive. -/
theorem tokenSelectionScore_pos (γ : ℝ) {p ℓ : ι → ℝ} {i : ι} (hp : 0 < p i) (hℓ : 0 < ℓ i) :
    0 < tokenSelectionScore γ p ℓ i :=
  div_pos hp (Real.rpow_pos_of_pos hℓ γ)

/-- For length-bias exponent `0 ≤ γ`, `tokenSelectionScore` is monotone in price `p`
and antitone in token length `ℓ > 0`. -/
theorem tokenSelectionScore_le_of_le_of_ge {γ : ℝ} (hγ : 0 ≤ γ) {p ℓ : ι → ℝ} {i j : ι}
    (hpj : 0 ≤ p j) (hℓj : 0 < ℓ j) (hp : p i ≤ p j) (hℓ : ℓ j ≤ ℓ i) :
    tokenSelectionScore γ p ℓ i ≤ tokenSelectionScore γ p ℓ j := by
  rw [tokenSelectionScore_apply, tokenSelectionScore_apply]
  have hrpow_pos : 0 < (ℓ j) ^ γ := Real.rpow_pos_of_pos hℓj γ
  have hrpow_le : (ℓ j) ^ γ ≤ (ℓ i) ^ γ := Real.rpow_le_rpow hℓj.le hℓ hγ
  exact (div_le_div_of_nonneg_right hp ( hrpow_pos.le.trans hrpow_le)).trans
    (div_le_div_of_nonneg_left hpj hrpow_pos hrpow_le)

end TokenScore

section TopicMarkets

variable {ι τ : Type*}

/-! ### Topic-separable LMSR markets -/

/-- The topic group $\mathcal{I}_t = \{j \in s \mid \text{topic}(j) = t\}$ of examples in pool `s`
belonging to topic `t : τ`. -/
@[expose] def topicGroup [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (t : τ) : Finset ι :=
  s.filter (fun j ↦ topic j = t)

/-- The topic-separable LMSR cost function
$C(q) = \sum_{t \in \mathcal{T}} \alpha_t \beta_t
\log \sum_{j \in \mathcal{I}_t} \exp(q_j / \beta_t)$
with topic budgets `α : τ → ℝ` and topic liquidities `β : τ → ℝ`. -/
@[expose] noncomputable def topicLmsrCost [DecidableEq τ] (s : Finset ι) (topics : Finset τ)
    (topic : ι → τ) (α β : τ → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ t ∈ topics, α t * lmsrCost (topicGroup s topic t) (β t) q

/-- The topic-separable LMSR implied price
$p_i(q) = \alpha_{t(i)} [\mathrm{softmax}_{\mathcal{I}_{t(i)}}(q / \beta_{t(i)})]_i$ for example
`i : ι`. -/
@[expose] noncomputable def topicLmsrPrice [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (α β : τ → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  α (topic i) * lmsrPrice (topicGroup s topic (topic i)) (β (topic i)) q i

/-- The empirical topic-size budget $\alpha_t = |\mathcal{I}_t| / |s|$ proportional to the number
of examples in topic `t`. -/
@[expose] noncomputable def proportionalTopicBudget [DecidableEq τ] (s : Finset ι) (topic : ι → τ)
    (t : τ) : ℝ :=
  ((topicGroup s topic t).card : ℝ) / (s.card : ℝ)

/-- Definitional expansion of `topicGroup`. -/
lemma topicGroup_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (t : τ) :
    topicGroup s topic t = s.filter (fun j ↦ topic j = t) :=
  rfl

/-- Membership characterization for `topicGroup`. -/
@[simp, grind =]
lemma mem_topicGroup [DecidableEq τ] {s : Finset ι} {topic : ι → τ} {t : τ} {i : ι} :
    i ∈ topicGroup s topic t ↔ i ∈ s ∧ topic i = t :=
  Finset.mem_filter

/-- Definitional expansion of `topicLmsrCost`. -/
lemma topicLmsrCost_def [DecidableEq τ] (s : Finset ι) (topics : Finset τ) (topic : ι → τ)
    (α β : τ → ℝ) (q : ι → ℝ) :
    topicLmsrCost s topics topic α β q =
      ∑ t ∈ topics, α t * lmsrCost (topicGroup s topic t) (β t) q :=
  rfl

/-- Function-level definitional expansion of `topicLmsrPrice`. -/
lemma topicLmsrPrice_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (α β : τ → ℝ)
    (q : ι → ℝ) :
    topicLmsrPrice s topic α β q =
      fun i ↦ α (topic i) * lmsrPrice (topicGroup s topic (topic i)) (β (topic i)) q i :=
  rfl

/-- Pointwise evaluation formula for `topicLmsrPrice`. -/
lemma topicLmsrPrice_apply [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (α β : τ → ℝ)
    (q : ι → ℝ) (i : ι) :
    topicLmsrPrice s topic α β q i =
      α (topic i) * lmsrPrice (topicGroup s topic (topic i)) (β (topic i)) q i :=
  rfl

/-- Definitional expansion of `proportionalTopicBudget`. -/
lemma proportionalTopicBudget_def [DecidableEq τ] (s : Finset ι) (topic : ι → τ) (t : τ) :
    proportionalTopicBudget s topic t = ((topicGroup s topic t).card : ℝ) / (s.card : ℝ) :=
  rfl

/-- Coordinate partial derivative theorem for topic-separable LMSR cost: for `i ∈ s` with
`topic i ∈ topics` and `β (topic i) ≠ 0`,
$\partial C(q) / \partial q_i =
\alpha_{t(i)} [\mathrm{softmax}_{\mathcal{I}_{t(i)}}(q / \beta_{t(i)})]_i$. -/
theorem hasDerivAt_topicLmsrCost_update [DecidableEq ι] [DecidableEq τ]
    {s : Finset ι} {topics : Finset τ} {topic : ι → τ} {i : ι}
    (hi : i ∈ s) (ht : topic i ∈ topics) (α : τ → ℝ) {β : τ → ℝ}
    (hβ : β (topic i) ≠ 0) (q : ι → ℝ) :
    HasDerivAt (fun x ↦ topicLmsrCost s topics topic α β (Function.update q i x))
      (topicLmsrPrice s topic α β q i) (q i) := by
  have hterm (t : τ) :
      HasDerivAt
        (fun x ↦ α t * lmsrCost (topicGroup s topic t) (β t) (Function.update q i x))
        (if t = topic i then topicLmsrPrice s topic α β q i else 0) (q i) := by
    by_cases hti : t = topic i
    · subst hti
      have himem : i ∈ topicGroup s topic (topic i) := mem_topicGroup.mpr ⟨hi, rfl⟩
      simpa only [↓reduceIte, topicLmsrPrice_apply] using
        (hasDerivAt_lmsrCost_update himem hβ q).const_mul (α (topic i))
    · have hconst (x : ℝ) :
          lmsrCost (topicGroup s topic t) (β t) (Function.update q i x) =
            lmsrCost (topicGroup s topic t) (β t) q := by
        simp only [lmsrCost_eq_mul_log_sum_exp]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by
          rintro rfl
          exact hti (mem_topicGroup.mp hj).2.symm
        rw [Function.update_of_ne hji]
      have hite : (if t = topic i then topicLmsrPrice s topic α β q i else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hti h).elim
      simp_rw [hconst, hite]
      exact hasDerivAt_const (q i) (α t * lmsrCost (topicGroup s topic t) (β t) q)
  have hsum := HasDerivAt.fun_sum (u := topics) fun t _ ↦ hterm t
  simpa only [topicLmsrCost_def, Finset.sum_ite_eq', ht, ↓reduceIte] using hsum

/-- `deriv` form of the topic-separable LMSR gradient identity
$\partial C(q) / \partial q_i = p_i(q)$ for `i ∈ s`, `topic i ∈ topics`, and `β (topic i) ≠ 0`. -/
theorem deriv_topicLmsrCost_update [DecidableEq ι] [DecidableEq τ]
    {s : Finset ι} {topics : Finset τ} {topic : ι → τ} {i : ι}
    (hi : i ∈ s) (ht : topic i ∈ topics) (α : τ → ℝ) {β : τ → ℝ}
    (hβ : β (topic i) ≠ 0) (q : ι → ℝ) :
    deriv (fun x ↦ topicLmsrCost s topics topic α β (Function.update q i x)) (q i) =
      topicLmsrPrice s topic α β q i :=
  (hasDerivAt_topicLmsrCost_update hi ht α hβ q).deriv

/-- When the topic budget `α (topic i)` is nonnegative, the topic-separable LMSR price at `i` is
nonnegative. -/
theorem topicLmsrPrice_nonneg [DecidableEq τ] (s : Finset ι) (topic : ι → τ) {α : τ → ℝ}
    (β : τ → ℝ) (q : ι → ℝ) {i : ι} (hα : 0 ≤ α (topic i)) :
    0 ≤ topicLmsrPrice s topic α β q i :=
  mul_nonneg hα (lmsrPrice_nonneg _ _ _ _)

/-- On any nonempty topic group `topicGroup s topic t`, the topic-separable LMSR prices sum to the
topic budget `α t`. -/
@[simp, grind =]
theorem sum_topicLmsrPrice_topicGroup [DecidableEq τ] {s : Finset ι} {topic : ι → τ} {t : τ}
    (ht : (topicGroup s topic t).Nonempty) (α β : τ → ℝ) (q : ι → ℝ) :
    ∑ i ∈ topicGroup s topic t, topicLmsrPrice s topic α β q i = α t := by
  have hcongr :
      ∑ i ∈ topicGroup s topic t, topicLmsrPrice s topic α β q i =
        ∑ i ∈ topicGroup s topic t, α t * lmsrPrice (topicGroup s topic t) (β t) q i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [topicLmsrPrice_apply, (mem_topicGroup.mp hi).2]
  rw [hcongr, ← Finset.mul_sum, sum_lmsrPrice ht, mul_one]

/-- When `topics` covers the topics of all examples in `s`, every topic group in `topics` is
nonempty, and the topic budgets sum to `1`, the global topic-separable LMSR prices sum to `1` over
`s`. -/
theorem sum_topicLmsrPrice [DecidableEq τ] {s : Finset ι} {topics : Finset τ} {topic : ι → τ}
    (hcov : ∀ i ∈ s, topic i ∈ topics)
    (hne : ∀ t ∈ topics, (topicGroup s topic t).Nonempty)
    {α : τ → ℝ} (hα : ∑ t ∈ topics, α t = 1) (β : τ → ℝ) (q : ι → ℝ) :
    ∑ i ∈ s, topicLmsrPrice s topic α β q i = 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to hcov]
  have hfib :
      ∑ t ∈ topics, ∑ i ∈ topicGroup s topic t, topicLmsrPrice s topic α β q i =
        ∑ t ∈ topics, α t :=
    Finset.sum_congr rfl fun t ht ↦ sum_topicLmsrPrice_topicGroup (hne t ht) α β q
  exact hfib.trans hα

/-- When `topics` covers all examples in `s`, every topic group in `topics` is nonempty, and `α` is
a probability simplex weight on `topics`, the global price vector `topicLmsrPrice s topic α β q`
is a probability simplex weight on `s`. -/
theorem isSimplexWeightOn_topicLmsrPrice [DecidableEq τ] {s : Finset ι} {topics : Finset τ}
    {topic : ι → τ} (hcov : ∀ i ∈ s, topic i ∈ topics)
    (hne : ∀ t ∈ topics, (topicGroup s topic t).Nonempty)
    {α : τ → ℝ} (hα : topics.IsSimplexWeightOn α) (β : τ → ℝ) (q : ι → ℝ) :
    s.IsSimplexWeightOn (topicLmsrPrice s topic α β q) :=
  ⟨fun i hi ↦ topicLmsrPrice_nonneg s topic β q (hα.1 (topic i) (hcov i hi)),
    sum_topicLmsrPrice hcov hne hα.2 β q⟩

/-- On a nonempty pool `s` whose topic values lie in `topics`, the empirical proportional topic
budgets `proportionalTopicBudget s topic t = |\mathcal{I}_t| / |s|` sum to `1`. -/
theorem sum_proportionalTopicBudget [DecidableEq τ] {s : Finset ι} (hs : s.Nonempty)
    {topics : Finset τ} {topic : ι → τ} (hcov : ∀ i ∈ s, topic i ∈ topics) :
    ∑ t ∈ topics, proportionalTopicBudget s topic t = 1 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simp_rw [proportionalTopicBudget_def, topicGroup_def, ← Finset.sum_div, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter]
  have hfilt : s.filter (fun i ↦ topic i ∈ topics) = s :=
    Finset.filter_true_of_mem hcov
  rw [hfilt, div_self hcard]

/-- On a nonempty pool `s` whose topic values lie in `topics`,
`proportionalTopicBudget` is a probability simplex weight on `topics`. -/
theorem isSimplexWeightOn_proportionalTopicBudget [DecidableEq τ] {s : Finset ι}
    (hs : s.Nonempty) {topics : Finset τ} {topic : ι → τ}
    (hcov : ∀ i ∈ s, topic i ∈ topics) :
    topics.IsSimplexWeightOn (proportionalTopicBudget s topic) :=
  ⟨fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    sum_proportionalTopicBudget hs hcov⟩

/-- Setting topic budgets to `proportionalTopicBudget` preserves the empirical topic
distribution: on any nonempty topic group $\mathcal{I}_t$, the total price mass allocated to topic
`t` equals $|\mathcal{I}_t| / |s|$. -/
theorem sum_topicLmsrPrice_proportionalTopicBudget [DecidableEq τ] {s : Finset ι}
    {topic : ι → τ} {t : τ} (ht : (topicGroup s topic t).Nonempty)
    (β : τ → ℝ) (q : ι → ℝ) :
    ∑ i ∈ topicGroup s topic t,
      topicLmsrPrice s topic (proportionalTopicBudget s topic) β q i =
        proportionalTopicBudget s topic t :=
  sum_topicLmsrPrice_topicGroup ht (proportionalTopicBudget s topic) β q

end TopicMarkets

section GreedyAlgorithm

variable {ι : Type*}

/-! ### Market-based greedy token-budgeted selection algorithm -/

/-- Auxiliary pass for greedy token-budgeted subset selection: traverses a ranked list of examples
with running token total `used : ℝ` and selects each example `i` satisfying `used + ℓ i ≤ B`. -/
@[expose] noncomputable def greedyTokenSelectAux (ℓ : ι → ℝ) (B : ℝ) : List ι → ℝ → List ι
  | [], _ => []
  | i :: rest, used =>
    if used + ℓ i ≤ B then
      i :: greedyTokenSelectAux ℓ B rest (used + ℓ i)
    else
      greedyTokenSelectAux ℓ B rest used

/-- Greedy token-budgeted selection list: traverses `order : List ι` (sorted in descending order of
selection score $\rho_i$) starting from `0` used tokens and includes each example whose addition
respects the token budget `B : ℝ`. -/
@[expose] noncomputable def greedyTokenSelect (order : List ι) (ℓ : ι → ℝ) (B : ℝ) : List ι :=
  greedyTokenSelectAux ℓ B order 0

/-- Greedy token-budgeted selected `Finset` $\mathcal{S} \subseteq \mathcal{D}$ produced by
converting `greedyTokenSelect` to a `Finset`. -/
@[expose] noncomputable def greedyTokenSelectFinset [DecidableEq ι] (order : List ι) (ℓ : ι → ℝ)
    (B : ℝ) : Finset ι :=
  (greedyTokenSelect order ℓ B).toFinset

/-- Definitional expansion of `greedyTokenSelect`. -/
lemma greedyTokenSelect_def (order : List ι) (ℓ : ι → ℝ) (B : ℝ) :
    greedyTokenSelect order ℓ B = greedyTokenSelectAux ℓ B order 0 :=
  rfl

/-- Definitional expansion of `greedyTokenSelectFinset`. -/
lemma greedyTokenSelectFinset_def [DecidableEq ι] (order : List ι) (ℓ : ι → ℝ) (B : ℝ) :
    greedyTokenSelectFinset order ℓ B = (greedyTokenSelect order ℓ B).toFinset :=
  rfl

/-- On an empty candidate list `[]`, `greedyTokenSelect` returns `[]`. -/
@[simp, grind =]
lemma greedyTokenSelect_nil (ℓ : ι → ℝ) (B : ℝ) :
    greedyTokenSelect ([] : List ι) ℓ B = [] :=
  rfl

private lemma greedyTokenSelectAux_sublist (ℓ : ι → ℝ) (B : ℝ) :
    ∀ (order : List ι) (used : ℝ), (greedyTokenSelectAux ℓ B order used).Sublist order
  | [], _ => List.Sublist.slnil
  | i :: rest, used => by
    rw [greedyTokenSelectAux]
    split_ifs
    · exact List.Sublist.cons_cons i (greedyTokenSelectAux_sublist ℓ B rest (used + ℓ i))
    · exact List.Sublist.cons i (greedyTokenSelectAux_sublist ℓ B rest used)

/-- The greedily selected list `greedyTokenSelect order ℓ B` is a sublist of `order`. -/
theorem greedyTokenSelect_sublist (order : List ι) (ℓ : ι → ℝ) (B : ℝ) :
    (greedyTokenSelect order ℓ B).Sublist order :=
  greedyTokenSelectAux_sublist ℓ B order 0

/-- Every example selected by `greedyTokenSelect` belongs to `order`. -/
theorem mem_greedyTokenSelect {order : List ι} {ℓ : ι → ℝ} {B : ℝ} {i : ι}
    (hi : i ∈ greedyTokenSelect order ℓ B) :
    i ∈ order :=
  (greedyTokenSelect_sublist order ℓ B).mem hi

/-- If the ranked input list `order` has no duplicates (`order.Nodup`), then the greedily selected
list has no duplicates. -/
theorem greedyTokenSelect_nodup {order : List ι} (h : order.Nodup) (ℓ : ι → ℝ) (B : ℝ) :
    (greedyTokenSelect order ℓ B).Nodup :=
  h.sublist (greedyTokenSelect_sublist order ℓ B)

/-- If every candidate in `order` belongs to the dataset `s : Finset ι`, then the selected subset
`greedyTokenSelectFinset order ℓ B` is a subset of `s` ($\mathcal{S} \subseteq \mathcal{D}$). -/
theorem greedyTokenSelectFinset_subset [DecidableEq ι] {s : Finset ι} {order : List ι}
    (h : ∀ i ∈ order, i ∈ s) (ℓ : ι → ℝ) (B : ℝ) :
    greedyTokenSelectFinset order ℓ B ⊆ s := by
  intro i hi
  rw [greedyTokenSelectFinset_def, List.mem_toFinset] at hi
  exact h i (mem_greedyTokenSelect hi)

private lemma used_add_sum_greedyTokenSelectAux_le (ℓ : ι → ℝ) (B : ℝ) :
    ∀ (order : List ι) {used : ℝ}, used ≤ B →
      used + ((greedyTokenSelectAux ℓ B order used).map ℓ).sum ≤ B
  | [], used, hused => by simpa [greedyTokenSelectAux] using hused
  | i :: rest, used, hused => by
    rw [greedyTokenSelectAux]
    split_ifs with hfit
    · simp only [List.map_cons, List.sum_cons, ← add_assoc]
      exact used_add_sum_greedyTokenSelectAux_le ℓ B rest hfit
    · exact used_add_sum_greedyTokenSelectAux_le ℓ B rest hused

/-- Token-budget feasibility for `greedyTokenSelect`: for any nonnegative budget
`0 ≤ B`, the total token cost of the selected list is at most `B`. -/
theorem sum_greedyTokenSelect_le_budget (order : List ι) (ℓ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ((greedyTokenSelect order ℓ B).map ℓ).sum ≤ B := by
  simpa only [greedyTokenSelect_def, zero_add] using
    used_add_sum_greedyTokenSelectAux_le ℓ B order hB

/-- Token-budget feasibility postcondition for `greedyTokenSelectFinset`: for any
duplicate-free candidate ordering `order.Nodup` and nonnegative token budget `0 ≤ B`, the selected
subset $\mathcal{S}$ satisfies $\sum_{i \in \mathcal{S}} \ell_i \le B$. -/
theorem sum_greedyTokenSelectFinset_le_budget [DecidableEq ι] {order : List ι}
    (hnodup : order.Nodup) (ℓ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∑ i ∈ greedyTokenSelectFinset order ℓ B, ℓ i ≤ B := by
  rw [greedyTokenSelectFinset_def, List.sum_toFinset ℓ (greedyTokenSelect_nodup hnodup ℓ B)]
  exact sum_greedyTokenSelect_le_budget order ℓ hB

/-- If the top-ranked candidate `i` at the head of `i :: rest` satisfies `ℓ i ≤ B`, then `i` is
selected by `greedyTokenSelect`. -/
theorem head_mem_greedyTokenSelect (i : ι) (rest : List ι) (ℓ : ι → ℝ) {B : ℝ} (hi : ℓ i ≤ B) :
    i ∈ greedyTokenSelect (i :: rest) ℓ B := by
  rw [greedyTokenSelect_def, greedyTokenSelectAux]
  have h0 : 0 + ℓ i ≤ B := by linarith
  simp only [h0, ↓reduceIte, List.mem_cons, true_or]

end GreedyAlgorithm

end Papers.arxiv_2510_02456
