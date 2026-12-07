module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12931.Foundations
public import Papers.arxiv_2507_12931.Method1
public import Papers.arxiv_2507_12931.Method1Analysis

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Method 2: Reusing Zero-Reward Samples

This module formalizes Section 3.2 ("Method 2: Reusing Zero-Reward Samples") of Hongze Tan and
Yuchen Li, *"Improving DAPO from a Mixed-Policy Perspective"* (`arXiv:2507.12931v3`,
`main.tex`, lines 140–176), under standard Lean axioms. Cross-section convergence bridges and the
joint intended-domain non-vacuity witness are formalized in `Convergence.lean`.

## Main declarations

* **Clipping bridge**: `Papers.arxiv_2507_12931.ppoClipInterval_eq_clipInterval`,
  `Papers.arxiv_2507_12931.ppoClipSurrogate_eq_min_clipInterval`.
* **Threefold sampling pool $V \cup W$ and shared-baseline advantages**:
  `Papers.arxiv_2507_12931.combinedPoolReward`, `Papers.arxiv_2507_12931.combinedPoolMean`,
  `Papers.arxiv_2507_12931.combinedPoolVariance`, `Papers.arxiv_2507_12931.combinedPoolStd`,
  `Papers.arxiv_2507_12931.method2OffPolicyAdvantage`,
  `Papers.arxiv_2507_12931.method2ZeroRewardAdvantage`,
  `Papers.arxiv_2507_12931.combinedPoolMean_of_zero_reward`,
  `Papers.arxiv_2507_12931.combinedPoolMean_of_zero_reward_eq_mul_batchMean`,
  `Papers.arxiv_2507_12931.method2ZeroRewardAdvantage_of_zero_reward`,
  `Papers.arxiv_2507_12931.method2ZeroRewardAdvantage_eq_of_zero_reward`,
  `Papers.arxiv_2507_12931.method2ZeroRewardAdvantage_neg_of_zero_reward`,
  `Papers.arxiv_2507_12931.sum_method2Advantages_eq_zero`,
  `Papers.arxiv_2507_12931.sum_sq_method2Advantages_eq_card`.
* **Method 2 objectives and token-weight decomposition**:
  `Papers.arxiv_2507_12931.method2OffPolicyComponent`,
  `Papers.arxiv_2507_12931.method2ZeroRewardComponent`,
  `Papers.arxiv_2507_12931.mixedPoolObjective`, `Papers.arxiv_2507_12931.mixedObjective2`,
  `Papers.arxiv_2507_12931.offPolicyTokenWeight`,
  `Papers.arxiv_2507_12931.zeroRewardTokenWeight`,
  `Papers.arxiv_2507_12931.tokenWeights_add_eq_one`,
  `Papers.arxiv_2507_12931.mixedPoolObjective_eq_weighted_sum`,
  `Papers.arxiv_2507_12931.fderiv_mixedPoolObjective_eq_weighted_sum`,
  `Papers.arxiv_2507_12931.gradient_mixedPoolObjective_eq_weighted_sum`,
  `Papers.arxiv_2507_12931.fderiv_mixedObjective2`,
  `Papers.arxiv_2507_12931.gradient_mixedObjective2`,
  `Papers.arxiv_2507_12931.mixedObjective2_grad_eq_zero_iff_of_pos_scaling`,
  `Papers.arxiv_2507_12931.mixedObjective2_grad_eq_zero_iff_of_inner_nonneg`,
  `Papers.arxiv_2507_12931.counterexample_mixedObjective2_stationarity_iff`.

## Source correspondence

* Section 3.2, Eqs. (6)–(7) (`main.tex` lines 144–158): `combinedPoolReward`, `combinedPoolMean`,
  `combinedPoolVariance`, `combinedPoolStd`, `method2OffPolicyAdvantage`,
  `method2ZeroRewardAdvantage`, `combinedPoolMean_of_zero_reward`,
  `method2ZeroRewardAdvantage_of_zero_reward`, `method2ZeroRewardAdvantage_neg_of_zero_reward`,
  `sum_method2Advantages_eq_zero`, `sum_sq_method2Advantages_eq_card`.
* Section 3.2, Eqs. (8)–(10) (`main.tex` lines 159–176): `method2OffPolicyComponent`,
  `method2ZeroRewardComponent`, `mixedPoolObjective`, `mixedObjective2`, `offPolicyTokenWeight`,
  `zeroRewardTokenWeight`, `tokenWeights_add_eq_one`, `mixedPoolObjective_eq_weighted_sum`,
  `fderiv_mixedPoolObjective_eq_weighted_sum`, `gradient_mixedPoolObjective_eq_weighted_sum`,
  `fderiv_mixedObjective2`, `gradient_mixedObjective2`,
  `mixedObjective2_grad_eq_zero_iff_of_pos_scaling`,
  `mixedObjective2_grad_eq_zero_iff_of_inner_nonneg`,
  `counterexample_mixedObjective2_stationarity_iff`.

## Formalization Notes

* In Section 3.2 (`main.tex` lines 169–176), Eq. (10) writes
  $\nabla_\theta J_{\mathrm{mix}}(\theta) = l_1 \cdot \nabla_\theta J_1(\theta) +
  l_2 \cdot \nabla_\theta J_2(\theta)$ with $l_1 + l_2 = 1$, leaving the explicit formula for
  $l_1, l_2$ implicit. Because Eq. (8) normalizes the combined sum over off-policy and zero-reward
  tokens by $T_{\mathrm{off}} + T_{\mathrm{zero}}$ where
  $T_{\mathrm{off}} = \sum_{j=1}^{N_{\mathrm{off}}} |v_j|$ and
  $T_{\mathrm{zero}} = \sum_{k=1}^{N_{\mathrm{zero}}} |w_k|$, while $J_1(\theta)$ and $J_2(\theta)$
  are normalized by $T_{\mathrm{off}}$ and $T_{\mathrm{zero}}$, the exact weights are
  $l_1 = T_{\mathrm{off}} / (T_{\mathrm{off}} + T_{\mathrm{zero}})$ and
  $l_2 = T_{\mathrm{zero}} / (T_{\mathrm{off}} + T_{\mathrm{zero}})$
  (`offPolicyTokenWeight`, `zeroRewardTokenWeight`, `tokenWeights_add_eq_one`,
  `mixedPoolObjective_eq_weighted_sum`).
* As in Section 3.1.1, line 175 states that the gradients of $J_{\mathrm{on}}, J_1, J_2$ are
  structurally similar up to positive scaling factors so that optimizing $J_{\mathrm{Mix\_2}}$
  drives all three component gradients to zero. This holds whenever $g_1 = \kappa_1 g_{\mathrm{on}}$
  and $g_2 = \kappa_2 g_{\mathrm{on}}$ with $\kappa_1, \kappa_2 > 0$
  (`mixedObjective2_grad_eq_zero_iff_of_pos_scaling`) or under non-negative pairwise inner products
  (`mixedObjective2_grad_eq_zero_iff_of_inner_nonneg`). Without positive alignment across the three
  batches, the three component gradients can be simultaneously non-zero while canceling in
  $\nabla_\theta J_{\mathrm{Mix\_2}}$ (`counterexample_mixedObjective2_stationarity_iff`).
-/

@[expose] public section

open InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_12931

/-! ### 1. Clipping Bridge between `Foundations` and `Method1` -/

/-- The PPO trust-region interval clipping function `ppoClipInterval ε r` coincides with
`clipInterval (1 - ε) (1 + ε) r`. -/
theorem ppoClipInterval_eq_clipInterval (ε r : ℝ) :
    ppoClipInterval ε r = clipInterval (1 - ε) (1 + ε) r := rfl

/-- The PPO/DAPO clipped surrogate objective expressed in terms of `clipInterval`. -/
theorem ppoClipSurrogate_eq_min_clipInterval (r A ε : ℝ) :
    ppoClipSurrogate r A ε = min (r * A) (clipInterval (1 - ε) (1 + ε) r * A) := rfl

/-! ### 2. Threefold Sampling Pool $V \cup W$ and Shared-Baseline Advantage Normalization -/

/-- Combined reward function on $\iota_{\mathrm{off}} \oplus \iota_{\mathrm{zero}}$ representing
the pooled off-policy batch $V = \{v_j\}_{j=1}^{N_{\mathrm{off}}}$ and zero-reward batch
$W = \{w_k\}_{k=1}^{N_{\mathrm{zero}}}$. -/
def combinedPoolReward {ι_off ι_zero : Type*} (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    ι_off ⊕ ι_zero → ℝ := Sum.elim R_off R_zero

/-- Definitional unfolding of `combinedPoolReward`. -/
theorem combinedPoolReward_def {ι_off ι_zero : Type*} (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolReward R_off R_zero = Sum.elim R_off R_zero := rfl

/-- Evaluating `combinedPoolReward` on an off-policy sample `Sum.inl j` returns `R_off j`. -/
@[simp, grind =]
theorem combinedPoolReward_inl {ι_off ι_zero : Type*}
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (j : ι_off) :
    combinedPoolReward R_off R_zero (Sum.inl j) = R_off j := rfl

/-- Evaluating `combinedPoolReward` on a zero-reward sample `Sum.inr k` returns `R_zero k`. -/
@[simp, grind =]
theorem combinedPoolReward_inr {ι_off ι_zero : Type*}
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (k : ι_zero) :
    combinedPoolReward R_off R_zero (Sum.inr k) = R_zero k := rfl

/-- Empirical mean $\mathrm{mean}(\{R(v)\}_{v \in V \cup W})$ of the combined off-policy and
zero-reward pool $\iota_{\mathrm{off}} \oplus \iota_{\mathrm{zero}}$. -/
noncomputable def combinedPoolMean {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) : ℝ :=
  batchMean (combinedPoolReward R_off R_zero)

/-- Definitional unfolding of `combinedPoolMean`. -/
theorem combinedPoolMean_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolMean R_off R_zero = batchMean (combinedPoolReward R_off R_zero) := rfl

/-- Explicit expansion of `combinedPoolMean` in terms of the sums over $\iota_{\mathrm{off}}$ and
$\iota_{\mathrm{zero}}$. -/
theorem combinedPoolMean_eq {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolMean R_off R_zero =
      ((Fintype.card ι_off : ℝ) + (Fintype.card ι_zero : ℝ))⁻¹ *
        ((∑ j : ι_off, R_off j) + ∑ k : ι_zero, R_zero k) := by
  rw [combinedPoolMean_def, batchMean_def]
  simp [combinedPoolReward, Fintype.card_sum, Nat.cast_add]

/-- Empirical variance of the combined pool $\iota_{\mathrm{off}} \oplus \iota_{\mathrm{zero}}$. -/
noncomputable def combinedPoolVariance {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) : ℝ :=
  batchVariance (combinedPoolReward R_off R_zero)

/-- Definitional unfolding of `combinedPoolVariance`. -/
theorem combinedPoolVariance_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolVariance R_off R_zero = batchVariance (combinedPoolReward R_off R_zero) := rfl

/-- Non-negativity of `combinedPoolVariance`. -/
theorem combinedPoolVariance_nonneg {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) : 0 ≤ combinedPoolVariance R_off R_zero :=
  batchVariance_nonneg (combinedPoolReward R_off R_zero)

/-- Empirical standard deviation $\mathrm{std}(\{R(v)\}_{v \in V \cup W})$ of the combined
off-policy and zero-reward pool $\iota_{\mathrm{off}} \oplus \iota_{\mathrm{zero}}$. -/
noncomputable def combinedPoolStd {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) : ℝ :=
  batchStd (combinedPoolReward R_off R_zero)

/-- Definitional unfolding of `combinedPoolStd`. -/
theorem combinedPoolStd_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolStd R_off R_zero = batchStd (combinedPoolReward R_off R_zero) := rfl

/-- Non-negativity of `combinedPoolStd`. -/
theorem combinedPoolStd_nonneg {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) : 0 ≤ combinedPoolStd R_off R_zero :=
  batchStd_nonneg (combinedPoolReward R_off R_zero)

/-- The square of `combinedPoolStd` equals `combinedPoolVariance`. -/
@[simp, grind =]
theorem sq_combinedPoolStd {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    combinedPoolStd R_off R_zero ^ 2 = combinedPoolVariance R_off R_zero :=
  sq_batchStd (combinedPoolReward R_off R_zero)

/-- Shared-baseline normalized off-policy sequence advantage
$\hat{B}_{j,t} = \hat{B}_j = \frac{R(v_j) - \mathrm{mean}(V \cup W)}{\mathrm{std}(V \cup W)}$
for an off-policy sample $j \in \iota_{\mathrm{off}}$. -/
noncomputable def method2OffPolicyAdvantage {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (j : ι_off) : ℝ :=
  normalizedAdvantage (combinedPoolReward R_off R_zero) (Sum.inl j)

/-- Definitional unfolding of `method2OffPolicyAdvantage`. -/
theorem method2OffPolicyAdvantage_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (j : ι_off) :
    method2OffPolicyAdvantage R_off R_zero j =
      normalizedAdvantage (combinedPoolReward R_off R_zero) (Sum.inl j) := rfl

/-- Explicit quotient formula for `method2OffPolicyAdvantage` in terms of `combinedPoolMean` and
`combinedPoolStd`. -/
theorem method2OffPolicyAdvantage_eq {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (j : ι_off) :
    method2OffPolicyAdvantage R_off R_zero j =
      (R_off j - combinedPoolMean R_off R_zero) / combinedPoolStd R_off R_zero := rfl

/-- Shared-baseline normalized zero-reward sequence advantage
$\hat{C}_{k,t} = \hat{C}_k = \frac{R(w_k) - \mathrm{mean}(V \cup W)}{\mathrm{std}(V \cup W)}$
for a zero-reward sample $k \in \iota_{\mathrm{zero}}$. -/
noncomputable def method2ZeroRewardAdvantage {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (k : ι_zero) : ℝ :=
  normalizedAdvantage (combinedPoolReward R_off R_zero) (Sum.inr k)

/-- Definitional unfolding of `method2ZeroRewardAdvantage`. -/
theorem method2ZeroRewardAdvantage_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (k : ι_zero) :
    method2ZeroRewardAdvantage R_off R_zero k =
      normalizedAdvantage (combinedPoolReward R_off R_zero) (Sum.inr k) := rfl

/-- Explicit quotient formula for `method2ZeroRewardAdvantage` in terms of `combinedPoolMean` and
`combinedPoolStd`. -/
theorem method2ZeroRewardAdvantage_eq {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (k : ι_zero) :
    method2ZeroRewardAdvantage R_off R_zero k =
      (R_zero k - combinedPoolMean R_off R_zero) / combinedPoolStd R_off R_zero := rfl

/-- When all samples in $W$ have zero reward ($R_{\mathrm{zero}}(k) = 0$ for all $k$), the
combined pool mean simplifies to $\frac{1}{N_{\mathrm{off}} + N_{\mathrm{zero}}}
\sum_{j} R_{\mathrm{off}}(j)$. -/
theorem combinedPoolMean_of_zero_reward {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) {R_zero : ι_zero → ℝ} (hzero : ∀ k : ι_zero, R_zero k = 0) :
    combinedPoolMean R_off R_zero =
      ((Fintype.card ι_off : ℝ) + (Fintype.card ι_zero : ℝ))⁻¹ * ∑ j : ι_off, R_off j := by
  rw [combinedPoolMean_eq, Finset.sum_eq_zero fun k _ ↦ hzero k, add_zero]

/-- When all samples in $W$ have zero reward, the combined pool mean equals the sample-count ratio
$\frac{N_{\mathrm{off}}}{N_{\mathrm{off}} + N_{\mathrm{zero}}}$ times
$\mathrm{mean}(R_{\mathrm{off}})$. -/
theorem combinedPoolMean_of_zero_reward_eq_mul_batchMean
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) {R_zero : ι_zero → ℝ} (hzero : ∀ k : ι_zero, R_zero k = 0) :
    combinedPoolMean R_off R_zero =
      ((Fintype.card ι_off : ℝ) / ((Fintype.card ι_off : ℝ) + (Fintype.card ι_zero : ℝ))) *
        batchMean R_off := by
  rw [combinedPoolMean_of_zero_reward R_off hzero, batchMean_def]
  by_cases hcard : Fintype.card ι_off = 0
  · have hempty : IsEmpty ι_off := Fintype.card_eq_zero_iff.mp hcard; simp
  · have hne : (Fintype.card ι_off : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    rw [div_eq_mul_inv, mul_comm (Fintype.card ι_off : ℝ) _, mul_assoc,
      ← mul_assoc (Fintype.card ι_off : ℝ), mul_inv_cancel₀ hne, one_mul]

/-- For a zero-reward trajectory $R_{\mathrm{zero}}(k) = 0$, the shared-baseline normalized
advantage simplifies to $\hat{C}_k = -\frac{\mathrm{mean}(V \cup W)}{\mathrm{std}(V \cup W)}$. -/
theorem method2ZeroRewardAdvantage_of_zero_reward
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) {R_zero : ι_zero → ℝ} {k : ι_zero} (hk : R_zero k = 0) :
    method2ZeroRewardAdvantage R_off R_zero k =
      -combinedPoolMean R_off R_zero / combinedPoolStd R_off R_zero := by
  rw [method2ZeroRewardAdvantage_eq, hk, zero_sub]

/-- When all samples in $W$ have zero reward, every sample $k \in \iota_{\mathrm{zero}}$ receives
the exact same baseline-shifted advantage $\hat{C}_{k_1} = \hat{C}_{k_2}$. -/
theorem method2ZeroRewardAdvantage_eq_of_zero_reward
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) {R_zero : ι_zero → ℝ} (hzero : ∀ k : ι_zero, R_zero k = 0)
    (k₁ k₂ : ι_zero) :
    method2ZeroRewardAdvantage R_off R_zero k₁ = method2ZeroRewardAdvantage R_off R_zero k₂ := by
  rw [method2ZeroRewardAdvantage_of_zero_reward R_off (hzero k₁),
    method2ZeroRewardAdvantage_of_zero_reward R_off (hzero k₂)]

/-- When all samples in $W$ have zero reward, $\sum_{j} R_{\mathrm{off}}(j) > 0$, and the combined
pool standard deviation is strictly positive, every zero-reward sample has strictly negative
normalized advantage $\hat{C}_k < 0$. -/
theorem method2ZeroRewardAdvantage_neg_of_zero_reward
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    {R_off : ι_off → ℝ} {R_zero : ι_zero → ℝ} (hzero : ∀ k : ι_zero, R_zero k = 0)
    (hsum : 0 < ∑ j : ι_off, R_off j) (hstd : 0 < combinedPoolStd R_off R_zero) (k : ι_zero) :
    method2ZeroRewardAdvantage R_off R_zero k < 0 := by
  rw [method2ZeroRewardAdvantage_of_zero_reward R_off (hzero k)]
  have hcard_off_pos : 0 < Fintype.card ι_off := by
    by_contra hle
    have hempty : IsEmpty ι_off := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp (not_lt.mp hle))
    simp at hsum
  have hcard_pos : 0 < (Fintype.card ι_off : ℝ) + (Fintype.card ι_zero : ℝ) := by
    have : 0 < (Fintype.card ι_off : ℝ) := Nat.cast_pos.mpr hcard_off_pos; positivity
  have hmean_pos : 0 < combinedPoolMean R_off R_zero := by
    rw [combinedPoolMean_of_zero_reward R_off hzero]; positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hmean_pos) hstd

/-- Across a combined pool $\iota_{\mathrm{off}} \oplus \iota_{\mathrm{zero}}$, the sum
of all shared-baseline advantages vanishes: $\sum_{j} \hat{B}_j + \sum_{k} \hat{C}_k = 0$. -/
theorem sum_method2Advantages_eq_zero
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) :
    (∑ j : ι_off, method2OffPolicyAdvantage R_off R_zero j) +
      (∑ k : ι_zero, method2ZeroRewardAdvantage R_off R_zero k) = 0 := by
  simpa [Fintype.sum_sum_type, method2OffPolicyAdvantage, method2ZeroRewardAdvantage] using
    sum_normalizedAdvantage_eq_zero (combinedPoolReward R_off R_zero)

/-- When the combined pool standard deviation is strictly positive, the sum of squares of the
off-policy and zero-reward advantages equals $N_{\mathrm{off}} + N_{\mathrm{zero}}$. -/
theorem sum_sq_method2Advantages_eq_card
    {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ) (hstd : 0 < combinedPoolStd R_off R_zero) :
    (∑ j : ι_off, method2OffPolicyAdvantage R_off R_zero j ^ 2) +
      (∑ k : ι_zero, method2ZeroRewardAdvantage R_off R_zero k ^ 2) =
      (Fintype.card ι_off : ℝ) + (Fintype.card ι_zero : ℝ) := by
  simpa [Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add,
    method2OffPolicyAdvantage, method2ZeroRewardAdvantage] using
    sum_sq_normalizedAdvantage_eq_card (combinedPoolReward R_off R_zero) hstd

/-! ### 3. Method 2 Component Objectives $J_1, J_2$, Mixed-Pool Objective $J_{\mathrm{mix}}$,
and Final Objective $J_{\mathrm{Mix\_2}}$ -/

/-- The token-normalized Method 2 off-policy component objective
$J_1(\theta) = \frac{1}{\sum_{j=1}^{N_{\mathrm{off}}} |v_j|} \sum_{j,t}
f_\gamma(\hat{r}_{j,t}(\theta, \phi)) \cdot \hat{B}_j$, where $\hat{B}_j$ is normalized over
$V \cup W$. -/
noncomputable def method2OffPolicyComponent {Θ ι_off ι_zero : Type*}
    [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (φ : Θ) (γ : ℝ) (θ : Θ) : ℝ :=
  (totalTokenCount len_off : ℝ)⁻¹ *
    ∑ j : ι_off, ∑ t ∈ Finset.range (len_off j),
      shapingFun γ (tokenImportanceRatio π_off π_guide_off θ φ j t) *
        method2OffPolicyAdvantage R_off R_zero j

/-- Definitional unfolding of `method2OffPolicyComponent`. -/
theorem method2OffPolicyComponent_def {Θ ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (φ : Θ) (γ : ℝ) (θ : Θ) :
    method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ θ =
      (totalTokenCount len_off : ℝ)⁻¹ *
        ∑ j : ι_off, ∑ t ∈ Finset.range (len_off j),
          shapingFun γ (tokenImportanceRatio π_off π_guide_off θ φ j t) *
            method2OffPolicyAdvantage R_off R_zero j := rfl

/-- The token-normalized Method 2 zero-reward component objective
$J_2(\theta) = \frac{1}{\sum_{k=1}^{N_{\mathrm{zero}}} |w_k|} \sum_{k,t}
\mathrm{CLIP}(r^{(2)}_{k,t}(\theta), \hat{C}_k, \epsilon)$ guided by $\pi_\phi$. -/
noncomputable def method2ZeroRewardComponent {Θ ι_off ι_zero : Type*}
    [Fintype ι_off] [Fintype ι_zero]
    (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ) (φ : Θ) (ε : ℝ) (θ : Θ) : ℝ :=
  (totalTokenCount len_zero : ℝ)⁻¹ *
    ∑ k : ι_zero, ∑ t ∈ Finset.range (len_zero k),
      ppoClipSurrogate (tokenImportanceRatio π_zero π_guide_zero θ φ k t)
        (method2ZeroRewardAdvantage R_off R_zero k) ε

/-- Definitional unfolding of `method2ZeroRewardComponent`. -/
theorem method2ZeroRewardComponent_def {Θ ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ) (φ : Θ) (ε : ℝ) (θ : Θ) :
    method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε θ =
      (totalTokenCount len_zero : ℝ)⁻¹ *
        ∑ k : ι_zero, ∑ t ∈ Finset.range (len_zero k),
          ppoClipSurrogate (tokenImportanceRatio π_zero π_guide_zero θ φ k t)
            (method2ZeroRewardAdvantage R_off R_zero k) ε := rfl

/-- The Method 2 combined-pool objective
$J_{\mathrm{mix}}(\theta) = \frac{1}{\sum_{j=1}^{N_{\mathrm{off}}} |v_j| +
\sum_{k=1}^{N_{\mathrm{zero}}} |w_k|}
\left(\sum_{j,t} f_\gamma(\hat{r}_{j,t}(\theta, \phi)) \cdot \hat{B}_j +
\sum_{k,t} \mathrm{CLIP}(r^{(2)}_{k,t}(\theta), \hat{C}_k, \epsilon)\right)$. -/
noncomputable def mixedPoolObjective {Θ ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ)
    (φ : Θ) (γ ε : ℝ) (θ : Θ) : ℝ :=
  ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ)⁻¹ *
    ((∑ j : ι_off, ∑ t ∈ Finset.range (len_off j),
        shapingFun γ (tokenImportanceRatio π_off π_guide_off θ φ j t) *
          method2OffPolicyAdvantage R_off R_zero j) +
     (∑ k : ι_zero, ∑ t ∈ Finset.range (len_zero k),
        ppoClipSurrogate (tokenImportanceRatio π_zero π_guide_zero θ φ k t)
          (method2ZeroRewardAdvantage R_off R_zero k) ε))

/-- Definitional unfolding of `mixedPoolObjective`. -/
theorem mixedPoolObjective_def {Θ ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ)
    (φ : Θ) (γ ε : ℝ) (θ : Θ) :
    mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε θ =
      ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ)⁻¹ *
        ((∑ j : ι_off, ∑ t ∈ Finset.range (len_off j),
            shapingFun γ (tokenImportanceRatio π_off π_guide_off θ φ j t) *
              method2OffPolicyAdvantage R_off R_zero j) +
         (∑ k : ι_zero, ∑ t ∈ Finset.range (len_zero k),
            ppoClipSurrogate (tokenImportanceRatio π_zero π_guide_zero θ φ k t)
              (method2ZeroRewardAdvantage R_off R_zero k) ε)) := rfl

/-- The Method 2 composite objective
$J_{\mathrm{Mix\_2}}(\theta) = \frac{1}{2} J_{\mathrm{on}}(\theta) +
\frac{1}{2} J_{\mathrm{mix}}(\theta)$. -/
noncomputable def mixedObjective2 {Θ ι_on ι_off ι_zero : Type*}
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : Θ → ι_on → ℕ → ℝ) (θ_old : Θ)
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ)
    (φ : Θ) (γ ε : ℝ) (θ : Θ) : ℝ :=
  (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
    (1 / 2 : ℝ) * mixedPoolObjective len_off len_zero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε θ

/-- Definitional unfolding of `mixedObjective2`. -/
theorem mixedObjective2_def {Θ ι_on ι_off ι_zero : Type*}
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : Θ → ι_on → ℕ → ℝ) (θ_old : Θ)
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ)
    (φ : Θ) (γ ε : ℝ) (θ : Θ) :
    mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε θ =
      (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε θ := rfl

/-! ### 4. Convex Token-Weight Decomposition and Gradient Stationarity -/

/-- Relative token-count weight
$l_1 = \frac{\sum_{j=1}^{N_{\mathrm{off}}} |v_j|}{\sum_{j=1}^{N_{\mathrm{off}}} |v_j| +
\sum_{k=1}^{N_{\mathrm{zero}}} |w_k|}$ of the off-policy component $J_1(\theta)$ in
$J_{\mathrm{mix}}(\theta)$. -/
noncomputable def offPolicyTokenWeight {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) : ℝ :=
  (totalTokenCount len_off : ℝ) / ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ)

/-- Definitional unfolding of `offPolicyTokenWeight`. -/
theorem offPolicyTokenWeight_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    offPolicyTokenWeight len_off len_zero =
      (totalTokenCount len_off : ℝ) /
        ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ) := rfl

/-- Relative token-count weight
$l_2 = \frac{\sum_{k=1}^{N_{\mathrm{zero}}} |w_k|}{\sum_{j=1}^{N_{\mathrm{off}}} |v_j| +
\sum_{k=1}^{N_{\mathrm{zero}}} |w_k|}$ of the zero-reward component $J_2(\theta)$ in
$J_{\mathrm{mix}}(\theta)$. -/
noncomputable def zeroRewardTokenWeight {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) : ℝ :=
  (totalTokenCount len_zero : ℝ) / ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ)

/-- Definitional unfolding of `zeroRewardTokenWeight`. -/
theorem zeroRewardTokenWeight_def {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    zeroRewardTokenWeight len_off len_zero =
      (totalTokenCount len_zero : ℝ) /
        ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ) := rfl

/-- The off-policy token weight $l_1$ is always non-negative. -/
theorem offPolicyTokenWeight_nonneg {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    0 ≤ offPolicyTokenWeight len_off len_zero := by unfold offPolicyTokenWeight; positivity

/-- The zero-reward token weight $l_2$ is always non-negative. -/
theorem zeroRewardTokenWeight_nonneg {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    0 ≤ zeroRewardTokenWeight len_off len_zero := by unfold zeroRewardTokenWeight; positivity

/-- When $0 < \sum_j |v_j|$, the off-policy token weight $l_1$ is strictly positive. -/
theorem offPolicyTokenWeight_pos {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    {len_off : ι_off → ℕ} (len_zero : ι_zero → ℕ) (hoff : 0 < totalTokenCount len_off) :
    0 < offPolicyTokenWeight len_off len_zero :=
  div_pos (Nat.cast_pos.mpr hoff) (Nat.cast_pos.mpr (Nat.add_pos_left hoff _))

/-- When $0 < \sum_k |w_k|$, the zero-reward token weight $l_2$ is strictly positive. -/
theorem zeroRewardTokenWeight_pos {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) {len_zero : ι_zero → ℕ} (hzero : 0 < totalTokenCount len_zero) :
    0 < zeroRewardTokenWeight len_off len_zero :=
  div_pos (Nat.cast_pos.mpr hzero) (Nat.cast_pos.mpr (Nat.add_pos_right _ hzero))

/-- When the combined pool contains at least one token, $l_1 + l_2 = 1$. -/
theorem tokenWeights_add_eq_one {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hpos : 0 < totalTokenCount len_off + totalTokenCount len_zero) :
    offPolicyTokenWeight len_off len_zero + zeroRewardTokenWeight len_off len_zero = 1 := by
  unfold offPolicyTokenWeight zeroRewardTokenWeight
  have hne : ((totalTokenCount len_off + totalTokenCount len_zero : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  rw [← add_div, ← Nat.cast_add, div_self hne]

/-- The off-policy token weight satisfies $l_1 \le 1$. -/
theorem offPolicyTokenWeight_le_one {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    offPolicyTokenWeight len_off len_zero ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_add_right _ _)) (Nat.cast_nonneg _)

/-- The zero-reward token weight satisfies $l_2 \le 1$. -/
theorem zeroRewardTokenWeight_le_one {ι_off ι_zero : Type*} [Fintype ι_off] [Fintype ι_zero]
    (len_off : ι_off → ℕ) (len_zero : ι_zero → ℕ) :
    zeroRewardTokenWeight len_off len_zero ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_add_left _ _)) (Nat.cast_nonneg _)

/-- Convex decomposition $J_{\mathrm{mix}}(\theta) = l_1 J_1(\theta) + l_2 J_2(\theta)$ when both
off-policy and zero-reward batches have positive total token counts. -/
theorem mixedPoolObjective_eq_weighted_sum {Θ ι_off ι_zero : Type*}
    [Fintype ι_off] [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : Θ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : Θ → ι_zero → ℕ → ℝ)
    (φ : Θ) (γ ε : ℝ) (θ : Θ) :
    mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε θ =
      offPolicyTokenWeight len_off len_zero *
        method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ θ +
      zeroRewardTokenWeight len_off len_zero *
        method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε θ := by
  have hcancel : ∀ {a c s : ℝ}, a ≠ 0 → (a / c) * (a⁻¹ * s) = c⁻¹ * s := fun {a c s} ha ↦ by
    rw [div_eq_mul_inv, mul_comm a c⁻¹, mul_assoc, ← mul_assoc a, mul_inv_cancel₀ ha, one_mul]
  unfold mixedPoolObjective offPolicyTokenWeight zeroRewardTokenWeight
    method2OffPolicyComponent method2ZeroRewardComponent
  rw [mul_add, hcancel (Nat.cast_ne_zero.mpr hoff.ne'), hcancel (Nat.cast_ne_zero.mpr hzero.ne')]

/-- `HasFDerivAt` convex decomposition for $J_{\mathrm{mix}}(\theta) = l_1 J_1(\theta) +
l_2 J_2(\theta)$. -/
theorem hasFDerivAt_mixedPoolObjective_eq_weighted_sum
    {E ι_off ι_zero : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι_off] [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ : E} {J₁' J₂' : E →L[ℝ] ℝ}
    (hJ₁ : HasFDerivAt
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) J₁' θ)
    (hJ₂ : HasFDerivAt
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) J₂' θ) :
    HasFDerivAt
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε)
      (offPolicyTokenWeight len_off len_zero • J₁' +
        zeroRewardTokenWeight len_off len_zero • J₂') θ := by
  rw [funext fun x ↦ mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε x]
  exact (hJ₁.const_smul (offPolicyTokenWeight len_off len_zero)).add
    (hJ₂.const_smul (zeroRewardTokenWeight len_off len_zero))

/-- Weighted-sum Fréchet derivative decomposition
$D_\theta J_{\mathrm{mix}}(\theta) = l_1 D_\theta J_1(\theta) + l_2 D_\theta J_2(\theta)$. -/
theorem fderiv_mixedPoolObjective_eq_weighted_sum
    {E ι_off ι_zero : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι_off] [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ : E}
    (hJ₁ : DifferentiableAt ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ)
    (hJ₂ : DifferentiableAt ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) :
    fderiv ℝ
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε) θ =
      offPolicyTokenWeight len_off len_zero •
        fderiv ℝ (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ +
      zeroRewardTokenWeight len_off len_zero •
        fderiv ℝ (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ :=
  (hasFDerivAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε hJ₁.hasFDerivAt hJ₂.hasFDerivAt).fderiv

/-- `HasGradientAt` decomposition
$\nabla_\theta J_{\mathrm{mix}}(\theta) = l_1 \nabla_\theta J_1(\theta) +
l_2 \nabla_\theta J_2(\theta)$. -/
theorem hasGradientAt_mixedPoolObjective_eq_weighted_sum
    {E ι_off ι_zero : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι_off] [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ g₁ g₂ : E}
    (hJ₁ : HasGradientAt
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) g₁ θ)
    (hJ₂ : HasGradientAt
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) g₂ θ) :
    HasGradientAt
      (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε)
      (offPolicyTokenWeight len_off len_zero • g₁ +
        zeroRewardTokenWeight len_off len_zero • g₂) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact hasFDerivAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε hJ₁.hasFDerivAt hJ₂.hasFDerivAt

/-- Hilbert-space gradient identity
$\nabla_\theta J_{\mathrm{mix}}(\theta) = l_1 \nabla_\theta J_1(\theta) +
l_2 \nabla_\theta J_2(\theta)$ when both components are differentiable at $\theta$. -/
theorem gradient_mixedPoolObjective_eq_weighted_sum
    {E ι_off ι_zero : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι_off] [Fintype ι_zero] {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ : E}
    (hJ₁ : DifferentiableAt ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ)
    (hJ₂ : DifferentiableAt ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) :
    ∇ (mixedPoolObjective len_off len_zero R_off R_zero
        π_off π_guide_off π_zero π_guide_zero φ γ ε) θ =
      offPolicyTokenWeight len_off len_zero •
        ∇ (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ +
      zeroRewardTokenWeight len_off len_zero •
        ∇ (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ :=
  (hasGradientAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε hJ₁.hasGradientAt hJ₂.hasGradientAt).gradient

/-- Fréchet derivative of `mixedObjective2` decomposed into the three component Fréchet
derivatives $D_\theta J_{\mathrm{on}}(\theta)$, $D_\theta J_1(\theta)$, and
$D_\theta J_2(\theta)$. -/
theorem fderiv_mixedObjective2
    {E ι_on ι_off ι_zero : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} (R_on : ι_on → ℝ) (π_on π_old : E → ι_on → ℕ → ℝ) (θ_old : E)
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ : E}
    (h_on : DifferentiableAt ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ)
    (hJ₁ : DifferentiableAt ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ)
    (hJ₂ : DifferentiableAt ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) :
    fderiv ℝ
      (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε) θ =
      (1 / 2 : ℝ) • fderiv ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ +
      (1 / 2 : ℝ) •
        (offPolicyTokenWeight len_off len_zero •
          fderiv ℝ (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ +
         zeroRewardTokenWeight len_off len_zero •
          fderiv ℝ
            (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) := by
  have h_mix := hasFDerivAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε hJ₁.hasFDerivAt hJ₂.hasFDerivAt
  exact ((h_on.hasFDerivAt.const_smul (1 / 2 : ℝ)).add (h_mix.const_smul (1 / 2 : ℝ))).fderiv

/-- Helper computing the gradient of a linear combination $l_1 J_A + l_2 J_B$. -/
private theorem gradient_linear_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {J_A J_B : E → ℝ} {l₁ l₂ : ℝ} {θ : E}
    (hA : DifferentiableAt ℝ J_A θ) (hB : DifferentiableAt ℝ J_B θ) :
    ∇ (fun x ↦ l₁ * J_A x + l₂ * J_B x) θ = l₁ • ∇ J_A θ + l₂ • ∇ J_B θ := by
  have hgrad :
      HasGradientAt (fun x ↦ l₁ * J_A x + l₂ * J_B x) (l₁ • ∇ J_A θ + l₂ • ∇ J_B θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    exact (hA.hasGradientAt.hasFDerivAt.const_smul l₁).add
      (hB.hasGradientAt.hasFDerivAt.const_smul l₂)
  exact hgrad.gradient

/-- Hilbert-space gradient of `mixedObjective2` decomposed into the three component gradients
$\nabla_\theta J_{\mathrm{on}}(\theta)$, $\nabla_\theta J_1(\theta)$, and
$\nabla_\theta J_2(\theta)$. -/
theorem gradient_mixedObjective2
    {E ι_on ι_off ι_zero : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    {len_on : ι_on → ℕ} (R_on : ι_on → ℝ) (π_on π_old : E → ι_on → ℕ → ℝ) (θ_old : E)
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : E → ι_off → ℕ → ℝ) (π_zero π_guide_zero : E → ι_zero → ℕ → ℝ)
    (φ : E) (γ ε : ℝ) {θ : E}
    (h_on : DifferentiableAt ℝ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ)
    (hJ₁ : DifferentiableAt ℝ
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ)
    (hJ₂ : DifferentiableAt ℝ
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) :
    ∇ (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε) θ =
      (1 / 2 : ℝ) • ∇ (onPolicyObjective len_on R_on π_on π_old θ_old ε) θ +
      (1 / 2 : ℝ) •
        (offPolicyTokenWeight len_off len_zero •
          ∇ (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) θ +
         zeroRewardTokenWeight len_off len_zero •
          ∇ (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) θ) := by
  have h_mix := hasGradientAt_mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
    π_off π_guide_off π_zero π_guide_zero φ γ ε hJ₁.hasGradientAt hJ₂.hasGradientAt
  change ∇ (fun x ↦ (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε x +
    (1 / 2 : ℝ) * mixedPoolObjective len_off len_zero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε x) θ = _
  rw [gradient_linear_comb h_on h_mix.differentiableAt, h_mix.gradient]

/-- Three-component positive-scaling stationarity equivalence for Method 2: when
$g_1 = \kappa_1 g_{\mathrm{on}}$ and $g_2 = \kappa_2 g_{\mathrm{on}}$ with $\kappa_1, \kappa_2 > 0$
and $l_1, l_2 \ge 0$, stationarity of the composite objective
$\frac{1}{2} g_{\mathrm{on}} + \frac{1}{2} (l_1 g_1 + l_2 g_2) = 0$ is equivalent to the
simultaneous vanishing of $g_{\mathrm{on}}$, $g_1$, and $g_2$. -/
theorem mixedObjective2_grad_eq_zero_iff_of_pos_scaling
    {V : Type*} [AddCommGroup V] [Module ℝ V] [NoZeroSMulDivisors ℝ V]
    {g_on g₁ g₂ : V} {κ₁ κ₂ l₁ l₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hscale₁ : g₁ = κ₁ • g_on) (hscale₂ : g₂ = κ₂ • g_on) :
    ((1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • (l₁ • g₁ + l₂ • g₂) = 0 ↔ g_on = 0) ∧
      (g_on = 0 ↔ g₁ = 0) ∧ (g₁ = 0 ↔ g₂ = 0) := by
  have hcoef_pos : 0 < (1 / 2 : ℝ) + (1 / 2 : ℝ) * (l₁ * κ₁ + l₂ * κ₂) := by
    have : 0 ≤ l₁ * κ₁ + l₂ * κ₂ := by positivity
    linarith
  have hg₁_iff : g_on = 0 ↔ g₁ = 0 := by
    rw [hscale₁, smul_eq_zero]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hκ₁.ne'⟩
  have hg₂_iff : g_on = 0 ↔ g₂ = 0 := by
    rw [hscale₂, smul_eq_zero]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hκ₂.ne'⟩
  refine ⟨?_, hg₁_iff, hg₁_iff.symm.trans hg₂_iff⟩
  have hcomb : (1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • (l₁ • g₁ + l₂ • g₂) =
      ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (l₁ * κ₁ + l₂ * κ₂)) • g_on := by
    rw [hscale₁, hscale₂, smul_smul, smul_smul, ← add_smul, smul_smul, ← add_smul]
  rw [hcomb, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hcoef_pos.ne', fun h ↦ Or.inr h⟩

/-- In any real inner product space, if $l_1, l_2 > 0$ and $g_{\mathrm{on}}, g_1, g_2$ have
non-negative pairwise inner products, then $\frac{1}{2} g_{\mathrm{on}} +
\frac{1}{2} (l_1 g_1 + l_2 g_2) = 0$ if and only if $g_{\mathrm{on}} = g_1 = g_2 = 0$. -/
theorem mixedObjective2_grad_eq_zero_iff_of_inner_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g_on g₁ g₂ : E} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h01 : 0 ≤ ⟪g_on, g₁⟫_ℝ) (h02 : 0 ≤ ⟪g_on, g₂⟫_ℝ) (h12 : 0 ≤ ⟪g₁, g₂⟫_ℝ) :
    (1 / 2 : ℝ) • g_on + (1 / 2 : ℝ) • (l₁ • g₁ + l₂ • g₂) = 0 ↔
      (g_on = 0 ∧ g₁ = 0 ∧ g₂ = 0) := by
  have h_inner_mix : 0 ≤ ⟪g_on, l₁ • g₁ + l₂ • g₂⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; positivity
  rw [mixedObjective1_grad_eq_zero_iff_and_of_inner_nonneg h_inner_mix]
  refine and_congr_right fun _ ↦ ⟨fun hmix ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hnorm : ‖l₁ • g₁ + l₂ • g₂‖ ^ 2 = 0 := by rw [hmix, norm_zero, sq, zero_mul]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hl₁.le,
    Real.norm_of_nonneg hl₂.le, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hnorm
  have h1 : 0 ≤ (l₁ * ‖g₁‖) ^ 2 := sq_nonneg _; have h2 : 0 ≤ (l₂ * ‖g₂‖) ^ 2 := sq_nonneg _
  have h12' : 0 ≤ 2 * (l₁ * (l₂ * ⟪g₁, g₂⟫_ℝ)) := by positivity
  have hsq1 : (l₁ * ‖g₁‖) ^ 2 = 0 := by linarith
  have hsq2 : (l₂ * ‖g₂‖) ^ 2 = 0 := by linarith
  exact ⟨norm_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hsq1)).resolve_left hl₁.ne'),
    norm_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hsq2)).resolve_left hl₂.ne')⟩

/-- Logistic probability $\sigma(a \theta) = (1 + e^{-a \theta})^{-1} \in (0, 1)$. -/
private noncomputable def logisticProb (a θ : ℝ) : ℝ :=
  (1 + Real.exp (-a * θ))⁻¹

private theorem logisticProb_zero (a : ℝ) : logisticProb a 0 = 1 / 2 := by
  simp [logisticProb]; norm_num

private theorem logisticProb_mem_Ioo (a θ : ℝ) : logisticProb a θ ∈ Set.Ioo 0 1 := by
  have hexp : 0 < Real.exp (-a * θ) := Real.exp_pos _
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private theorem one_sub_logisticProb_mem_Ioo (a θ : ℝ) :
    1 - logisticProb a θ ∈ Set.Ioo 0 1 := by
  have h := logisticProb_mem_Ioo a θ
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem hasDerivAt_logisticProb (a : ℝ) : HasDerivAt (logisticProb a) (a / 4) 0 := by
  unfold logisticProb
  have h1 : HasDerivAt (fun θ : ℝ ↦ -a * θ) (-a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
  convert (h1.exp.const_add 1).inv (by norm_num) using 1
  simp; ring

private theorem hasDerivAt_mixedObjective2
    {ι_on ι_off ι_zero : Type*} [Fintype ι_on] [Fintype ι_off] [Fintype ι_zero]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : ℝ → ι_on → ℕ → ℝ) (θ_old : ℝ)
    {len_off : ι_off → ℕ} {len_zero : ι_zero → ℕ}
    (hoff : 0 < totalTokenCount len_off) (hzero : 0 < totalTokenCount len_zero)
    (R_off : ι_off → ℝ) (R_zero : ι_zero → ℝ)
    (π_off π_guide_off : ℝ → ι_off → ℕ → ℝ) (π_zero π_guide_zero : ℝ → ι_zero → ℕ → ℝ)
    (φ γ ε θ d_on d₁ d₂ : ℝ)
    (h_on : HasDerivAt (onPolicyObjective len_on R_on π_on π_old θ_old ε) d_on θ)
    (hJ₁ : HasDerivAt
      (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) d₁ θ)
    (hJ₂ : HasDerivAt
      (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) d₂ θ) :
    HasDerivAt
      (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε)
      ((1 / 2 : ℝ) * d_on +
        (1 / 2 : ℝ) *
          (offPolicyTokenWeight len_off len_zero * d₁ +
           zeroRewardTokenWeight len_off len_zero * d₂)) θ := by
  have hmix :
      HasDerivAt
        (mixedPoolObjective len_off len_zero R_off R_zero
          π_off π_guide_off π_zero π_guide_zero φ γ ε)
        (offPolicyTokenWeight len_off len_zero * d₁ +
          zeroRewardTokenWeight len_off len_zero * d₂) θ := by
    rw [funext fun x ↦ mixedPoolObjective_eq_weighted_sum hoff hzero R_off R_zero
      π_off π_guide_off π_zero π_guide_zero φ γ ε x]
    exact (hJ₁.const_mul (offPolicyTokenWeight len_off len_zero)).add
      (hJ₂.const_mul (zeroRewardTokenWeight len_off len_zero))
  exact (h_on.const_mul (1 / 2 : ℝ)).add (hmix.const_mul (1 / 2 : ℝ))

/-- Explicit three-component batch counterexample (`ι_on = ι_off = ι_zero = Fin 2`, strictly
positive on-policy rewards $R_{\mathrm{on}} = ![2, 1]$, strictly positive off-policy rewards
$R_{\mathrm{off}} = ![3, 11]$, zero-reward batch $R_{\mathrm{zero}} = ![0, 0]$ with strictly
negative shared-baseline advantage $\hat{C}_k = -7/9 < 0$, $\gamma = 1/2 \in (0, 1)$,
$\epsilon = 1/2 \in (0, 1)$, and a single shared global logistic policy
$\pi : \mathbb{R} \to \mathrm{Fin}\; 2 \to \mathbb{R}$ with values in $(0, 1)$ summing to $1$ for
every $\theta \in \mathbb{R}$) showing that without positive proportionality or alignment across
the three sample batches, stationarity $\nabla_\theta J_{\mathrm{Mix\_2}}(0) = 0$ can hold while
all three component derivatives $\nabla_\theta J_{\mathrm{on}}(0)$, $\nabla_\theta J_1(0)$, and
$\nabla_\theta J_2(0)$ are simultaneously non-zero. -/
theorem counterexample_mixedObjective2_stationarity_iff :
    ∃ (len_on : Fin 2 → ℕ) (R_on : Fin 2 → ℝ) (π : ℝ → Fin 2 → ℝ)
      (π_on π_old : ℝ → Fin 2 → ℕ → ℝ) (θ_old : ℝ)
      (len_off len_zero : Fin 2 → ℕ) (R_off R_zero : Fin 2 → ℝ)
      (π_off π_guide_off π_zero π_guide_zero : ℝ → Fin 2 → ℕ → ℝ) (φ γ ε : ℝ),
      0 < ε ∧ ε < 1 ∧ 0 < γ ∧ γ < 1 ∧
      0 < totalTokenCount len_on ∧ 0 < totalTokenCount len_off ∧ 0 < totalTokenCount len_zero ∧
      (∀ i, 0 < R_on i) ∧ 0 < batchStd R_on ∧
      (∀ j, 0 < R_off j) ∧ 0 < batchStd R_off ∧
      (∀ k, R_zero k = 0) ∧ 0 < combinedPoolStd R_off R_zero ∧
      (∀ k, method2ZeroRewardAdvantage R_off R_zero k < 0) ∧
      (∀ θ, π θ 0 ∈ Set.Ioo 0 1 ∧ π θ 1 ∈ Set.Ioo 0 1 ∧ π θ 0 + π θ 1 = 1) ∧
      (∀ θ i t, π_on θ i t = π θ i) ∧
      π_old = π_on ∧
      (∀ θ j t, π_off θ j t = π θ j) ∧
      (∀ θ k t, π_zero θ k t = π θ 0) ∧
      (∀ θ t, π_guide_off θ 0 t ∈ Set.Ioo 0 1 ∧ π_guide_off θ 1 t ∈ Set.Ioo 0 1 ∧
        π_guide_off θ 0 t + π_guide_off θ 1 t = 1) ∧
      π_guide_off = π_guide_zero ∧
      deriv (onPolicyObjective len_on R_on π_on π_old θ_old ε) 0 ≠ 0 ∧
      deriv (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) 0 ≠ 0 ∧
      deriv (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) 0 ≠ 0 ∧
      deriv (mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε) 0 = 0 := by
  let len_on : Fin 2 → ℕ := ![1, 1]
  let len_off : Fin 2 → ℕ := ![196, 196]
  let len_zero : Fin 2 → ℕ := ![40, 45]
  let R_on : Fin 2 → ℝ := ![2, 1]
  let R_off : Fin 2 → ℝ := ![3, 11]
  let R_zero : Fin 2 → ℝ := ![0, 0]
  let γ : ℝ := 1 / 2
  let ε : ℝ := 1 / 2
  let θ_old : ℝ := -Real.log 4
  let π : ℝ → Fin 2 → ℝ := fun θ ↦ ![logisticProb 1 θ, 1 - logisticProb 1 θ]
  let π_on : ℝ → Fin 2 → ℕ → ℝ := fun θ i _ ↦ π θ i
  let π_zero : ℝ → Fin 2 → ℕ → ℝ := fun θ _ _ ↦ π θ 0
  let π_guide : ℝ → Fin 2 → ℕ → ℝ :=
    fun ψ j _ ↦
      if j = 0 then logisticProb 1 (ψ - Real.log (3 / 2))
      else 1 - logisticProb 1 (ψ - Real.log (3 / 2))
  have hlen_on : 0 < totalTokenCount len_on := by
    rw [totalTokenCount_def]; simp [len_on]
  have hlen_off : 0 < totalTokenCount len_off := by
    rw [totalTokenCount_def]; simp [len_off]
  have hlen_zero : 0 < totalTokenCount len_zero := by
    rw [totalTokenCount_def]; simp [len_zero]
  have hvar_on : batchVariance R_on = 1 / 4 := by
    simp [batchVariance_def, R_on, Fin.sum_univ_two]; norm_num
  have hstd_on : batchStd R_on = 1 / 2 := by
    rw [batchStd_def, hvar_on, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hA0 : normalizedAdvantage R_on 0 = 1 := by
    rw [normalizedAdvantage_def]
    simp [R_on, hstd_on]; norm_num
  have hA1 : normalizedAdvantage R_on 1 = -1 := by
    rw [normalizedAdvantage_def]
    simp [R_on, hstd_on]; norm_num
  have hvar_off : batchVariance R_off = 16 := by
    simp [batchVariance_def, R_off, Fin.sum_univ_two]; norm_num
  have hstd_off : batchStd R_off = 4 := by
    rw [batchStd_def, hvar_off, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hzero_R : ∀ k : Fin 2, R_zero k = 0 := fun k ↦ by fin_cases k <;> rfl
  have hmean_pool : combinedPoolMean R_off R_zero = 7 / 2 := by
    rw [combinedPoolMean_of_zero_reward R_off hzero_R]
    simp [R_off, Fin.sum_univ_two]; norm_num
  have hvar_pool : combinedPoolVariance R_off R_zero = 81 / 4 := by
    rw [combinedPoolVariance_def, batchVariance_def, ← combinedPoolMean_def, hmean_pool]
    simp [combinedPoolReward, R_off, R_zero, Fin.sum_univ_two, Fintype.card_sum]
    norm_num
  have hstd_pool : combinedPoolStd R_off R_zero = 9 / 2 := by
    rw [combinedPoolStd_def, batchStd_def, ← combinedPoolVariance_def, hvar_pool,
      show (81 / 4 : ℝ) = (9 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB0 : method2OffPolicyAdvantage R_off R_zero 0 = -1 / 9 := by
    rw [method2OffPolicyAdvantage_eq, hmean_pool, hstd_pool]
    simp [R_off]; norm_num
  have hB1 : method2OffPolicyAdvantage R_off R_zero 1 = 5 / 3 := by
    rw [method2OffPolicyAdvantage_eq, hmean_pool, hstd_pool]
    simp [R_off]; norm_num
  have hC0 : method2ZeroRewardAdvantage R_off R_zero 0 = -7 / 9 := by
    rw [method2ZeroRewardAdvantage_eq, hmean_pool, hstd_pool]
    simp [R_zero]; norm_num
  have hC1 : method2ZeroRewardAdvantage R_off R_zero 1 = -7 / 9 := by
    rw [method2ZeroRewardAdvantage_eq, hmean_pool, hstd_pool]
    simp [R_zero]; norm_num
  have h_old0 : π θ_old 0 = 1 / 5 := by
    simp [π, θ_old, logisticProb, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have h_old1 : π θ_old 1 = 4 / 5 := by
    simp [π, θ_old, logisticProb, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hguide0 : π_guide 0 0 0 = 2 / 5 := by
    simp [π_guide, logisticProb, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have hguide1 : π_guide 0 1 0 = 3 / 5 := by
    simp [π_guide, logisticProb, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  have h_on_deriv :
      HasDerivAt (onPolicyObjective len_on R_on π_on π_on θ_old ε) (5 / 32) 0 := by
    have h_eq : onPolicyObjective len_on R_on π_on π_on θ_old ε =
        fun θ ↦ (2 : ℝ)⁻¹ * (ppoClipSurrogate (5 * logisticProb 1 θ) 1 ε +
          ppoClipSurrogate ((5 / 4) * (1 - logisticProb 1 θ)) (-1) ε) := by
      ext θ
      simp [onPolicyObjective_def, totalTokenCount_def, len_on, Fin.sum_univ_two,
        tokenImportanceRatio_def, π_on, h_old0, h_old1, hA0, hA1, π]
      ring_nf
    rw [h_eq]
    have hr0 : HasDerivAt (fun θ : ℝ ↦ 5 * logisticProb 1 θ) (5 / 4) 0 := by
      convert (hasDerivAt_logisticProb 1).const_mul 5 using 1; norm_num
    have hr1 : HasDerivAt (fun θ : ℝ ↦ (5 / 4 : ℝ) * (1 - logisticProb 1 θ)) (-5 / 16) 0 := by
      convert ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_logisticProb 1)).const_mul (5 / 4 : ℝ)
        using 1
      norm_num
    have hclip0 : HasDerivAt (fun θ ↦ ppoClipSurrogate (5 * logisticProb 1 θ) 1 ε) 0 0 := by
      have h_ev : (fun θ ↦ ppoClipSurrogate (5 * logisticProb 1 θ) 1 ε) =ᶠ[nhds 0]
          fun _ ↦ (3 / 2 : ℝ) := by
        have h_pre : ∀ᶠ θ in nhds (0 : ℝ), (3 / 2 : ℝ) < 5 * logisticProb 1 θ :=
          hr0.continuousAt.eventually (isOpen_Ioi.mem_nhds (by
            dsimp only; rw [logisticProb_zero]; norm_num))
        filter_upwards [h_pre] with θ hθ
        rw [ppoClipSurrogate_of_nonneg (by norm_num) (by norm_num [ε])]
        norm_num [ε]
        exact hθ.le
      exact (hasDerivAt_const (0 : ℝ) (3 / 2 : ℝ)).congr_of_eventuallyEq h_ev
    have hclip1 : HasDerivAt
        (fun θ ↦ ppoClipSurrogate ((5 / 4 : ℝ) * (1 - logisticProb 1 θ)) (-1) ε)
        ((-5 / 16) * (-1)) 0 :=
      hasDerivAt_ppoClipSurrogate_comp hr1 (by rw [logisticProb_zero]; norm_num [ε])
    convert (hclip0.add hclip1).const_mul (2 : ℝ)⁻¹ using 1
    norm_num
  have hr_off0 : HasDerivAt (fun θ : ℝ ↦ (5 / 2 : ℝ) * logisticProb 1 θ) (5 / 8) 0 := by
    convert (hasDerivAt_logisticProb 1).const_mul (5 / 2 : ℝ) using 1; norm_num
  have hr_off1 : HasDerivAt (fun θ : ℝ ↦ (5 / 3 : ℝ) * (1 - logisticProb 1 θ)) (-5 / 12) 0 := by
    convert ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_logisticProb 1)).const_mul (5 / 3 : ℝ)
      using 1
    norm_num
  have hJ₁_deriv :
      HasDerivAt (method2OffPolicyComponent len_off R_off R_zero π_on π_guide 0 γ)
        (-11665 / 112896) 0 := by
    have h_eq : method2OffPolicyComponent len_off R_off R_zero π_on π_guide 0 γ =
        fun θ ↦ (2 : ℝ)⁻¹ * (shapingFun γ ((5 / 2) * logisticProb 1 θ) * (-1 / 9) +
          shapingFun γ ((5 / 3) * (1 - logisticProb 1 θ)) * (5 / 3)) := by
      ext θ
      have hr0_eq : ∀ t : ℕ,
          tokenImportanceRatio π_on π_guide θ 0 0 t = (5 / 2) * logisticProb 1 θ := fun t ↦ by
        rw [tokenImportanceRatio_def, show π_guide 0 0 t = π_guide 0 0 0 from rfl, hguide0]
        simp only [π_on, π, Matrix.cons_val_zero]
        ring
      have hr1_eq : ∀ t : ℕ,
          tokenImportanceRatio π_on π_guide θ 0 1 t = (5 / 3) * (1 - logisticProb 1 θ) :=
        fun t ↦ by
        rw [tokenImportanceRatio_def, show π_guide 0 1 t = π_guide 0 1 0 from rfl, hguide1]
        simp only [π_on, π, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      rw [method2OffPolicyComponent_def, totalTokenCount_def]
      simp only [Fin.sum_univ_two]
      simp_rw [hr0_eq, hr1_eq, hB0, hB1]
      simp only [len_off, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      norm_num
      ring
    rw [h_eq]
    have hsh0 : HasDerivAt (fun θ ↦ shapingFun γ ((5 / 2) * logisticProb 1 θ) * (-1 / 9))
        (shapingDeriv γ (5 / 4) * (5 / 8) * (-1 / 9)) 0 := by
      have hc0 := (hasDerivAt_shapingFun (γ := γ) (x := (5 / 2 : ℝ) * logisticProb 1 0)
        (by rw [logisticProb_zero]; norm_num [γ])).comp (h₂ := shapingFun γ) (0 : ℝ) hr_off0
      rw [show ((5 / 2 : ℝ) * logisticProb 1 0 : ℝ) = 5 / 4 by
        rw [logisticProb_zero]; norm_num] at hc0
      exact hc0.mul_const (-1 / 9)
    have hsh1 : HasDerivAt (fun θ ↦ shapingFun γ ((5 / 3) * (1 - logisticProb 1 θ)) * (5 / 3))
        (shapingDeriv γ (5 / 6) * (-5 / 12) * (5 / 3)) 0 := by
      have hc1 := (hasDerivAt_shapingFun (γ := γ) (x := (5 / 3 : ℝ) * (1 - logisticProb 1 0))
        (by rw [logisticProb_zero]; norm_num [γ])).comp (h₂ := shapingFun γ) (0 : ℝ) hr_off1
      rw [show ((5 / 3 : ℝ) * (1 - logisticProb 1 0) : ℝ) = 5 / 6 by
        rw [logisticProb_zero]; norm_num] at hc1
      exact hc1.mul_const (5 / 3)
    convert (hsh0.add hsh1).const_mul (2 : ℝ)⁻¹ using 1
    rw [shapingDeriv_def, shapingDeriv_def]
    norm_num [γ]
  have hJ₂_deriv :
      HasDerivAt (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide 0 ε)
        (-245 / 612) 0 := by
    have h_eq : method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide 0 ε =
        fun θ ↦ (85 : ℝ)⁻¹ * (40 * ppoClipSurrogate ((5 / 2) * logisticProb 1 θ) (-7 / 9) ε +
          45 * ppoClipSurrogate ((5 / 3) * logisticProb 1 θ) (-7 / 9) ε) := by
      ext θ
      have hr0_eq : ∀ t : ℕ,
          tokenImportanceRatio π_zero π_guide θ 0 0 t = (5 / 2) * logisticProb 1 θ := fun t ↦ by
        rw [tokenImportanceRatio_def, show π_guide 0 0 t = π_guide 0 0 0 from rfl, hguide0]
        simp only [π_zero, π, Matrix.cons_val_zero]
        ring
      have hr1_eq : ∀ t : ℕ,
          tokenImportanceRatio π_zero π_guide θ 0 1 t = (5 / 3) * logisticProb 1 θ := fun t ↦ by
        rw [tokenImportanceRatio_def, show π_guide 0 1 t = π_guide 0 1 0 from rfl, hguide1]
        simp only [π_zero, π, Matrix.cons_val_zero]
        ring
      rw [method2ZeroRewardComponent_def, totalTokenCount_def]
      simp only [Fin.sum_univ_two]
      simp_rw [hr0_eq, hr1_eq, hC0, hC1]
      simp only [len_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [h_eq]
    have hr_off1' : HasDerivAt (fun θ : ℝ ↦ (5 / 3 : ℝ) * logisticProb 1 θ) (5 / 12) 0 := by
      convert (hasDerivAt_logisticProb 1).const_mul (5 / 3 : ℝ) using 1; norm_num
    have hclip0 : HasDerivAt
        (fun θ ↦ ppoClipSurrogate ((5 / 2) * logisticProb 1 θ) (-7 / 9) ε)
        ((5 / 8) * (-7 / 9)) 0 :=
      hasDerivAt_ppoClipSurrogate_comp hr_off0 (by rw [logisticProb_zero]; norm_num [ε])
    have hclip1 : HasDerivAt
        (fun θ ↦ ppoClipSurrogate ((5 / 3) * logisticProb 1 θ) (-7 / 9) ε)
        ((5 / 12) * (-7 / 9)) 0 :=
      hasDerivAt_ppoClipSurrogate_comp hr_off1' (by rw [logisticProb_zero]; norm_num [ε])
    rw [show (-245 / 612 : ℝ) =
      (85 : ℝ)⁻¹ * (40 * ((5 / 8) * (-7 / 9)) + 45 * ((5 / 12) * (-7 / 9))) by norm_num]
    exact ((hclip0.const_mul (40 : ℝ)).add (hclip1.const_mul (45 : ℝ))).const_mul (85 : ℝ)⁻¹
  have hw1 : offPolicyTokenWeight len_off len_zero = 392 / 477 := by
    rw [offPolicyTokenWeight_def, totalTokenCount_def, totalTokenCount_def]
    simp only [len_off, len_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hw2 : zeroRewardTokenWeight len_off len_zero = 85 / 477 := by
    rw [zeroRewardTokenWeight_def, totalTokenCount_def, totalTokenCount_def]
    simp only [len_off, len_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have h_mix_deriv := hasDerivAt_mixedObjective2 len_on R_on π_on π_on θ_old hlen_off hlen_zero
    R_off R_zero π_on π_guide π_zero π_guide 0 γ ε 0 (5 / 32) (-11665 / 112896) (-245 / 612)
    h_on_deriv hJ₁_deriv hJ₂_deriv
  refine ⟨len_on, R_on, π, π_on, π_on, θ_old, len_off, len_zero, R_off, R_zero,
    π_on, π_guide, π_zero, π_guide, 0, γ, ε,
    by norm_num [ε], by norm_num [ε], by norm_num [γ], by norm_num [γ],
    hlen_on, hlen_off, hlen_zero,
    fun i ↦ by fin_cases i <;> simp [R_on], by rw [hstd_on]; norm_num,
    fun j ↦ by fin_cases j <;> simp [R_off], by rw [hstd_off]; norm_num,
    hzero_R, by rw [hstd_pool]; norm_num, ?_, ?_,
    fun _ _ _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> (simp [hC0, hC1]; norm_num)
  · intro θ
    exact ⟨by simpa [π] using logisticProb_mem_Ioo 1 θ,
      by simpa [π] using one_sub_logisticProb_mem_Ioo 1 θ, by simp [π]⟩
  · intro θ _
    exact ⟨by simpa [π_guide] using logisticProb_mem_Ioo 1 (θ - Real.log (3 / 2)),
      by simpa [π_guide] using one_sub_logisticProb_mem_Ioo 1 (θ - Real.log (3 / 2)),
      by simp [π_guide]⟩
  · rw [h_on_deriv.deriv]; norm_num
  · rw [hJ₁_deriv.deriv]; norm_num
  · rw [hJ₂_deriv.deriv]; norm_num
  · rw [h_mix_deriv.deriv, hw1, hw2]; norm_num

end Papers.arxiv_2507_12931
