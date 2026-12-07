module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2511_17598.Optimality
public import Papers.arxiv_2511_17598.ValueFunctions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming in Non-Stationary and Varying-Discounting MDPs

This module formalizes Section 3.1 of Zhizuo Chen and Theodore T. Allen,
*Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Dynamic Programming Policy Evaluation (Algorithm 1)**:
   `dpPolicyEvalV` ($\hat{V}^\pi_t(s)$) and `dpPolicyEvalQ` ($\hat{Q}^\pi_t(s, a)$) defined by
   backward recursion from horizon `H`, together with base-case (`dpPolicyEvalV_of_ge`,
   `dpPolicyEvalQ_of_ge`) and backward-step (`dpPolicyEvalQ_of_lt`, `dpPolicyEvalV_of_lt`,
   `dpPolicyEvalQ_eq_sum_transition`) equations.
2. **Dynamic Programming Value Iteration (Algorithm 2) and
   horizon truncation**: `dpValueIterV` ($\hat{V}^*_t(s)$) and `dpValueIterQ` ($\hat{Q}^*_t(s, a)$),
   base-case and backward-step equations (`dpValueIterV_of_ge`, `dpValueIterQ_of_ge`,
   `dpValueIterQ_of_lt`, `dpValueIterV_of_lt`), the horizon-`H` reward-truncated NVMDP
   `truncateRewardsNVMDP` (`MDP-1`), Bellman optimality (`dpValueIterQ_bellman_truncateRewards`),
   and exact finite-horizon optimality (`dpValueIterQ_eq_optimalActionValue_truncateRewards`,
   `dpValueIterV_eq_optimalStateValue_truncateRewards`).
3. **Convergence of DP Policy Evaluation (Theorem 3.1)**:
   finite-horizon error bounds `abs_dpPolicyEvalQ_sub_actionValue_le` and
   `abs_dpPolicyEvalV_sub_stateValue_le` with rate $\prod_{j=t+1}^H \max_{s,a,s'} \gamma_j(s,a,s')$,
   and asymptotic convergence `tendsto_dpPolicyEvalQ` and `tendsto_dpPolicyEvalV` as $H \to \infty$.
4. **Convergence of DP Value Iteration (Theorem 3.2)**:
   finite-horizon error bounds `abs_dpValueIterQ_sub_optimalActionValue_le` and
   `abs_dpValueIterV_sub_optimalStateValue_le`, and asymptotic convergence
   `tendsto_dpValueIterQ_optimalActionValue` and `tendsto_dpValueIterV_optimalStateValue` as
   $H \to \infty$.

## Main declarations

* `Papers.arxiv_2511_17598.dpPolicyEvalV`, `Papers.arxiv_2511_17598.dpPolicyEvalQ`,
  `Papers.arxiv_2511_17598.dpPolicyEvalV_of_ge`, `Papers.arxiv_2511_17598.dpPolicyEvalQ_of_ge`,
  `Papers.arxiv_2511_17598.dpPolicyEvalQ_of_lt`, `Papers.arxiv_2511_17598.dpPolicyEvalV_of_lt`.
* `Papers.arxiv_2511_17598.dpValueIterV`, `Papers.arxiv_2511_17598.dpValueIterQ`,
  `Papers.arxiv_2511_17598.dpValueIterV_of_ge`, `Papers.arxiv_2511_17598.dpValueIterQ_of_ge`,
  `Papers.arxiv_2511_17598.dpValueIterQ_of_lt`, `Papers.arxiv_2511_17598.dpValueIterV_of_lt`,
  `Papers.arxiv_2511_17598.truncateRewardsNVMDP`,
  `Papers.arxiv_2511_17598.dpValueIterQ_bellman_truncateRewards`,
  `Papers.arxiv_2511_17598.dpValueIterQ_eq_optimalActionValue_truncateRewards`,
  `Papers.arxiv_2511_17598.dpValueIterV_eq_optimalStateValue_truncateRewards`.
* `Papers.arxiv_2511_17598.abs_dpPolicyEvalQ_sub_actionValue_le`,
  `Papers.arxiv_2511_17598.abs_dpPolicyEvalV_sub_stateValue_le`,
  `Papers.arxiv_2511_17598.tendsto_dpPolicyEvalQ`,
  `Papers.arxiv_2511_17598.tendsto_dpPolicyEvalV`.
* `Papers.arxiv_2511_17598.abs_dpValueIterQ_sub_sSup_actionValue_le`,
  `Papers.arxiv_2511_17598.abs_dpValueIterV_sub_sSup_stateValue_le`,
  `Papers.arxiv_2511_17598.abs_dpValueIterQ_sub_optimalActionValue_le`,
  `Papers.arxiv_2511_17598.abs_dpValueIterV_sub_optimalStateValue_le`,
  `Papers.arxiv_2511_17598.tendsto_dpValueIterQ`,
  `Papers.arxiv_2511_17598.tendsto_dpValueIterV`,
  `Papers.arxiv_2511_17598.tendsto_dpValueIterQ_optimalActionValue`,
  `Papers.arxiv_2511_17598.tendsto_dpValueIterV_optimalStateValue`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`):
  * `\label{sec:dp-nvmdp}`: Section 3.1 overview.
  * `\label{algo:dp-poleval-nvmdp}`: `dpPolicyEvalV`, `dpPolicyEvalQ`, and step equations.
  * `\label{algo:dp-valiter-nvmdp}`: `dpValueIterV`, `dpValueIterQ`, and step equations.
  * `\label{mdp-0-zero-rewards}`: `truncateRewardsNVMDP` (`MDP-1`).
  * `\label{thm:dp-poleval-nvmdp-limit0}`: `abs_dpPolicyEvalQ_sub_actionValue_le`,
    `abs_dpPolicyEvalV_sub_stateValue_le`, `tendsto_dpPolicyEvalQ`, `tendsto_dpPolicyEvalV`.
  * `\label{thm:dp-valiter-nvmdp-limit0}`: `abs_dpValueIterQ_sub_optimalActionValue_le`,
    `abs_dpValueIterV_sub_optimalStateValue_le`, `tendsto_dpValueIterQ_optimalActionValue`,
    `tendsto_dpValueIterV_optimalStateValue`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_17598

section DynamicProgramming

variable {S A : Type*}

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional α)]
  have h1 : ENNReal.ofReal (∑' a : α, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.summable_toReal p.tsum_coe_ne_top)]
    simp only [ENNReal.ofReal_toReal (p.apply_ne_top _)]
    exact p.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_one] at h2

private lemma sum_transition_discount_le [Fintype S] [Finite A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) {B : ℝ} (hB : 0 ≤ B)
    {f : S → ℝ} (hf : ∀ s', f s' ≤ B) (t : ℕ) (s : S) (a : A) :
    ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * f s' ≤
      maxDiscount M t * B := by
  calc ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * f s'
    _ ≤ ∑ s' : S, (M.transition t s a s').toReal * (maxDiscount M t * B) := by
      refine Finset.sum_le_sum fun s' _ ↦ ?_
      have h1 : M.discount t s a s' * f s' ≤ maxDiscount M t * B :=
        (mul_le_mul_of_nonneg_left (hf s') (hγ t s a s')).trans
          (mul_le_mul_of_nonneg_right (discount_le_maxDiscount_of_finite M t s a s') hB)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    _ = maxDiscount M t * B := by
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private lemma sum_policy_le [Fintype A] (p : PMF A) {B : ℝ}
    {f : A → ℝ} (hf : ∀ a, f a ≤ B) :
    ∑ a : A, (p a).toReal * f a ≤ B := by
  calc ∑ a : A, (p a).toReal * f a
    _ ≤ ∑ a : A, (p a).toReal * B :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private lemma tendsto_of_bound_mul_maxDiscountProd {M : NVMDP S A}
    (hM : IsRegularNVMDP M) {f : ℕ → ℝ} {L : ℝ} (t : ℕ)
    (hbnd : ∀ {H : ℕ}, t ≤ H → ∀ (R_B Γ_B : ℝ), 0 ≤ R_B →
      (∀ t s a s', |M.reward t s a s'| ≤ R_B) →
      (∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i))) →
      (∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B) →
      |f H - L| ≤ maxDiscountProd M t H * (Γ_B * R_B)) :
    Tendsto f atTop (𝓝 L) := by
  rcases hM.boundedRewards with ⟨R_B, hR, hr⟩
  rcases hM.boundedDiscountSum with ⟨Γ_B, _, hΓ_sum⟩
  have hlim0 : Tendsto (fun H : ℕ ↦ maxDiscountProd M t H * (Γ_B * R_B)) atTop (𝓝 0) := by
    simpa using (hM.vanishingDiscountProd t).mul_const (Γ_B * R_B)
  have hnorm : Tendsto (fun H : ℕ ↦ ‖f H - L‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop t] with H htH
    rw [Real.norm_eq_abs]
    exact hbnd htH R_B Γ_B hR.le hr (fun tr m ↦ (hΓ_sum tr m).1) (fun tr m ↦ (hΓ_sum tr m).2)
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

/-! ### Algorithm 1: Dynamic Programming Policy Evaluation -/

/-- Auxiliary backward-recursion step computing `(V_t, Q_t)` at `k = H - t` steps remaining for
Algorithm 1. -/
noncomputable def dpPolicyEvalAux [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) : ℕ → ℕ → (S → ℝ) × (S → A → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ _ ↦ 0)
  | k + 1, t =>
    let Vnext := (dpPolicyEvalAux M π k (t + 1)).1
    let Q : S → A → ℝ := fun s a ↦
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * Vnext s'
    let V : S → ℝ := fun s ↦ ∑ a : A, (π t s a).toReal * Q s a
    (V, Q)

/-- Finite-horizon dynamic programming state-value estimate $\hat{V}^\pi_t(s)$ produced by
Algorithm 1 with horizon `H` and policy `π`. -/
noncomputable def dpPolicyEvalV [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) (H t : ℕ) (s : S) : ℝ :=
  (dpPolicyEvalAux M π (H - t) t).1 s

/-- Finite-horizon dynamic programming action-value estimate $\hat{Q}^\pi_t(s, a)$ produced by
Algorithm 1 with horizon `H` and policy `π`. -/
noncomputable def dpPolicyEvalQ [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) (H t : ℕ) (s : S) (a : A) : ℝ :=
  (dpPolicyEvalAux M π (H - t) t).2 s a

/-- Base case of Algorithm 1 state-value estimates: $\hat{V}^\pi_t(s) = 0$ for `t ≥ H`. -/
@[simp, grind =]
theorem dpPolicyEvalV_of_ge [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) {H t : ℕ} (h : H ≤ t) (s : S) :
    dpPolicyEvalV M π H t s = 0 := by
  simp [dpPolicyEvalV, dpPolicyEvalAux, Nat.sub_eq_zero_of_le h]

/-- Base case of Algorithm 1 action-value estimates: $\hat{Q}^\pi_t(s, a) = 0$ for `t ≥ H`. -/
@[simp, grind =]
theorem dpPolicyEvalQ_of_ge [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) {H t : ℕ} (h : H ≤ t) (s : S) (a : A) :
    dpPolicyEvalQ M π H t s a = 0 := by
  simp [dpPolicyEvalQ, dpPolicyEvalAux, Nat.sub_eq_zero_of_le h]

/-- Backward recursion step for `dpPolicyEvalQ` at time `t < H`. -/
theorem dpPolicyEvalQ_of_lt [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) {H t : ℕ} (h : t < H) (s : S) (a : A) :
    dpPolicyEvalQ M π H t s a =
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          dpPolicyEvalV M π H (t + 1) s' := by
  have hk : H - t = (H - (t + 1)) + 1 := by omega
  simp [dpPolicyEvalQ, dpPolicyEvalV, hk, dpPolicyEvalAux]

/-- Backward recursion step for `dpPolicyEvalV` at time `t < H`. -/
theorem dpPolicyEvalV_of_lt [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) {H t : ℕ} (h : t < H) (s : S) :
    dpPolicyEvalV M π H t s =
      ∑ a : A, (π t s a).toReal * dpPolicyEvalQ M π H t s a := by
  have hk : H - t = (H - (t + 1)) + 1 := by omega
  simp [dpPolicyEvalV, dpPolicyEvalQ, hk, dpPolicyEvalAux]

/-- Transition-sum form of Algorithm 1's inner action-value update at time `t < H`. -/
theorem dpPolicyEvalQ_eq_sum_transition [Fintype S] [Fintype A]
    (M : NVMDP S A) (π : Policy S A) {H t : ℕ} (h : t < H) (s : S) (a : A) :
    dpPolicyEvalQ M π H t s a =
      ∑ s' : S, (M.transition t s a s').toReal *
        (M.reward t s a s' + M.discount t s a s' * dpPolicyEvalV M π H (t + 1) s') := by
  rw [dpPolicyEvalQ_of_lt M π h, avgReward_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

/-! ### Algorithm 2: Dynamic Programming Value Iteration -/

/-- Auxiliary backward-recursion step computing `(V*_t, Q*_t)` at `k = H - t` steps remaining for
Algorithm 2. -/
noncomputable def dpValueIterAux [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) : ℕ → ℕ → (S → ℝ) × (S → A → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ _ ↦ 0)
  | k + 1, t =>
    let Vnext := (dpValueIterAux M k (t + 1)).1
    let Q : S → A → ℝ := fun s a ↦
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * Vnext s'
    let V : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q s a)
    (V, Q)

/-- Finite-horizon dynamic programming optimal state-value estimate $\hat{V}^*_t(s)$ produced by
Algorithm 2 with horizon `H`. -/
noncomputable def dpValueIterV [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) : ℝ :=
  (dpValueIterAux M (H - t) t).1 s

/-- Finite-horizon dynamic programming optimal action-value estimate $\hat{Q}^*_t(s, a)$ produced
by Algorithm 2 with horizon `H`. -/
noncomputable def dpValueIterQ [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) (a : A) : ℝ :=
  (dpValueIterAux M (H - t) t).2 s a

/-- Base case of Algorithm 2 state-value estimates: $\hat{V}^*_t(s) = 0$ for `t ≥ H`. -/
@[simp, grind =]
theorem dpValueIterV_of_ge [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) {H t : ℕ} (h : H ≤ t) (s : S) :
    dpValueIterV M H t s = 0 := by
  simp [dpValueIterV, dpValueIterAux, Nat.sub_eq_zero_of_le h]

/-- Base case of Algorithm 2 action-value estimates: $\hat{Q}^*_t(s, a) = 0$ for `t ≥ H`. -/
@[simp, grind =]
theorem dpValueIterQ_of_ge [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) {H t : ℕ} (h : H ≤ t) (s : S) (a : A) :
    dpValueIterQ M H t s a = 0 := by
  simp [dpValueIterQ, dpValueIterAux, Nat.sub_eq_zero_of_le h]

/-- Backward recursion step for `dpValueIterQ` at time `t < H`. -/
theorem dpValueIterQ_of_lt [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) {H t : ℕ} (h : t < H) (s : S) (a : A) :
    dpValueIterQ M H t s a =
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          dpValueIterV M H (t + 1) s' := by
  have hk : H - t = (H - (t + 1)) + 1 := by omega
  simp [dpValueIterQ, dpValueIterV, hk, dpValueIterAux]

/-- Backward maximization step for `dpValueIterV` at time `t < H`. -/
theorem dpValueIterV_of_lt [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) {H t : ℕ} (h : t < H) (s : S) :
    dpValueIterV M H t s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ dpValueIterQ M H t s a) := by
  have hk : H - t = (H - (t + 1)) + 1 := by omega
  simp [dpValueIterV, dpValueIterQ, hk, dpValueIterAux]

/-- Transition-sum form of Algorithm 2's inner action-value update at time `t < H`. -/
theorem dpValueIterQ_eq_sum_transition [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) {H t : ℕ} (h : t < H) (s : S) (a : A) :
    dpValueIterQ M H t s a =
      ∑ s' : S, (M.transition t s a s').toReal *
        (M.reward t s a s' + M.discount t s a s' * dpValueIterV M H (t + 1) s') := by
  rw [dpValueIterQ_of_lt M h, avgReward_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

/-- At every time `t : ℕ` (both `t < H` and `t ≥ H`), `dpValueIterV M H t s` equals the maximum of
`dpValueIterQ M H t s a` over `a : A`. -/
theorem dpValueIterV_eq_sup'_dpValueIterQ [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) :
    dpValueIterV M H t s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ dpValueIterQ M H t s a) := by
  rcases lt_or_ge t H with hlt | hge
  · exact dpValueIterV_of_lt M hlt s
  · rw [dpValueIterV_of_ge M hge s]
    have hzero : (fun a : A ↦ dpValueIterQ M H t s a) = fun _ ↦ 0 :=
      funext fun a ↦ dpValueIterQ_of_ge M hge s a
    rw [hzero]
    refine le_antisymm
      (Finset.le_sup' (f := fun _ : A ↦ (0 : ℝ)) (Finset.mem_univ (Classical.arbitrary A)))
      (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)

/-- Action-value estimates from Algorithm 2 are bounded above by the corresponding state-value
estimates at every time step. -/
theorem dpValueIterQ_le_dpValueIterV [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) (a : A) :
    dpValueIterQ M H t s a ≤ dpValueIterV M H t s := by
  rw [dpValueIterV_eq_sup'_dpValueIterQ]
  exact Finset.le_sup' (fun a' ↦ dpValueIterQ M H t s a') (Finset.mem_univ a)

/-- Existence of a greedy action maximizing `dpValueIterQ M H t s ·` at every time `t` and state
`s`. -/
theorem exists_greedy_action_dpValueIter [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) :
    ∃ a : A, dpValueIterV M H t s = dpValueIterQ M H t s a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun a ↦ dpValueIterQ M H t s a) Finset.univ_nonempty
  refine ⟨a, le_antisymm ?_ (dpValueIterQ_le_dpValueIterV M H t s a)⟩
  rw [dpValueIterV_eq_sup'_dpValueIterQ]
  exact Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ha a' (Finset.mem_univ a')

/-! ### Horizon-`H` reward-truncated NVMDP (`MDP-1`) and Bellman optimality -/

/-- Horizon-`H` reward-truncated NVMDP (`MDP-1`), obtained from `M`
by setting all rewards at times `t ≥ H` to `0` while keeping transitions and discount rates
unchanged. -/
def truncateRewardsNVMDP (M : NVMDP S A) (H : ℕ) : NVMDP S A where
  transition := M.transition
  reward t s a s' := if t < H then M.reward t s a s' else 0
  discount := M.discount

/-- Definitional unfolding of `truncateRewardsNVMDP`. -/
theorem truncateRewardsNVMDP_def (M : NVMDP S A) (H : ℕ) :
    truncateRewardsNVMDP M H =
      ⟨M.transition, fun t s a s' ↦ if t < H then M.reward t s a s' else 0, M.discount⟩ := rfl

/-- Transition kernel of `truncateRewardsNVMDP`. -/
@[simp, grind =]
theorem truncateRewardsNVMDP_transition (M : NVMDP S A) (H t : ℕ) (s : S) (a : A) :
    (truncateRewardsNVMDP M H).transition t s a = M.transition t s a := rfl

/-- Discount function of `truncateRewardsNVMDP`. -/
@[simp, grind =]
theorem truncateRewardsNVMDP_discount (M : NVMDP S A) (H t : ℕ) (s : S) (a : A) (s' : S) :
    (truncateRewardsNVMDP M H).discount t s a s' = M.discount t s a s' := rfl

/-- Before the horizon (`t < H`), rewards of `truncateRewardsNVMDP M H` agree with `M`. -/
@[simp, grind =]
theorem truncateRewardsNVMDP_reward_of_lt (M : NVMDP S A) {H t : ℕ} (h : t < H)
    (s : S) (a : A) (s' : S) :
    (truncateRewardsNVMDP M H).reward t s a s' = M.reward t s a s' :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- At or after the horizon (`t ≥ H`), rewards of `truncateRewardsNVMDP M H` are `0`. -/
@[simp, grind =]
theorem truncateRewardsNVMDP_reward_of_ge (M : NVMDP S A) {H t : ℕ} (h : H ≤ t)
    (s : S) (a : A) (s' : S) :
    (truncateRewardsNVMDP M H).reward t s a s' = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.not_lt.2 h)

/-- Expected immediate reward of `truncateRewardsNVMDP M H` before the horizon (`t < H`). -/
theorem avgReward_truncateRewardsNVMDP_of_lt (M : NVMDP S A) {H t : ℕ} (h : t < H)
    (s : S) (a : A) :
    avgReward (truncateRewardsNVMDP M H) t s a = avgReward M t s a := by
  rw [avgReward_def, avgReward_def]
  simp [truncateRewardsNVMDP_reward_of_lt M h]

/-- Expected immediate reward of `truncateRewardsNVMDP M H` at or after the horizon (`t ≥ H`). -/
theorem avgReward_truncateRewardsNVMDP_of_ge (M : NVMDP S A) {H t : ℕ} (h : H ≤ t)
    (s : S) (a : A) :
    avgReward (truncateRewardsNVMDP M H) t s a = 0 := by
  rw [avgReward_def]
  simp [truncateRewardsNVMDP_reward_of_ge M h]

/-- Bounded rewards are preserved by `truncateRewardsNVMDP` with the same bound `R_B`. -/
theorem hasBoundedRewards_truncateRewardsNVMDP {M : NVMDP S A}
    (hr : HasBoundedRewards M) (H : ℕ) :
    HasBoundedRewards (truncateRewardsNVMDP M H) := by
  rcases hr with ⟨R_B, hR, hr_le⟩
  refine ⟨R_B, hR, fun t s a s' ↦ ?_⟩
  rcases lt_or_ge t H with hlt | hge
  · simpa [truncateRewardsNVMDP_reward_of_lt M hlt] using hr_le t s a s'
  · simp [truncateRewardsNVMDP_reward_of_ge M hge, hR.le]

/-- Regularity is preserved by `truncateRewardsNVMDP`. -/
theorem isRegularNVMDP_truncateRewardsNVMDP {M : NVMDP S A}
    (hM : IsRegularNVMDP M) (H : ℕ) :
    IsRegularNVMDP (truncateRewardsNVMDP M H) where
  nonnegDiscount := hM.nonnegDiscount
  boundedRewards := hasBoundedRewards_truncateRewardsNVMDP hM.boundedRewards H
  boundedDiscountSum := hM.boundedDiscountSum
  vanishingDiscountProd := hM.vanishingDiscountProd

/-- Algorithm 2's action-value table `dpValueIterQ M H` satisfies the exact NVMDP Bellman
optimality equation for the horizon-`H` reward-truncated NVMDP
`truncateRewardsNVMDP M H` at every time step `t : ℕ`. -/
theorem dpValueIterQ_bellman_truncateRewards [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H t : ℕ) (s : S) (a : A) :
    dpValueIterQ M H t s a =
      avgReward (truncateRewardsNVMDP M H) t s a +
        ∑ s' : S, ((truncateRewardsNVMDP M H).transition t s a s').toReal *
          (truncateRewardsNVMDP M H).discount t s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ dpValueIterQ M H (t + 1) s' a') := by
  simp_rw [← dpValueIterV_eq_sup'_dpValueIterQ]
  rcases lt_or_ge t H with hlt | hge
  · rw [dpValueIterQ_of_lt M hlt s a, avgReward_truncateRewardsNVMDP_of_lt M hlt s a]; rfl
  · rw [dpValueIterQ_of_ge M hge s a, avgReward_truncateRewardsNVMDP_of_ge M hge s a]
    simp [dpValueIterV_of_ge M (by omega : H ≤ t + 1)]

/-! ### Theorem 3.1: Convergence of DP Policy Evaluation -/

private lemma dpPolicyEval_eq_zero_of_reward_eq_zero [Fintype S] [Fintype A]
    {M : NVMDP S A} (hr0 : ∀ t s a s', M.reward t s a s' = 0)
    (π : Policy S A) (H k : ℕ) :
    ∀ t : ℕ, t + k = H →
      (∀ s a, dpPolicyEvalQ M π H t s a = 0) ∧ (∀ s, dpPolicyEvalV M π H t s = 0) := by
  induction k with
  | zero =>
    intro t ht; have htH : t = H := by omega
    rw [htH]
    exact ⟨fun s a ↦ dpPolicyEvalQ_of_ge M π le_rfl s a,
      fun s ↦ dpPolicyEvalV_of_ge M π le_rfl s⟩
  | succ k ih =>
    intro t ht; have hlt : t < H := by omega
    obtain ⟨_, ihV⟩ := ih (t + 1) (by omega)
    have hQ : ∀ s a, dpPolicyEvalQ M π H t s a = 0 := fun s a ↦ by
      rw [dpPolicyEvalQ_of_lt M π hlt, avgReward_def]; simp [hr0, ihV]
    exact ⟨hQ, fun s ↦ by rw [dpPolicyEvalV_of_lt M π hlt]; simp [hQ]⟩

private lemma pos_of_boundedDiscountSum {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    (s₀ : S) (a₀ : A) {Γ_B : ℝ}
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B) :
    0 < Γ_B := by
  let tr : ℕ → S × A := fun _ ↦ (s₀, a₀)
  have h1 : (1 : ℝ) ≤ ∑' i : ℕ, discountProd M tr 0 (0 + i) := by
    simpa using (hΓ_sum tr 0).le_tsum 0 (fun i _ ↦ discountProd_nonneg hγ tr 0 (0 + i))
  linarith [h1.trans (hΓ_le tr 0)]

private lemma mk_boundedDiscountSum {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    (s₀ : S) (a₀ : A) {Γ_B : ℝ}
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B) :
    HasBoundedDiscountSum M :=
  ⟨Γ_B, pos_of_boundedDiscountSum hγ s₀ a₀ hΓ_sum hΓ_le, fun tr m ↦ ⟨hΓ_sum tr m, hΓ_le tr m⟩⟩

private lemma abs_dpPolicyEval_sub_le_aux [Fintype S] [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) (H k : ℕ) :
    ∀ t : ℕ, t + k = H →
      (∀ s a, |dpPolicyEvalQ M π H t s a - actionValue M π t s a| ≤
        maxDiscountProd M t H * (Γ_B * R_B)) ∧
      (∀ s, |dpPolicyEvalV M π H t s - stateValue M π t s| ≤
        maxDiscountProd M t H * (Γ_B * R_B)) := by
  rcases eq_or_lt_of_le hR with hR0 | hR_pos
  · subst hR0
    have hr0 : ∀ t s a s', M.reward t s a s' = 0 := fun t s a s' ↦ abs_nonpos_iff.1 (hr t s a s')
    intro t ht
    obtain ⟨hQ0, hV0⟩ := dpPolicyEval_eq_zero_of_reward_eq_zero hr0 π H k t ht
    refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
    · have hQ_true : actionValue M π t s a = 0 :=
        abs_nonpos_iff.1 (by simpa using abs_actionValue_le hγ le_rfl hr hΓ_sum hΓ_le π t s a)
      simp [hQ0 s a, hQ_true]
    · have hV_true : stateValue M π t s = 0 :=
        abs_nonpos_iff.1 (by simpa using abs_stateValue_le hγ le_rfl hr hΓ_sum hΓ_le π t s)
      simp [hV0 s, hV_true]
  · by_cases hS : Nonempty S
    · by_cases hA : Nonempty A
      · have hΓ_bdd := mk_boundedDiscountSum hγ (Classical.arbitrary S) (Classical.arbitrary A)
          hΓ_sum hΓ_le
        have hΓ_pos : 0 < Γ_B :=
          pos_of_boundedDiscountSum hγ (Classical.arbitrary S) (Classical.arbitrary A) hΓ_sum hΓ_le
        have hr_bdd : HasBoundedRewards M := ⟨R_B, hR_pos, hr⟩
        induction k with
        | zero =>
          intro t ht; have htH : t = H := by omega
          rw [htH]
          refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
          · rw [dpPolicyEvalQ_of_ge M π le_rfl, zero_sub, abs_neg, maxDiscountProd_self, one_mul]
            exact abs_actionValue_le hγ hR hr hΓ_sum hΓ_le π H s a
          · rw [dpPolicyEvalV_of_ge M π le_rfl, zero_sub, abs_neg, maxDiscountProd_self, one_mul]
            exact abs_stateValue_le hγ hR hr hΓ_sum hΓ_le π H s
        | succ k ih =>
          intro t ht; have hlt : t < H := by omega
          obtain ⟨_, ihV⟩ := ih (t + 1) (by omega)
          have hQ_bnd : ∀ s a, |dpPolicyEvalQ M π H t s a - actionValue M π t s a| ≤
              maxDiscountProd M t H * (Γ_B * R_B) := by
            intro s a
            rw [dpPolicyEvalQ_of_lt M π hlt,
              actionValue_eq_avgReward_add_sum hγ hr_bdd hΓ_bdd π t s a,
              add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            have hsub : (∑ s' : S, ((M.transition t s a s').toReal * M.discount t s a s' *
                dpPolicyEvalV M π H (t + 1) s' -
                (M.transition t s a s').toReal * M.discount t s a s' *
                stateValue M π (t + 1) s')) =
                ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                  (dpPolicyEvalV M π H (t + 1) s' - stateValue M π (t + 1) s') :=
              Finset.sum_congr rfl fun s' _ ↦ by ring
            rw [hsub]
            calc |∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                  (dpPolicyEvalV M π H (t + 1) s' - stateValue M π (t + 1) s')|
              _ ≤ ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                  |dpPolicyEvalV M π H (t + 1) s' - stateValue M π (t + 1) s'| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun s' _ ↦ ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
                  abs_of_nonneg (hγ t s a s')]
              _ ≤ maxDiscount M t * (maxDiscountProd M (t + 1) H * (Γ_B * R_B)) :=
                sum_transition_discount_le hγ
                  (mul_nonneg (maxDiscountProd_nonneg hγ (t + 1) H) (mul_nonneg hΓ_pos.le hR))
                  ihV t s a
              _ = maxDiscountProd M t H * (Γ_B * R_B) := by
                rw [← mul_assoc, ← maxDiscountProd_succ_split M hlt]
          refine ⟨hQ_bnd, fun s ↦ ?_⟩
          rw [dpPolicyEvalV_of_lt M π hlt, stateValue_eq_sum_actionValue hγ hr_bdd hΓ_bdd π t s,
            ← Finset.sum_sub_distrib]
          calc |∑ a : A, ((π t s a).toReal * dpPolicyEvalQ M π H t s a -
                (π t s a).toReal * actionValue M π t s a)|
            _ ≤ ∑ a : A, (π t s a).toReal *
                |dpPolicyEvalQ M π H t s a - actionValue M π t s a| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
              rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            _ ≤ maxDiscountProd M t H * (Γ_B * R_B) := sum_policy_le (π t s) (hQ_bnd s)
      · intro t _
        exact ⟨fun _ a ↦ False.elim (hA ⟨a⟩),
          fun s ↦ False.elim (hA ⟨(π t s).support_nonempty.some⟩)⟩
    · intro _ _
      exact ⟨fun s _ ↦ False.elim (hS ⟨s⟩), fun s ↦ False.elim (hS ⟨s⟩)⟩

/-- Theorem 3.1, non-asymptotic action-value error bound
for `t ≤ H`:
$$|\hat{Q}^\pi_t(s, a) - Q^\pi_t(s, a)| \le \Bigl(\prod_{j=t+1}^H \max_{\bar{s},\bar{a},\bar{s}'}
\gamma_j(\bar{s},\bar{a},\bar{s}')\Bigr) \Gamma_B R_B.$$ -/
theorem abs_dpPolicyEvalQ_sub_actionValue_le [Fintype S] [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) {t H : ℕ} (htH : t ≤ H) (s : S) (a : A) :
    |dpPolicyEvalQ M π H t s a - actionValue M π t s a| ≤
      maxDiscountProd M t H * (Γ_B * R_B) :=
  (abs_dpPolicyEval_sub_le_aux hγ hR hr hΓ_sum hΓ_le π H (H - t) t (by omega)).1 s a

/-- Theorem 3.1, non-asymptotic state-value error bound
for `t ≤ H`:
$$|\hat{V}^\pi_t(s) - V^\pi_t(s)| \le \Bigl(\prod_{j=t+1}^H \max_{\bar{s},\bar{a},\bar{s}'}
\gamma_j(\bar{s},\bar{a},\bar{s}')\Bigr) \Gamma_B R_B.$$ -/
theorem abs_dpPolicyEvalV_sub_stateValue_le [Fintype S] [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) {t H : ℕ} (htH : t ≤ H) (s : S) :
    |dpPolicyEvalV M π H t s - stateValue M π t s| ≤
      maxDiscountProd M t H * (Γ_B * R_B) :=
  (abs_dpPolicyEval_sub_le_aux hγ hR hr hΓ_sum hΓ_le π H (H - t) t (by omega)).2 s

/-- Theorem 3.1, asymptotic convergence of DP policy
evaluation action-values: $\lim_{H \to \infty} \hat{Q}^\pi_t(s, a) = Q^\pi_t(s, a)$. -/
theorem tendsto_dpPolicyEvalQ [Fintype S] [Fintype A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    Tendsto (fun H : ℕ ↦ dpPolicyEvalQ M π H t s a) atTop (𝓝 (actionValue M π t s a)) :=
  tendsto_of_bound_mul_maxDiscountProd hM t fun htH _ _ hR hr hΓ_sum hΓ_le ↦
    abs_dpPolicyEvalQ_sub_actionValue_le hM.nonnegDiscount hR hr hΓ_sum hΓ_le π htH s a

/-- Theorem 3.1, asymptotic convergence of DP policy
evaluation state-values: $\lim_{H \to \infty} \hat{V}^\pi_t(s) = V^\pi_t(s)$. -/
theorem tendsto_dpPolicyEvalV [Fintype S] [Fintype A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (π : Policy S A) (t : ℕ) (s : S) :
    Tendsto (fun H : ℕ ↦ dpPolicyEvalV M π H t s) atTop (𝓝 (stateValue M π t s)) :=
  tendsto_of_bound_mul_maxDiscountProd hM t fun htH _ _ hR hr hΓ_sum hΓ_le ↦
    abs_dpPolicyEvalV_sub_stateValue_le hM.nonnegDiscount hR hr hΓ_sum hΓ_le π htH s

/-! ### Theorem 3.2: Convergence of DP Value Iteration -/

private noncomputable def greedyPolicyDP [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H : ℕ) : Policy S A :=
  deterministicPolicy fun t s ↦ Classical.choose (exists_greedy_action_dpValueIter M H t s)

private lemma dpPolicyEval_greedyPolicyDP_eq [Fintype S] [Fintype A] [Nonempty A]
    (M : NVMDP S A) (H k : ℕ) :
    ∀ t : ℕ, t + k = H →
      (∀ s a, dpPolicyEvalQ M (greedyPolicyDP M H) H t s a = dpValueIterQ M H t s a) ∧
      (∀ s, dpPolicyEvalV M (greedyPolicyDP M H) H t s = dpValueIterV M H t s) := by
  classical
  induction k with
  | zero =>
    intro t ht; have htH : t = H := by omega
    rw [htH]
    exact ⟨fun s a ↦ by simp, fun s ↦ by simp⟩
  | succ k ih =>
    intro t ht; have hlt : t < H := by omega
    obtain ⟨_, ihV⟩ := ih (t + 1) (by omega)
    have hQ : ∀ s a, dpPolicyEvalQ M (greedyPolicyDP M H) H t s a = dpValueIterQ M H t s a := by
      intro s a
      rw [dpPolicyEvalQ_of_lt M (greedyPolicyDP M H) hlt, dpValueIterQ_of_lt M hlt]
      simp_rw [ihV]
    refine ⟨hQ, fun s ↦ ?_⟩
    rw [dpPolicyEvalV_of_lt M (greedyPolicyDP M H) hlt]
    let a0 := Classical.choose (exists_greedy_action_dpValueIter M H t s)
    have ha0 : dpValueIterV M H t s = dpValueIterQ M H t s a0 :=
      Classical.choose_spec (exists_greedy_action_dpValueIter M H t s)
    have hgr_eq : greedyPolicyDP M H t s = PMF.pure a0 := rfl
    have hsum : (∑ a : A, (greedyPolicyDP M H t s a).toReal *
        dpPolicyEvalQ M (greedyPolicyDP M H) H t s a) = dpValueIterQ M H t s a0 := by
      rw [Finset.sum_eq_single a0]
      · rw [hgr_eq, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]; exact hQ s a0
      · intro a _ hne
        rw [hgr_eq, PMF.pure_apply_of_ne a0 a hne, ENNReal.toReal_zero, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ a0))
    exact hsum.trans ha0.symm

private lemma value_le_dpValueIter_add_aux [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) (H k : ℕ) :
    ∀ t : ℕ, t + k = H →
      (∀ s a, actionValue M π t s a ≤
        dpValueIterQ M H t s a + maxDiscountProd M t H * (Γ_B * R_B)) ∧
      (∀ s, stateValue M π t s ≤
        dpValueIterV M H t s + maxDiscountProd M t H * (Γ_B * R_B)) := by
  rcases eq_or_lt_of_le hR with hR0 | hR_pos
  · subst hR0
    have hr0 : ∀ t s a s', M.reward t s a s' = 0 := fun t s a s' ↦ abs_nonpos_iff.1 (hr t s a s')
    intro t ht
    obtain ⟨hQ0, hV0⟩ := dpPolicyEval_eq_zero_of_reward_eq_zero hr0 (greedyPolicyDP M H) H k t ht
    obtain ⟨hQ_eq, hV_eq⟩ := dpPolicyEval_greedyPolicyDP_eq M H k t ht
    refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
    · have hQ_true : actionValue M π t s a = 0 :=
        abs_nonpos_iff.1 (by simpa using abs_actionValue_le hγ le_rfl hr hΓ_sum hΓ_le π t s a)
      simp [← hQ_eq s a, hQ0 s a, hQ_true]
    · have hV_true : stateValue M π t s = 0 :=
        abs_nonpos_iff.1 (by simpa using abs_stateValue_le hγ le_rfl hr hΓ_sum hΓ_le π t s)
      simp [← hV_eq s, hV0 s, hV_true]
  · by_cases hS : Nonempty S
    · have hΓ_bdd := mk_boundedDiscountSum hγ (Classical.arbitrary S) (Classical.arbitrary A)
        hΓ_sum hΓ_le
      have hΓ_pos : 0 < Γ_B :=
        pos_of_boundedDiscountSum hγ (Classical.arbitrary S) (Classical.arbitrary A) hΓ_sum hΓ_le
      have hr_bdd : HasBoundedRewards M := ⟨R_B, hR_pos, hr⟩
      induction k with
      | zero =>
        intro t ht; have htH : t = H := by omega
        rw [htH]
        refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
        · rw [dpValueIterQ_of_ge M le_rfl, maxDiscountProd_self, zero_add, one_mul]
          exact (le_abs_self _).trans (abs_actionValue_le hγ hR hr hΓ_sum hΓ_le π H s a)
        · rw [dpValueIterV_of_ge M le_rfl, maxDiscountProd_self, zero_add, one_mul]
          exact (le_abs_self _).trans (abs_stateValue_le hγ hR hr hΓ_sum hΓ_le π H s)
      | succ k ih =>
        intro t ht; have hlt : t < H := by omega
        obtain ⟨_, ihV⟩ := ih (t + 1) (by omega)
        have hQ_bnd : ∀ s a, actionValue M π t s a ≤
            dpValueIterQ M H t s a + maxDiscountProd M t H * (Γ_B * R_B) := by
          intro s a
          rw [actionValue_eq_avgReward_add_sum hγ hr_bdd hΓ_bdd π t s a, dpValueIterQ_of_lt M hlt]
          have hstep := sum_transition_discount_le hγ
            (mul_nonneg (maxDiscountProd_nonneg hγ (t + 1) H) (mul_nonneg hΓ_pos.le hR))
            (fun s' ↦ sub_le_iff_le_add'.2 (ihV s')) t s a
          have hsum_sub :
              (∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                (stateValue M π (t + 1) s' - dpValueIterV M H (t + 1) s')) =
              (∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                stateValue M π (t + 1) s') -
              (∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
                dpValueIterV M H (t + 1) s') := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
          rw [hsum_sub, ← mul_assoc, ← maxDiscountProd_succ_split M hlt] at hstep
          linarith
        refine ⟨hQ_bnd, fun s ↦ ?_⟩
        rw [stateValue_eq_sum_actionValue hγ hr_bdd hΓ_bdd π t s]
        exact sum_policy_le (π t s) fun a ↦
          (hQ_bnd s a).trans (add_le_add_left (dpValueIterQ_le_dpValueIterV M H t s a) _)
    · intro _ _
      exact ⟨fun s _ ↦ False.elim (hS ⟨s⟩), fun s ↦ False.elim (hS ⟨s⟩)⟩

private lemma abs_sub_sSup_range_le {α : Type*} [Nonempty α]
    {f : α → ℝ} {v B C : ℝ} (hbdd : ∀ x, f x ≤ C)
    (hw : ∃ x, |v - f x| ≤ B) (hub : ∀ x, f x ≤ v + B) :
    |v - sSup (Set.range f)| ≤ B := by
  have hne : (Set.range f).Nonempty := ⟨_, ⟨Classical.arbitrary α, rfl⟩⟩
  have hB : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hbdd x⟩
  rcases hw with ⟨x₀, hx₀⟩
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := (abs_sub_le_iff.1 hx₀).1
    have h2 : f x₀ ≤ sSup (Set.range f) := le_csSup hB ⟨x₀, rfl⟩
    linarith
  · have hle : sSup (Set.range f) ≤ v + B := csSup_le hne (by rintro _ ⟨x, rfl⟩; exact hub x)
    linarith

/-- Theorem 3.2, non-asymptotic action-value error bound
for `t ≤ H`:
$$|\hat{Q}^*_t(s, a) - Q^*_t(s, a)| \le \Bigl(\prod_{j=t+1}^H \max_{\bar{s},\bar{a},\bar{s}'}
\gamma_j(\bar{s},\bar{a},\bar{s}')\Bigr) \Gamma_B R_B.$$ -/
theorem abs_dpValueIterQ_sub_sSup_actionValue_le [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {t H : ℕ} (htH : t ≤ H) (s : S) (a : A) :
    |dpValueIterQ M H t s a - sSup (Set.range fun π : Policy S A ↦ actionValue M π t s a)| ≤
      maxDiscountProd M t H * (Γ_B * R_B) :=
  abs_sub_sSup_range_le
    (fun π ↦ (le_abs_self _).trans (abs_actionValue_le hγ hR hr hΓ_sum hΓ_le π t s a))
    ⟨greedyPolicyDP M H, by
      rw [← (dpPolicyEval_greedyPolicyDP_eq M H (H - t) t (by omega)).1 s a]
      exact abs_dpPolicyEvalQ_sub_actionValue_le hγ hR hr hΓ_sum hΓ_le
        (greedyPolicyDP M H) htH s a⟩
    (fun π ↦ (value_le_dpValueIter_add_aux hγ hR hr hΓ_sum hΓ_le π H (H - t) t (by omega)).1 s a)

/-- Theorem 3.2, non-asymptotic state-value error bound
for `t ≤ H`:
$$|\hat{V}^*_t(s) - V^*_t(s)| \le \Bigl(\prod_{j=t+1}^H \max_{\bar{s},\bar{a},\bar{s}'}
\gamma_j(\bar{s},\bar{a},\bar{s}')\Bigr) \Gamma_B R_B.$$ -/
theorem abs_dpValueIterV_sub_sSup_stateValue_le [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {t H : ℕ} (htH : t ≤ H) (s : S) :
    |dpValueIterV M H t s - sSup (Set.range fun π : Policy S A ↦ stateValue M π t s)| ≤
      maxDiscountProd M t H * (Γ_B * R_B) :=
  abs_sub_sSup_range_le
    (fun π ↦ (le_abs_self _).trans (abs_stateValue_le hγ hR hr hΓ_sum hΓ_le π t s))
    ⟨greedyPolicyDP M H, by
      rw [← (dpPolicyEval_greedyPolicyDP_eq M H (H - t) t (by omega)).2 s]
      exact abs_dpPolicyEvalV_sub_stateValue_le hγ hR hr hΓ_sum hΓ_le
        (greedyPolicyDP M H) htH s⟩
    (fun π ↦ (value_le_dpValueIter_add_aux hγ hR hr hΓ_sum hΓ_le π H (H - t) t (by omega)).2 s)

/-- Theorem 3.2, asymptotic convergence of DP value
iteration action-values: $\lim_{H \to \infty} \hat{Q}^*_t(s, a) = Q^*_t(s, a)$. -/
theorem tendsto_dpValueIterQ [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) (a : A) :
    Tendsto (fun H : ℕ ↦ dpValueIterQ M H t s a) atTop
      (𝓝 (sSup (Set.range fun π : Policy S A ↦ actionValue M π t s a))) :=
  tendsto_of_bound_mul_maxDiscountProd hM t fun htH _ _ hR hr hΓ_sum hΓ_le ↦
    abs_dpValueIterQ_sub_sSup_actionValue_le hM.nonnegDiscount hR hr hΓ_sum hΓ_le htH s a

/-- Theorem 3.2, asymptotic convergence of DP value
iteration state-values: $\lim_{H \to \infty} \hat{V}^*_t(s) = V^*_t(s)$. -/
theorem tendsto_dpValueIterV [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) :
    Tendsto (fun H : ℕ ↦ dpValueIterV M H t s) atTop
      (𝓝 (sSup (Set.range fun π : Policy S A ↦ stateValue M π t s))) :=
  tendsto_of_bound_mul_maxDiscountProd hM t fun htH _ _ hR hr hΓ_sum hΓ_le ↦
    abs_dpValueIterV_sub_sSup_stateValue_le hM.nonnegDiscount hR hr hΓ_sum hΓ_le htH s

/-- Theorem 3.2, non-asymptotic action-value error bound
for `t ≤ H` in terms of `optimalActionValue`. -/
theorem abs_dpValueIterQ_sub_optimalActionValue_le [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ),
      Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {t H : ℕ} (htH : t ≤ H) (s : S) (a : A) :
    |dpValueIterQ M H t s a - optimalActionValue M t s a| ≤
      maxDiscountProd M t H * (Γ_B * R_B) := by
  rw [optimalActionValue_def]
  exact abs_dpValueIterQ_sub_sSup_actionValue_le hγ hR hr hΓ_sum hΓ_le htH s a

/-- Theorem 3.2, non-asymptotic state-value error bound
for `t ≤ H` in terms of `optimalStateValue`. -/
theorem abs_dpValueIterV_sub_optimalStateValue_le [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ),
      Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {t H : ℕ} (htH : t ≤ H) (s : S) :
    |dpValueIterV M H t s - optimalStateValue M t s| ≤
      maxDiscountProd M t H * (Γ_B * R_B) := by
  rw [optimalStateValue_def]
  exact abs_dpValueIterV_sub_sSup_stateValue_le hγ hR hr hΓ_sum hΓ_le htH s

/-- Theorem 3.2, asymptotic convergence of DP value
iteration action-values to `optimalActionValue`:
$\lim_{H \to \infty} \hat{Q}^*_t(s, a) = Q^*_t(s, a)$. -/
theorem tendsto_dpValueIterQ_optimalActionValue [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) (a : A) :
    Tendsto (fun H : ℕ ↦ dpValueIterQ M H t s a) atTop (𝓝 (optimalActionValue M t s a)) := by
  rw [optimalActionValue_def]
  exact tendsto_dpValueIterQ hM t s a

/-- Theorem 3.2, asymptotic convergence of DP value
iteration state-values to `optimalStateValue`:
$\lim_{H \to \infty} \hat{V}^*_t(s) = V^*_t(s)$. -/
theorem tendsto_dpValueIterV_optimalStateValue [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) :
    Tendsto (fun H : ℕ ↦ dpValueIterV M H t s) atTop (𝓝 (optimalStateValue M t s)) := by
  rw [optimalStateValue_def]
  exact tendsto_dpValueIterV hM t s

private lemma discountedReturn_truncateRewardsNVMDP_of_ge (M : NVMDP S A)
    {H t : ℕ} (h : H ≤ t) (traj : ℕ → S × A) :
    discountedReturn (truncateRewardsNVMDP M H) traj t = 0 := by
  rw [discountedReturn_def, tsum_congr fun i ↦ by
    rw [truncateRewardsNVMDP_reward_of_ge M (by omega : H ≤ t + i), mul_zero]]
  exact tsum_zero

/-- For `t ≥ H`, the action-value of any policy in `truncateRewardsNVMDP M H` vanishes. -/
theorem actionValue_truncateRewardsNVMDP_of_ge (M : NVMDP S A) (π : Policy S A)
    {H t : ℕ} (h : H ≤ t) (s : S) (a : A) :
    actionValue (truncateRewardsNVMDP M H) π t s a = 0 := by
  have hfn : (fun ω : TrajSpace S A ↦ discountedReturn (truncateRewardsNVMDP M H) (↑ω) t) =
      fun _ ↦ 0 := funext fun ω ↦ discountedReturn_truncateRewardsNVMDP_of_ge M h ↑ω
  rw [actionValue_def, hfn]; exact integral_zero _ _

/-- For `t ≥ H`, the state-value of any policy in `truncateRewardsNVMDP M H` vanishes. -/
theorem stateValue_truncateRewardsNVMDP_of_ge (M : NVMDP S A) (π : Policy S A)
    {H t : ℕ} (h : H ≤ t) (s : S) :
    stateValue (truncateRewardsNVMDP M H) π t s = 0 := by
  have hfn : (fun ω : TrajSpace S A ↦ discountedReturn (truncateRewardsNVMDP M H) (↑ω) t) =
      fun _ ↦ 0 := funext fun ω ↦ discountedReturn_truncateRewardsNVMDP_of_ge M h ↑ω
  rw [stateValue_def, hfn]; exact integral_zero _ _

private lemma truncateRewards_dp_aux [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (H k : ℕ) :
    ∀ t : ℕ, t + k = H →
      (∀ (π : Policy S A) (s : S) (a : A),
        dpPolicyEvalQ M π H t s a = actionValue (truncateRewardsNVMDP M H) π t s a) ∧
      (∀ (π : Policy S A) (s : S),
        dpPolicyEvalV M π H t s = stateValue (truncateRewardsNVMDP M H) π t s) ∧
      (∀ (π : Policy S A) (s : S) (a : A),
        actionValue (truncateRewardsNVMDP M H) π t s a ≤ dpValueIterQ M H t s a) ∧
      (∀ (π : Policy S A) (s : S),
        stateValue (truncateRewardsNVMDP M H) π t s ≤ dpValueIterV M H t s) := by
  have hγ' : HasNonnegDiscount (truncateRewardsNVMDP M H) := hγ
  have hr' := hasBoundedRewards_truncateRewardsNVMDP hr H
  induction k with
  | zero =>
    intro t ht; have htH : t = H := by omega
    rw [htH]
    exact ⟨fun π s a ↦ by simp [actionValue_truncateRewardsNVMDP_of_ge],
      fun π s ↦ by simp [stateValue_truncateRewardsNVMDP_of_ge],
      fun π s a ↦ by simp [actionValue_truncateRewardsNVMDP_of_ge],
      fun π s ↦ by simp [stateValue_truncateRewardsNVMDP_of_ge]⟩
  | succ k ih =>
    intro t ht; have hlt : t < H := by omega
    obtain ⟨_, ihPEV, _, ihVIV⟩ := ih (t + 1) (by omega)
    have hPEQ : ∀ π s a,
        dpPolicyEvalQ M π H t s a = actionValue (truncateRewardsNVMDP M H) π t s a := by
      intro π s a
      rw [dpPolicyEvalQ_of_lt M π hlt, actionValue_eq_avgReward_add_sum hγ' hr' hΓ π t s a,
        avgReward_truncateRewardsNVMDP_of_lt M hlt]
      simp_rw [truncateRewardsNVMDP_transition, truncateRewardsNVMDP_discount, ihPEV]
    have hPEV : ∀ π s,
        dpPolicyEvalV M π H t s = stateValue (truncateRewardsNVMDP M H) π t s := by
      intro π s
      rw [dpPolicyEvalV_of_lt M π hlt, stateValue_eq_sum_actionValue hγ' hr' hΓ π t s]
      simp_rw [hPEQ]
    have hVIQ : ∀ π s a,
        actionValue (truncateRewardsNVMDP M H) π t s a ≤ dpValueIterQ M H t s a := by
      intro π s a
      rw [actionValue_eq_avgReward_add_sum hγ' hr' hΓ π t s a,
        avgReward_truncateRewardsNVMDP_of_lt M hlt, dpValueIterQ_of_lt M hlt]
      exact add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (ihVIV π s') (mul_nonneg ENNReal.toReal_nonneg (hγ t s a s'))) _
    refine ⟨hPEQ, hPEV, hVIQ, fun π s ↦ ?_⟩
    rw [stateValue_eq_sum_actionValue hγ' hr' hΓ π t s]
    exact sum_policy_le (π t s) fun a ↦
      (hVIQ π s a).trans (dpValueIterQ_le_dpValueIterV M H t s a)

private lemma eq_sSup_range_of_witness_and_upper {α : Type*} [Nonempty α]
    {f : α → ℝ} {v C : ℝ} (hbdd : ∀ x, f x ≤ C) (hw : ∃ x, f x = v)
    (hub : ∀ x, f x ≤ v) : v = sSup (Set.range f) :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (abs_sub_sSup_range_le hbdd
    (hw.imp fun _ hx ↦ by simp [hx]) (fun x ↦ by simpa using hub x)))

/-- Exact action-value optimality of Algorithm 2 on the horizon-`H` reward-truncated NVMDP
`truncateRewardsNVMDP M H` (`MDP-1`): `dpValueIterQ M H t s a` equals the optimal action-value of
`truncateRewardsNVMDP M H` for every `t : ℕ`, `s : S`, and `a : A`. -/
theorem dpValueIterQ_eq_sSup_truncateRewards [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (H t : ℕ) (s : S) (a : A) :
    dpValueIterQ M H t s a =
      sSup (Set.range fun π : Policy S A ↦ actionValue (truncateRewardsNVMDP M H) π t s a) := by
  have hγ' : HasNonnegDiscount (truncateRewardsNVMDP M H) := hγ
  rcases hasBoundedRewards_truncateRewardsNVMDP hr H with ⟨R_B, hR, hr_le⟩
  rcases hΓ with ⟨Γ_B, hΓ_pos, hΓ_sum⟩
  have hbdd : ∀ π : Policy S A, actionValue (truncateRewardsNVMDP M H) π t s a ≤ Γ_B * R_B :=
    fun π ↦ (le_abs_self _).trans (abs_actionValue_le hγ' hR.le hr_le
      (fun tr m ↦ (hΓ_sum tr m).1) (fun tr m ↦ (hΓ_sum tr m).2) π t s a)
  rcases le_or_gt t H with hle | hgt
  · obtain ⟨hPEQ, _, hVIQ, _⟩ :=
      truncateRewards_dp_aux hγ hr ⟨Γ_B, hΓ_pos, hΓ_sum⟩ H (H - t) t (by omega)
    refine eq_sSup_range_of_witness_and_upper hbdd ⟨greedyPolicyDP M H, ?_⟩ (hVIQ · s a)
    rw [← hPEQ, (dpPolicyEval_greedyPolicyDP_eq M H (H - t) t (by omega)).1 s a]
  · rw [dpValueIterQ_of_ge M hgt.le]
    exact eq_sSup_range_of_witness_and_upper hbdd
      ⟨greedyPolicyDP M H, actionValue_truncateRewardsNVMDP_of_ge M _ hgt.le s a⟩
      (fun π ↦ (actionValue_truncateRewardsNVMDP_of_ge M π hgt.le s a).le)

/-- Exact state-value optimality of Algorithm 2 on the horizon-`H` reward-truncated NVMDP
`truncateRewardsNVMDP M H` (`MDP-1`): `dpValueIterV M H t s` equals the optimal state-value of
`truncateRewardsNVMDP M H` for every `t : ℕ` and `s : S`. -/
theorem dpValueIterV_eq_sSup_truncateRewards [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (H t : ℕ) (s : S) :
    dpValueIterV M H t s =
      sSup (Set.range fun π : Policy S A ↦ stateValue (truncateRewardsNVMDP M H) π t s) := by
  have hγ' : HasNonnegDiscount (truncateRewardsNVMDP M H) := hγ
  rcases hasBoundedRewards_truncateRewardsNVMDP hr H with ⟨R_B, hR, hr_le⟩
  rcases hΓ with ⟨Γ_B, hΓ_pos, hΓ_sum⟩
  have hbdd : ∀ π : Policy S A, stateValue (truncateRewardsNVMDP M H) π t s ≤ Γ_B * R_B :=
    fun π ↦ (le_abs_self _).trans (abs_stateValue_le hγ' hR.le hr_le
      (fun tr m ↦ (hΓ_sum tr m).1) (fun tr m ↦ (hΓ_sum tr m).2) π t s)
  rcases le_or_gt t H with hle | hgt
  · obtain ⟨_, hPEV, _, hVIV⟩ :=
      truncateRewards_dp_aux hγ hr ⟨Γ_B, hΓ_pos, hΓ_sum⟩ H (H - t) t (by omega)
    refine eq_sSup_range_of_witness_and_upper hbdd ⟨greedyPolicyDP M H, ?_⟩ (hVIV · s)
    rw [← hPEV, (dpPolicyEval_greedyPolicyDP_eq M H (H - t) t (by omega)).2 s]
  · rw [dpValueIterV_of_ge M hgt.le]
    exact eq_sSup_range_of_witness_and_upper hbdd
      ⟨greedyPolicyDP M H, stateValue_truncateRewardsNVMDP_of_ge M _ hgt.le s⟩
      (fun π ↦ (stateValue_truncateRewardsNVMDP_of_ge M π hgt.le s).le)

/-- Exact action-value optimality of Algorithm 2 on the horizon-`H` reward-truncated NVMDP
`truncateRewardsNVMDP M H` (`MDP-1`) expressed via `optimalActionValue`. -/
theorem dpValueIterQ_eq_optimalActionValue_truncateRewards [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (H t : ℕ) (s : S) (a : A) :
    dpValueIterQ M H t s a = optimalActionValue (truncateRewardsNVMDP M H) t s a := by
  rw [optimalActionValue_def]
  exact dpValueIterQ_eq_sSup_truncateRewards hγ hr hΓ H t s a

/-- Exact state-value optimality of Algorithm 2 on the horizon-`H` reward-truncated NVMDP
`truncateRewardsNVMDP M H` (`MDP-1`) expressed via `optimalStateValue`. -/
theorem dpValueIterV_eq_optimalStateValue_truncateRewards [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (H t : ℕ) (s : S) :
    dpValueIterV M H t s = optimalStateValue (truncateRewardsNVMDP M H) t s := by
  rw [optimalStateValue_def]
  exact dpValueIterV_eq_sSup_truncateRewards hγ hr hΓ H t s

end DynamicProgramming

end Papers.arxiv_2511_17598
