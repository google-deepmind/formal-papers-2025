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

public import Papers.arxiv_2511_17598.ValueFunctions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Optimal Value Functions, Bellman Optimality, Policy Improvement, and Special Cases

This module formalizes Lemma 2.3, Section 2.3, Section 2.4, and Section 2.5 of Zhizuo Chen and
Theodore T. Allen,
*Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Optimal value functions and optimality predicates**: `optimalStateValue` ($V^*_t(s)$),
   `optimalActionValue` ($Q^*_t(s, a)$), `IsOptimalPolicy`, uniform value bounds
   (`abs_optimalStateValue_le`, `abs_optimalActionValue_le`), and unconditional time-shift
   invariance (`optimalStateValue_shift`, `optimalActionValue_shift`).
2. **Value consistency under eventual policy agreement (Lemma 2.3)**:
   `actionValue_eq_of_policy_eq_ge` and `stateValue_eq_of_policy_eq_ge`.
3. **Existence of deterministic optimal policies and Bellman optimality equations (Theorem 2.4;
Corollary 2.5; Theorem 2.6)**: `exists_deterministic_optimalPolicy`,
   `optimalStateValue_eq_max_optimalActionValue`, `bellman_of_isOptimalPolicy`,
   `actionValue_eq_optimalActionValue_iff_bellman`, and `isOptimalPolicy_iff_bellman`.
4. **Potential-based reward shaping (Corollary 2.7)**:
   `shapedNVMDP`, regularity preservation `isRegularNVMDP_shapedNVMDP_of_boundedRewards` and
   `isRegularNVMDP_shapedNVMDP`, value shifts (`actionValue_shapedNVMDP_of_tendsto_zero`,
   `stateValue_shapedNVMDP_of_tendsto_zero`, `actionValue_shapedNVMDP`, `stateValue_shapedNVMDP`),
   optimal-policy invariance (`isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero`,
   `isOptimalPolicy_shapedNVMDP_iff`), and the counterexample
   `exists_counterexample_rewardShaping_unbounded` showing necessity of boundary decay.
5. **Policy improvement theorem (Section 2.4, Theorem 2.8)**:
   `policy_improvement_stateValue` and `policy_improvement_actionValue`.
6. **Classic stationary MDPs and finite-horizon MDPs (Section 2.5, Theorem 2.9, and
`\label{sec:spcl-cases-nvmdp}`)**:
   `optimalStateValue_eq_of_stationary`, `optimalActionValue_eq_of_stationary`,
   `isOptimalPolicy_stationaryPolicy_of_stationary`,
   `isOptimalPolicy_stationaryPolicy_of_stationary_of_finite`,
   `exists_stationary_optimalPolicy_of_stationary_of_finite`,
   `isRegularNVMDP_of_discount_zero_ge`, `isRegularNVMDP_of_discount_zero_ge_of_finite`,
   `actionValue_eq_avgReward_of_discount_zero_ge`, `stateValue_eq_zero_of_reward_zero_ge`,
   `discountedReturn_eq_sum_Ico_of_discount_zero_ge`,
   `discountedReturn_eq_sum_Ico_of_reward_zero_ge`,
   `discountedReturn_eq_of_finiteHorizon_equiv`, `stateValue_eq_of_finiteHorizon_equiv`, and
   `actionValue_eq_of_finiteHorizon_equiv`.

## Main declarations

* **Optimal values & optimality**: `optimalStateValue`, `optimalActionValue`, `IsOptimalPolicy`,
  `stateValue_le_optimalStateValue`, `actionValue_le_optimalActionValue`,
  `abs_optimalStateValue_le`, `abs_optimalActionValue_le`, `optimalStateValue_shift`,
  `optimalActionValue_shift`.
* **Lemma 2.3**: `actionValue_eq_of_policy_eq_ge`, `stateValue_eq_of_policy_eq_ge`.
* **Theorem 2.4, Corollary 2.5 & Theorem 2.6**: `exists_deterministic_optimalPolicy`,
  `optimalActionValue_le_optimalStateValue`, `optimalStateValue_eq_max_optimalActionValue`,
  `bellman_of_isOptimalPolicy`, `actionValue_eq_optimalActionValue_iff_bellman`,
  `isOptimalPolicy_iff_bellman`.
* **Corollary 2.7**: `shapedNVMDP`, `isRegularNVMDP_shapedNVMDP_of_boundedRewards`,
  `actionValue_shapedNVMDP_of_tendsto_zero`, `stateValue_shapedNVMDP_of_tendsto_zero`,
  `isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero`, `isRegularNVMDP_shapedNVMDP`,
  `actionValue_shapedNVMDP`, `stateValue_shapedNVMDP`, `isOptimalPolicy_shapedNVMDP_iff`,
  `exists_counterexample_rewardShaping_unbounded`.
* **Section 2.4 (Theorem 2.8)**: `policy_improvement_stateValue`,
  `policy_improvement_actionValue`.
* **Section 2.5 (Theorem 2.9 & finite-horizon MDPs)**: `optimalStateValue_eq_of_stationary`,
  `optimalActionValue_eq_of_stationary`, `isOptimalPolicy_stationaryPolicy_of_stationary`,
  `isOptimalPolicy_stationaryPolicy_of_stationary_of_finite`,
  `exists_stationary_optimalPolicy_of_stationary_of_finite`,
  `isRegularNVMDP_of_discount_zero_ge`, `isRegularNVMDP_of_discount_zero_ge_of_finite`,
  `actionValue_eq_avgReward_of_discount_zero_ge`, `stateValue_eq_zero_of_reward_zero_ge`,
  `discountedReturn_eq_sum_Ico_of_discount_zero_ge`,
  `discountedReturn_eq_sum_Ico_of_reward_zero_ge`,
  `discountedReturn_eq_of_finiteHorizon_equiv`, `stateValue_eq_of_finiteHorizon_equiv`,
  `actionValue_eq_of_finiteHorizon_equiv`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`):
  * `\label{thm:val-cns-nvmdp}`: `actionValue_eq_of_policy_eq_ge`, `stateValue_eq_of_policy_eq_ge`.
  * `\label{thm:optim-pol-nvmdp}`: `optimalStateValue`, `optimalActionValue`, `IsOptimalPolicy`,
    `exists_deterministic_optimalPolicy`.
  * `\label{thm:optim-sv-av-relp}`:
    `optimalStateValue_eq_max_optimalActionValue`.
  * `\label{thm:bellman-nvmdp}`: `bellman_of_isOptimalPolicy`,
    `actionValue_eq_optimalActionValue_iff_bellman`, `isOptimalPolicy_iff_bellman`.
  * `\label{thm:reward-shaping-nvmdp}`: `shapedNVMDP`,
    `isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero`, `isOptimalPolicy_shapedNVMDP_iff`,
    `exists_counterexample_rewardShaping_unbounded`.
  * `\label{sec:pol-imprv}`, `\label{thm:pol-imprv-nvmdp}`: `policy_improvement_stateValue`,
    `policy_improvement_actionValue`.
  * `\label{thm:station-nvmdp-is-classic}`: `optimalStateValue_eq_of_stationary`,
    `optimalActionValue_eq_of_stationary`, `isOptimalPolicy_stationaryPolicy_of_stationary`,
    `isOptimalPolicy_stationaryPolicy_of_stationary_of_finite`,
    `exists_stationary_optimalPolicy_of_stationary_of_finite`.
  * `\label{sec:spcl-cases-nvmdp}`: `isRegularNVMDP_of_discount_zero_ge`,
    `isRegularNVMDP_of_discount_zero_ge_of_finite`,
    `actionValue_eq_avgReward_of_discount_zero_ge`, `stateValue_eq_zero_of_reward_zero_ge`,
    `discountedReturn_eq_sum_Ico_of_discount_zero_ge`,
    `discountedReturn_eq_sum_Ico_of_reward_zero_ge`,
    `discountedReturn_eq_of_finiteHorizon_equiv`, `stateValue_eq_of_finiteHorizon_equiv`,
    `actionValue_eq_of_finiteHorizon_equiv`.

## Formalization notes

* **Corollary 2.7 (`\label{thm:reward-shaping-nvmdp}`,
  `NVMDP.tex:605–611`, `arXiv:2511.17598v2`)**:
  The statement assumes only that the shaped rewards $\widetilde{r}_t(s, a, s')$ are bounded in
  absolute value, omitting a growth or boundary-decay condition on the potential $\Phi_t(s)$.
  In the proof, applying Theorem 2.6(2) to $Q^{\pi^*}_t(s, a) - \Phi_t(s)$ requires
  $\lim_{m \to \infty} (\prod_{j=t+1}^m \max_{s,a,s'} \gamma_j(s,a,s')) \sup_{s'} |\Phi_m(s')| = 0$
  (which holds automatically when $\Phi$ is uniformly bounded). Without such a boundary-decay
  hypothesis, the conclusion fails even when both the original and shaped NVMDPs satisfy all four
  regularity assumptions: `exists_counterexample_rewardShaping_unbounded` constructs a two-state,
  two-action regular NVMDP with $r \equiv 0$, $\gamma \in [0, 1/2]$, and $\Phi_t(s) = 2^t$ whose
  shaped rewards lie in $\{0, -1\}$, yet the constant policy selecting `false` is optimal under $r$
  and strictly suboptimal under $\widetilde{r}$. `isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero`
  (and its uniformly bounded specialization `isOptimalPolicy_shapedNVMDP_iff`) formalizes the
  repaired statement under the boundary-decay assumption; see
  `Papers/arxiv_2511_17598/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2511_17598

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section Optimality

variable {S A : Type*}

/-! ### Private PMF, discount, and supremum helpers -/

private lemma pmf_summable_toReal'' {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_eq_one'' {α : Type*} (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  have h1 : ENNReal.ofReal (∑' a, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal'' p)]
    simp [ENNReal.ofReal_toReal (p.apply_ne_top _), p.tsum_coe]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma pmf_summable_toReal_mul'' {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : Summable (fun a ↦ (p a).toReal * f a) := by
  refine Summable.of_norm_bounded ((pmf_summable_toReal'' p).mul_right C) fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg

private lemma pmf_tsum_toReal_mul_le'' {α : Type*} (p : PMF α) {f : α → ℝ} {C B : ℝ}
    (hb : ∀ a, |f a| ≤ B) (hf : ∀ a, f a ≤ C) : ∑' a, (p a).toReal * f a ≤ C :=
  ((pmf_summable_toReal_mul'' p hb).tsum_le_tsum
    (fun a ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg)
    ((pmf_summable_toReal'' p).mul_right C)).trans_eq
    (by rw [tsum_mul_right, pmf_tsum_toReal_eq_one'' p, one_mul])

private lemma pmf_abs_tsum_toReal_mul_le'' {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |∑' a, (p a).toReal * f a| ≤ C := by
  have hb : ∀ a, ‖(p a).toReal * f a‖ ≤ (p a).toReal * C := fun a ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
  have h1 := tsum_of_norm_bounded ((pmf_summable_toReal'' p).mul_right C).hasSum hb
  rw [Real.norm_eq_abs, tsum_mul_right, pmf_tsum_toReal_eq_one'' p, one_mul] at h1; exact h1

private lemma pmf_sum_toReal_mul_le'' {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, f a ≤ C) : ∑ a : α, (p a).toReal * f a ≤ C := by
  have h1 := pmf_tsum_toReal_eq_one'' p; rw [tsum_fintype] at h1
  calc ∑ a : α, (p a).toReal * f a
    _ ≤ ∑ a : α, (p a).toReal * C :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, h1, one_mul]

private lemma pmf_abs_sum_toReal_mul_le'' {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |∑ a : α, (p a).toReal * f a| ≤ C := by
  have h := pmf_abs_tsum_toReal_mul_le'' p hf; rwa [tsum_fintype] at h

private lemma stateValue_of_pure_eq {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {π : Policy S A} {t : ℕ} {s : S} {a : A} (hπ : π t s = PMF.pure a) :
    stateValue M π t s = actionValue M π t s a := by
  classical
  rw [stateValue_eq_tsum_actionValue hγ hr hΓ π t s, hπ, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [PMF.pure_apply, ha']

private lemma discount_le_of_boundedDiscountSum' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) (a : A) (s' : S) : M.discount t s a s' ≤ Classical.choose hΓ := by
  have hΓ_spec := Classical.choose_spec hΓ
  let traj : ℕ → S × A := fun n ↦ if n ≤ t then (s, a) else (s', a)
  have h1 := (hΓ_spec.2 traj t).1.sum_le_tsum (Finset.range 2)
    (fun i _ ↦ discountProd_nonneg hγ traj t (t + i))
  rw [Finset.sum_range_succ, Finset.sum_range_one, discountProd_succ_left] at h1
  simp only [Nat.add_zero, discountProd_self, traj, le_rfl, ↓reduceIte,
    Nat.not_succ_le_self] at h1
  linarith [h1.trans (hΓ_spec.2 traj t).2]

private lemma discount_le_maxDiscount_of_boundedDiscountSum {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) (a : A) (s' : S) : M.discount t s a s' ≤ maxDiscount M t :=
  discount_le_maxDiscount
    ⟨Classical.choose hΓ,
      fun _ ⟨p, hp⟩ ↦ hp ▸ discount_le_of_boundedDiscountSum' hγ hΓ t p.1 p.2.1 p.2.2⟩
    s a s'

private lemma summable_transition_discount_mul {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) (a : A) {f : S → ℝ} {B : ℝ} (hf : ∀ s', |f s'| ≤ B) :
    Summable (fun s' : S ↦ (M.transition t s a s').toReal * M.discount t s a s' * f s') := by
  simp_rw [mul_assoc]
  refine pmf_summable_toReal_mul'' (M.transition t s a) (C := Classical.choose hΓ * B) fun s' ↦ ?_
  rw [abs_mul, abs_of_nonneg (hγ t s a s')]
  exact mul_le_mul (discount_le_of_boundedDiscountSum' hγ hΓ t s a s') (hf s')
    (abs_nonneg _) (Classical.choose_spec hΓ).1.le

private lemma tendsto_maxDiscountProd_mul_const_zero {M : NVMDP S A}
    (hM : IsRegularNVMDP M) (t : ℕ) (C : ℝ) :
    Tendsto (fun m : ℕ ↦ maxDiscountProd M t (t + m) * C) atTop (𝓝 0) := by
  have hadd : Tendsto (fun m : ℕ ↦ t + m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  simpa using ((hM.vanishingDiscountProd t).comp hadd).mul_const C

private lemma abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun a ↦ |f a - g a|) := by
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (Finset.sup'_le hs _ fun a ha ↦ ?_),
    sub_le_iff_le_add'.2 (Finset.sup'_le hs _ fun a ha ↦ ?_)⟩
  · have h1 := (le_abs_self (f a - g a)).trans (Finset.le_sup' (fun x ↦ |f x - g x|) ha)
    linarith [Finset.le_sup' g ha]
  · have h1 := (le_abs_self (g a - f a)).trans
      (by simpa [abs_sub_comm] using Finset.le_sup' (fun x ↦ |f x - g x|) ha)
    linarith [Finset.le_sup' f ha]

private lemma abs_sSup_range_le {ι : Type*} (f : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) : |sSup (Set.range f)| ≤ C := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hbdd : BddAbove (Set.range f) :=
      ⟨C, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hf i)⟩
    exact abs_le.2 ⟨(neg_le_of_abs_le (hf i₀)).trans (le_csSup hbdd ⟨i₀, rfl⟩),
      Real.sSup_le (fun _ ⟨i, hi⟩ ↦ hi ▸ (le_abs_self _).trans (hf i)) hC⟩
  · rw [Set.range_eq_empty_iff.2 (not_nonempty_iff.1 hne), Real.sSup_empty, abs_zero]; exact hC

private lemma sSup_range_sub_const {ι : Type*} [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (hbdd : BddAbove (Set.range f)) :
    sSup (Set.range fun i ↦ f i - c) = sSup (Set.range f) - c := by
  have hset : (Set.range fun i ↦ f i - c) = (fun x ↦ x - c) '' Set.range f := by ext y; simp
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hbdd' : BddAbove ((fun x ↦ x - c) '' Set.range f) := ⟨sSup (Set.range f) - c, by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact sub_le_sub_right (le_csSup hbdd ⟨i, rfl⟩) c⟩
  rw [hset]
  refine le_antisymm (csSup_le (hne.image _) ?_) (sub_le_iff_le_add.2 (csSup_le hne ?_))
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact sub_le_sub_right (le_csSup hbdd ⟨i, rfl⟩) c
  · rintro _ ⟨i, rfl⟩; linarith [le_csSup hbdd' ⟨f i, ⟨i, rfl⟩, rfl⟩]

private lemma range_shiftPolicy_eq {α : Type*} (k : ℕ) (f g : Policy S A → α)
    (hfg : ∀ π : Policy S A, g (shiftPolicy π k) = f π) : Set.range g = Set.range f := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨π, rfl⟩; exact ⟨shiftPolicy π k, hfg π⟩)
  rintro _ ⟨π', rfl⟩
  let π : Policy S A := fun n u ↦ π' (n - k) u
  have hsh : shiftPolicy π k = π' := by funext m u; simp [π, shiftPolicy_apply]
  exact ⟨π, by rw [← hfg π, hsh]⟩

private lemma actionValue_le_of_stateValue_next_le {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {π π' : Policy S A} {t : ℕ}
    (hV : ∀ s', stateValue M π (t + 1) s' ≤ stateValue M π' (t + 1) s')
    (s : S) (a : A) : actionValue M π t s a ≤ actionValue M π' t s a := by
  rcases hM.exists_value_bound with ⟨V_B, _, hVbnd, _, _⟩
  rw [actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π t s a,
    actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π' t s a]
  have hsum (ρ : Policy S A) := summable_transition_discount_mul
    hM.nonnegDiscount hM.boundedDiscountSum t s a (hVbnd ρ (t + 1))
  exact add_le_add le_rfl ((hsum π).tsum_le_tsum (fun s' ↦ mul_le_mul_of_nonneg_left (hV s')
    (mul_nonneg ENNReal.toReal_nonneg (hM.nonnegDiscount t s a s'))) (hsum π'))

/-! ### Optimal value functions and optimality predicates -/

/-- Optimal state-value function $V^*_t(s) = \sup_{\pi \in \Pi} V^\pi_t(s)$ at time `t` and state
`s`. -/
noncomputable def optimalStateValue (M : NVMDP S A) (t : ℕ) (s : S) : ℝ :=
  sSup (Set.range fun π : Policy S A ↦ stateValue M π t s)

/-- Definitional unfolding of `optimalStateValue`. -/
theorem optimalStateValue_def (M : NVMDP S A) (t : ℕ) (s : S) :
    optimalStateValue M t s = sSup (Set.range fun π : Policy S A ↦ stateValue M π t s) := rfl

/-- Optimal action-value function $Q^*_t(s, a) = \sup_{\pi \in \Pi} Q^\pi_t(s, a)$ at time `t`
for state-action pair `(s, a)`. -/
noncomputable def optimalActionValue (M : NVMDP S A) (t : ℕ) (s : S) (a : A) : ℝ :=
  sSup (Set.range fun π : Policy S A ↦ actionValue M π t s a)

/-- Definitional unfolding of `optimalActionValue`. -/
theorem optimalActionValue_def (M : NVMDP S A) (t : ℕ) (s : S) (a : A) :
    optimalActionValue M t s a =
      sSup (Set.range fun π : Policy S A ↦ actionValue M π t s a) := rfl

/-- A policy `π` is optimal for an NVMDP `M` if it attains both the optimal state-values
$V^\pi_t(s) = V^*_t(s)$ and the optimal action-values $Q^\pi_t(s, a) = Q^*_t(s, a)$ at all times,
states, and actions. -/
def IsOptimalPolicy (M : NVMDP S A) (π : Policy S A) : Prop :=
  (∀ t s, stateValue M π t s = optimalStateValue M t s) ∧
  (∀ t s a, actionValue M π t s a = optimalActionValue M t s a)

/-- Definitional unfolding of `IsOptimalPolicy`. -/
theorem isOptimalPolicy_def (M : NVMDP S A) (π : Policy S A) :
    IsOptimalPolicy M π =
      ((∀ t s, stateValue M π t s = optimalStateValue M t s) ∧
        (∀ t s a, actionValue M π t s a = optimalActionValue M t s a)) := rfl

/-- Characterization of `IsOptimalPolicy`. -/
@[simp, grind =] theorem isOptimalPolicy_iff {M : NVMDP S A} {π : Policy S A} :
    IsOptimalPolicy M π ↔
      (∀ t s, stateValue M π t s = optimalStateValue M t s) ∧
      (∀ t s a, actionValue M π t s a = optimalActionValue M t s a) := Iff.rfl

/-- Boundedness above of `{V^\pi_t(s) | \pi}` under standing regularity assumptions. -/
theorem bddAbove_range_stateValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) : BddAbove (Set.range fun π : Policy S A ↦ stateValue M π t s) := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, _, hΓ_le⟩
  refine ⟨Γ_B * R_B, ?_⟩; rintro _ ⟨π, hπ⟩; rw [← hπ]
  exact (le_abs_self _).trans (abs_stateValue_le hγ hR.le hr_le
    (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π t s)

/-- Boundedness above of `{Q^\pi_t(s, a) | \pi}` under standing regularity assumptions. -/
theorem bddAbove_range_actionValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) (a : A) :
    BddAbove (Set.range fun π : Policy S A ↦ actionValue M π t s a) := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, _, hΓ_le⟩
  refine ⟨Γ_B * R_B, ?_⟩; rintro _ ⟨π, hπ⟩; rw [← hπ]
  exact (le_abs_self _).trans (abs_actionValue_le hγ hR.le hr_le
    (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π t s a)

/-- Every policy's state-value is bounded above by the optimal state-value. -/
theorem stateValue_le_optimalStateValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) : stateValue M π t s ≤ optimalStateValue M t s :=
  le_csSup (bddAbove_range_stateValue hγ hr hΓ t s) ⟨π, rfl⟩

/-- Every policy's action-value is bounded above by the optimal action-value. -/
theorem actionValue_le_optimalActionValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a ≤ optimalActionValue M t s a :=
  le_csSup (bddAbove_range_actionValue hγ hr hΓ t s a) ⟨π, rfl⟩

/-- Uniform bound $|V^*_t(s)| \le \Gamma_B R_B$ on optimal state-values. -/
theorem abs_optimalStateValue_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hΓ0 : 0 ≤ Γ_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (t : ℕ) (s : S) : |optimalStateValue M t s| ≤ Γ_B * R_B :=
  abs_sSup_range_le _ (mul_nonneg hΓ0 hR) fun π ↦ abs_stateValue_le hγ hR hr hΓ_sum hΓ_le π t s

/-- Uniform bound $|Q^*_t(s, a)| \le \Gamma_B R_B$ on optimal action-values. -/
theorem abs_optimalActionValue_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hΓ0 : 0 ≤ Γ_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (t : ℕ) (s : S) (a : A) : |optimalActionValue M t s a| ≤ Γ_B * R_B :=
  abs_sSup_range_le _ (mul_nonneg hΓ0 hR) fun π ↦
    abs_actionValue_le hγ hR hr hΓ_sum hΓ_le π t s a

/-- Every regular NVMDP admits a positive uniform bound $V_B > 0$ across all state-values,
action-values, optimal state-values, and optimal action-values. -/
theorem IsRegularNVMDP.exists_optimal_value_bound {M : NVMDP S A} (hM : IsRegularNVMDP M) :
    ∃ V_B : ℝ, 0 < V_B ∧
      (∀ (π : Policy S A) (t : ℕ) (s : S), |stateValue M π t s| ≤ V_B) ∧
      (∀ (π : Policy S A) (t : ℕ) (s : S) (a : A), |actionValue M π t s a| ≤ V_B) ∧
      (∀ (t : ℕ) (s : S), |optimalStateValue M t s| ≤ V_B) ∧
      (∀ (t : ℕ) (s : S) (a : A), |optimalActionValue M t s a| ≤ V_B) := by
  rcases hM.boundedRewards with ⟨R_B, hR, hr⟩
  rcases hM.boundedDiscountSum with ⟨Γ_B, hΓ, hΓ_sum⟩
  exact ⟨Γ_B * R_B, mul_pos hΓ hR,
    fun π t s ↦ abs_stateValue_le hM.nonnegDiscount hR.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) π t s,
    fun π t s a ↦ abs_actionValue_le hM.nonnegDiscount hR.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) π t s a,
    fun t s ↦ abs_optimalStateValue_le hM.nonnegDiscount hR.le hΓ.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) t s,
    fun t s a ↦ abs_optimalActionValue_le hM.nonnegDiscount hR.le hΓ.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) t s a⟩

/-- Time-shift invariance of `optimalStateValue`. -/
theorem optimalStateValue_shift (M : NVMDP S A) (k t : ℕ) (s : S) :
    optimalStateValue (shiftNVMDP M k) t s = optimalStateValue M (k + t) s := by
  rw [optimalStateValue_def, optimalStateValue_def,
    range_shiftPolicy_eq k _ _ fun π ↦ stateValue_shift M π k t s]

/-- Time-shift invariance of `optimalActionValue`. -/
theorem optimalActionValue_shift (M : NVMDP S A) (k t : ℕ) (s : S) (a : A) :
    optimalActionValue (shiftNVMDP M k) t s a = optimalActionValue M (k + t) s a := by
  rw [optimalActionValue_def, optimalActionValue_def,
    range_shiftPolicy_eq k _ _ fun π ↦ actionValue_shift M π k t s a]

/-! ### Value consistency under eventual policy agreement (Lemma 2.3) -/

/-- Lemma 2.3, action-value consistency: if two policies `π'` and `π`
agree at all times `t ≥ n`, then their action-values agree at all times `t` with `n ≤ t + 1`. -/
theorem actionValue_eq_of_policy_eq_ge {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {π π' : Policy S A} {n : ℕ} (hπ : ∀ t ≥ n, ∀ s, π' t s = π t s) :
    ∀ t : ℕ, n ≤ t + 1 → ∀ (s : S) (a : A), actionValue M π' t s a = actionValue M π t s a := by
  rcases hM.exists_value_bound with ⟨V_B, hVB, hVbnd, hQbnd, _⟩
  have hstep : ∀ (t : ℕ) (ht : n ≤ t + 1) {C : ℝ} (hC : 0 ≤ C),
      (∀ s' a', |actionValue M π' (t + 1) s' a' - actionValue M π (t + 1) s' a'| ≤ C) →
      ∀ s a, |actionValue M π' t s a - actionValue M π t s a| ≤ maxDiscount M t * C := by
    intro t ht C hC hIH s a
    rw [actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π',
      actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π]
    have hsum_v (ρ : Policy S A) := summable_transition_discount_mul
      hM.nonnegDiscount hM.boundedDiscountSum t s a (hVbnd ρ (t + 1))
    rw [add_sub_add_left_eq_sub, ← (hsum_v π').tsum_sub (hsum_v π)]
    have hrew_s : (fun s' : S ↦
        (M.transition t s a s').toReal * M.discount t s a s' * stateValue M π' (t + 1) s' -
        (M.transition t s a s').toReal * M.discount t s a s' * stateValue M π (t + 1) s') =
        fun s' ↦ (M.transition t s a s').toReal *
          (M.discount t s a s' * (stateValue M π' (t + 1) s' - stateValue M π (t + 1) s')) :=
      funext fun s' ↦ by ring
    rw [hrew_s]; refine pmf_abs_tsum_toReal_mul_le'' (M.transition t s a) fun s' ↦ ?_
    rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount t s a s')]
    refine mul_le_mul (discount_le_maxDiscount_of_boundedDiscountSum
      hM.nonnegDiscount hM.boundedDiscountSum t s a s') ?_ (abs_nonneg _)
      (maxDiscount_nonneg hM.nonnegDiscount t)
    rw [stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π',
      stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π,
      hπ (t + 1) ht s']
    have hsumQ (ρ : Policy S A) := pmf_summable_toReal_mul'' (π (t + 1) s') (hQbnd ρ (t + 1) s')
    rw [← (hsumQ π').tsum_sub (hsumQ π)]
    have hrew_a : (fun a' : A ↦ (π (t + 1) s' a').toReal * actionValue M π' (t + 1) s' a' -
        (π (t + 1) s' a').toReal * actionValue M π (t + 1) s' a') =
        fun a' ↦ (π (t + 1) s' a').toReal *
          (actionValue M π' (t + 1) s' a' - actionValue M π (t + 1) s' a') :=
      funext fun a' ↦ by ring
    rw [hrew_a]; exact pmf_abs_tsum_toReal_mul_le'' (π (t + 1) s') (hIH s')
  have hiter : ∀ (k t : ℕ), n ≤ t + 1 → ∀ s a,
      |actionValue M π' t s a - actionValue M π t s a| ≤
        maxDiscountProd M t (t + (k + 1)) * (2 * V_B) := by
    intro k; induction k with
    | zero =>
      intro t ht s a; rw [Nat.add_zero, maxDiscountProd_succ_left]
      exact hstep t ht (by positivity) (fun s' a' ↦ (abs_sub _ _).trans
        (by linarith [hQbnd π' (t + 1) s' a', hQbnd π (t + 1) s' a'])) s a
    | succ k ih =>
      intro t ht s a; rw [show t + (k + 1 + 1) = (t + 1) + (k + 1) by omega,
        maxDiscountProd_succ_split M (by omega), mul_assoc]
      exact hstep t ht (mul_nonneg (maxDiscountProd_nonneg hM.nonnegDiscount _ _) (by positivity))
        (fun s' a' ↦ ih (t + 1) (by omega) s' a') s a
  intro t ht s a
  have hlim := (tendsto_maxDiscountProd_mul_const_zero hM t (2 * V_B)).comp
    (tendsto_atTop_atTop (f := fun k : ℕ ↦ k + 1).2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun k ↦ hiter k t ht s a))

/-- Lemma 2.3, state-value consistency: if two policies `π'` and `π`
agree at all times `t ≥ n`, then their state-values agree at all times `t ≥ n`. -/
theorem stateValue_eq_of_policy_eq_ge {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {π π' : Policy S A} {n : ℕ} (hπ : ∀ t ≥ n, ∀ s, π' t s = π t s) :
    ∀ t ≥ n, ∀ (s : S), stateValue M π' t s = stateValue M π t s := by
  intro t ht s
  rw [stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π',
    stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π,
    hπ t ht s]
  exact tsum_congr fun a ↦ congrArg _ (actionValue_eq_of_policy_eq_ge hM hπ t (by omega) s a)

/-! ### Deterministic optimal policies and Bellman optimality equations (Theorem 2.4–2.6) -/

/-- Theorem 2.4: on a finite nonempty action space, every regular
NVMDP admits a deterministic policy `π` that is simultaneously optimal for all state-values and
all action-values. -/
theorem exists_deterministic_optimalPolicy [Finite A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) :
    ∃ π : Policy S A, IsDeterministicPolicy π ∧ IsOptimalPolicy M π := by
  let _ := Fintype.ofFinite A
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have : Nonempty (Policy S A) := ⟨fun _ _ ↦ PMF.pure a₀⟩
  rcases hM.exists_optimal_value_bound with ⟨V_B, hVB, hVbnd, _, hVopt_bnd, _⟩
  let backup (t : ℕ) (s : S) (a : A) : ℝ :=
    avgReward M t s a + ∑' s' : S, (M.transition t s a s').toReal *
      M.discount t s a s' * optimalStateValue M (t + 1) s'
  have hsum_opt (t : ℕ) (s : S) (a : A) := summable_transition_discount_mul
    hM.nonnegDiscount hM.boundedDiscountSum t s a (hVopt_bnd (t + 1))
  have hV_le_sup : ∀ (t : ℕ) (s : S),
      optimalStateValue M t s ≤ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ backup t s a) := by
    intro t s; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨π, rfl⟩; dsimp only
    rw [stateValue_eq_sum_actionValue hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π t s]
    refine pmf_sum_toReal_mul_le'' (π t s) fun a ↦ ?_
    rw [actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π t s a]
    have hsum_pi := summable_transition_discount_mul
      hM.nonnegDiscount hM.boundedDiscountSum t s a (hVbnd π (t + 1))
    refine (add_le_add le_rfl (hsum_pi.tsum_le_tsum (fun s' ↦ ?_) (hsum_opt t s a))).trans
      (Finset.le_sup' (fun a' ↦ backup t s a') (Finset.mem_univ a))
    exact mul_le_mul_of_nonneg_left (stateValue_le_optimalStateValue hM.nonnegDiscount
      hM.boundedRewards hM.boundedDiscountSum π (t + 1) s')
      (mul_nonneg ENNReal.toReal_nonneg (hM.nonnegDiscount t s a s'))
  choose a_star _ ha_star_max using
    fun t s ↦ Finset.univ.exists_max_image (fun a : A ↦ backup t s a) Finset.univ_nonempty
  let π_star : Policy S A := deterministicPolicy a_star
  have hgreedy_le : ∀ (t : ℕ) (s : S), optimalStateValue M t s ≤ backup t s (a_star t s) :=
    fun t s ↦ (hV_le_sup t s).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ha_star_max t s a (Finset.mem_univ a))
  have hdiff_step : ∀ (t : ℕ) (s : S),
      optimalStateValue M t s - stateValue M π_star t s ≤
        ∑' s' : S, (M.transition t s (a_star t s) s').toReal *
          (M.discount t s (a_star t s) s' *
            (optimalStateValue M (t + 1) s' - stateValue M π_star (t + 1) s')) := by
    intro t s
    rw [stateValue_of_pure_eq hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum
        (deterministicPolicy_apply a_star t s),
      actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
        hM.boundedDiscountSum π_star t s (a_star t s)]
    have hsum_pi := summable_transition_discount_mul
      hM.nonnegDiscount hM.boundedDiscountSum t s (a_star t s) (hVbnd π_star (t + 1))
    have hrew : (fun s' : S ↦ (M.transition t s (a_star t s) s').toReal *
        M.discount t s (a_star t s) s' * optimalStateValue M (t + 1) s' -
        (M.transition t s (a_star t s) s').toReal *
        M.discount t s (a_star t s) s' * stateValue M π_star (t + 1) s') =
        fun s' ↦ (M.transition t s (a_star t s) s').toReal * (M.discount t s (a_star t s) s' *
          (optimalStateValue M (t + 1) s' - stateValue M π_star (t + 1) s')) :=
      funext fun s' ↦ by ring
    have hg := hgreedy_le t s; dsimp only [backup] at hg
    have hsub := ((hsum_opt t s (a_star t s)).tsum_sub hsum_pi).symm
    rw [congrArg (tsum : (S → ℝ) → ℝ) hrew] at hsub; linarith
  have hiter : ∀ (m t : ℕ) (s : S),
      optimalStateValue M t s - stateValue M π_star t s ≤
        maxDiscountProd M t (t + m) * (2 * V_B) := by
    intro m; induction m with
    | zero =>
      intro t s; rw [Nat.add_zero, maxDiscountProd_self, one_mul]
      linarith [le_abs_self (optimalStateValue M t s), hVopt_bnd t s,
        neg_le_of_abs_le (hVbnd π_star t s)]
    | succ m ih =>
      intro t s; rw [show t + (m + 1) = (t + 1) + m by omega,
        maxDiscountProd_succ_split M (by omega), mul_assoc]
      refine (hdiff_step t s).trans (pmf_tsum_toReal_mul_le'' (M.transition t s (a_star t s))
        (B := maxDiscount M t * (2 * V_B)) (fun s' ↦ ?_) (fun s' ↦ ?_))
      · rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount t s (a_star t s) s')]
        exact mul_le_mul (discount_le_maxDiscount_of_boundedDiscountSum
          hM.nonnegDiscount hM.boundedDiscountSum t s (a_star t s) s')
          ((abs_sub _ _).trans (by linarith [hVopt_bnd (t + 1) s', hVbnd π_star (t + 1) s']))
          (abs_nonneg _) (maxDiscount_nonneg hM.nonnegDiscount t)
      · exact mul_le_mul (discount_le_maxDiscount_of_boundedDiscountSum
          hM.nonnegDiscount hM.boundedDiscountSum t s (a_star t s) s')
          (ih (t + 1) s') (sub_nonneg.2 (stateValue_le_optimalStateValue hM.nonnegDiscount
            hM.boundedRewards hM.boundedDiscountSum π_star (t + 1) s'))
          (maxDiscount_nonneg hM.nonnegDiscount t)
  have hV_opt : ∀ t s, stateValue M π_star t s = optimalStateValue M t s := fun t s ↦
    le_antisymm (stateValue_le_optimalStateValue hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π_star t s)
      (by linarith [(ge_of_tendsto' (tendsto_maxDiscountProd_mul_const_zero hM t (2 * V_B))
        fun m ↦ hiter m t s)])
  refine ⟨π_star, isDeterministicPolicy_deterministicPolicy a_star, hV_opt, fun t s a ↦ ?_⟩
  refine le_antisymm (actionValue_le_optimalActionValue hM.nonnegDiscount
    hM.boundedRewards hM.boundedDiscountSum π_star t s a) (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨π, rfl⟩; dsimp only
  exact actionValue_le_of_stateValue_next_le hM (fun s' ↦ by
    rw [hV_opt (t + 1) s']; exact stateValue_le_optimalStateValue hM.nonnegDiscount
      hM.boundedRewards hM.boundedDiscountSum π (t + 1) s') s a

/-- Every optimal action-value is bounded above by the corresponding optimal state-value. -/
theorem optimalActionValue_le_optimalStateValue [Finite A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) (a : A) :
    optimalActionValue M t s a ≤ optimalStateValue M t s := by
  classical
  obtain ⟨π_star, _, hV_opt, hQ_opt⟩ := exists_deterministic_optimalPolicy hM
  let π_a : Policy S A := fun k u ↦ if k = t ∧ u = s then PMF.pure a else π_star k u
  have hV_next : ∀ s', stateValue M π_a (t + 1) s' = stateValue M π_star (t + 1) s' :=
    fun s' ↦ stateValue_eq_of_policy_eq_ge hM
      (fun k hk u ↦ by simp only [π_a, ite_eq_right_iff]; omega) (t + 1) le_rfl s'
  have hQ_eq : actionValue M π_a t s a = actionValue M π_star t s a :=
    le_antisymm (actionValue_le_of_stateValue_next_le hM (fun s' ↦ (hV_next s').le) s a)
      (actionValue_le_of_stateValue_next_le hM (fun s' ↦ (hV_next s').ge) s a)
  rw [← hQ_opt t s a, ← hQ_eq, ← stateValue_of_pure_eq hM.nonnegDiscount hM.boundedRewards
    hM.boundedDiscountSum (by simp [π_a] : π_a t s = PMF.pure a)]
  exact stateValue_le_optimalStateValue hM.nonnegDiscount
    hM.boundedRewards hM.boundedDiscountSum π_a t s

/-- Corollary 2.5: the optimal
state-value equals the maximum over actions of the optimal action-value,
$V^*_t(s) = \max_a Q^*_t(s, a)$. -/
theorem optimalStateValue_eq_max_optimalActionValue [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (t : ℕ) (s : S) :
    optimalStateValue M t s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optimalActionValue M t s a) := by
  refine le_antisymm ?_
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
      optimalActionValue_le_optimalStateValue hM t s a)
  obtain ⟨π_star, hdet, hV_opt, hQ_opt⟩ := exists_deterministic_optimalPolicy hM
  obtain ⟨a₀, ha₀⟩ := hdet t s
  rw [← hV_opt t s,
    stateValue_of_pure_eq hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum ha₀,
    hQ_opt t s a₀]
  exact Finset.le_sup' (fun a ↦ optimalActionValue M t s a) (Finset.mem_univ a₀)

/-- Theorem 2.6(1): every optimal
policy satisfies the Bellman optimality equation for its action-values. -/
theorem bellman_of_isOptimalPolicy [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) {π : Policy S A} (hπ : IsOptimalPolicy M π)
    (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a =
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ actionValue M π (t + 1) s' a') := by
  rw [actionValue_eq_avgReward_add_sum hM.nonnegDiscount hM.boundedRewards
    hM.boundedDiscountSum π t s a]
  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hπ.1 (t + 1) s', optimalStateValue_eq_max_optimalActionValue hM (t + 1) s']
  exact congrArg _ (congrArg (Finset.univ.sup' Finset.univ_nonempty)
    (funext fun a' ↦ (hπ.2 (t + 1) s' a').symm))

/-- Theorem 2.6: a policy's
action-values satisfy the Bellman optimality equation if and only if they equal the optimal
action-values everywhere. -/
theorem actionValue_eq_optimalActionValue_iff_bellman
    [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (π : Policy S A) :
    (∀ t s a, actionValue M π t s a =
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ actionValue M π (t + 1) s' a')) ↔
    (∀ t s a, actionValue M π t s a = optimalActionValue M t s a) := by
  obtain ⟨π_star, _, hopt_star⟩ := exists_deterministic_optimalPolicy hM
  have hbell_star : ∀ t s a, optimalActionValue M t s a =
      avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optimalActionValue M (t + 1) s' a') := by
    intro t s a; have h1 := bellman_of_isOptimalPolicy hM hopt_star t s a
    rw [hopt_star.2 t s a] at h1; simpa only [hopt_star.2] using h1
  constructor
  · intro hbell
    rcases hM.exists_optimal_value_bound with ⟨V_B, hVB, _, hQbnd, _, hQopt_bnd⟩
    have hiter : ∀ (m t : ℕ) (s : S) (a : A),
        |actionValue M π t s a - optimalActionValue M t s a| ≤
          maxDiscountProd M t (t + m) * (2 * V_B) := by
      intro m; induction m with
      | zero =>
        intro t s a; rw [Nat.add_zero, maxDiscountProd_self, one_mul]
        exact (abs_sub _ _).trans (by linarith [hQbnd π t s a, hQopt_bnd t s a])
      | succ m ih =>
        intro t s a; rw [show t + (m + 1) = (t + 1) + m by omega,
          maxDiscountProd_succ_split M (by omega), mul_assoc, hbell t s a, hbell_star t s a,
          add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hrew : (fun s' : S ↦
            (M.transition t s a s').toReal * M.discount t s a s' *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ actionValue M π (t + 1) s' a') -
            (M.transition t s a s').toReal * M.discount t s a s' *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optimalActionValue M (t + 1) s' a')) =
            fun s' ↦ (M.transition t s a s').toReal * (M.discount t s a s' *
              (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ actionValue M π (t + 1) s' a') -
               Finset.univ.sup' Finset.univ_nonempty
                 (fun a' ↦ optimalActionValue M (t + 1) s' a'))) :=
          funext fun s' ↦ by ring
        rw [hrew]; refine pmf_abs_sum_toReal_mul_le'' (M.transition t s a) fun s' ↦ ?_
        rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount t s a s')]
        exact mul_le_mul (discount_le_maxDiscount_of_boundedDiscountSum
          hM.nonnegDiscount hM.boundedDiscountSum t s a s')
          ((abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _).trans
            (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ih (t + 1) s' a'))
          (abs_nonneg _) (maxDiscount_nonneg hM.nonnegDiscount t)
    intro t s a
    exact sub_eq_zero.1 (abs_nonpos_iff.1
      (ge_of_tendsto' (tendsto_maxDiscountProd_mul_const_zero hM t (2 * V_B))
        fun m ↦ hiter m t s a))
  · intro hQ t s a; rw [hQ t s a, hbell_star t s a]; congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    exact congrArg _ (congrArg (Finset.univ.sup' Finset.univ_nonempty)
      (funext fun a' ↦ (hQ (t + 1) s' a').symm))

/-- Theorem 2.6: a policy `π` is
optimal if and only if its action-values satisfy the Bellman optimality equation and its
state-values achieve the action-value maximum at every time and state. -/
theorem isOptimalPolicy_iff_bellman [Fintype S] [Fintype A] [Nonempty A]
    {M : NVMDP S A} (hM : IsRegularNVMDP M) (π : Policy S A) :
    IsOptimalPolicy M π ↔
      (∀ t s a, actionValue M π t s a =
        avgReward M t s a +
          ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ actionValue M π (t + 1) s' a')) ∧
      (∀ t s, stateValue M π t s =
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionValue M π t s a)) := by
  refine ⟨fun hπ ↦ ⟨bellman_of_isOptimalPolicy hM hπ, fun t s ↦ ?_⟩, fun ⟨hbell, hV⟩ ↦ ?_⟩
  · rw [hπ.1 t s, optimalStateValue_eq_max_optimalActionValue hM t s]
    exact congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ (hπ.2 t s a).symm)
  · have hQ := (actionValue_eq_optimalActionValue_iff_bellman hM π).1 hbell
    refine ⟨fun t s ↦ ?_, hQ⟩
    rw [hV t s, optimalStateValue_eq_max_optimalActionValue hM t s]
    exact congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ hQ t s a)

/-! ### Potential-based reward shaping (Corollary 2.7) -/

/-- Reward-shaped NVMDP obtained from `M` and a potential `Φ : ℕ → S → ℝ` by replacing
$r_t(s, a, s')$ with $\widetilde{r}_t(s, a, s') = r_t(s, a, s') + \gamma_{t+1}(s, a, s')
\Phi_{t+1}(s') - \Phi_t(s)$. -/
def shapedNVMDP (M : NVMDP S A) (Φ : ℕ → S → ℝ) : NVMDP S A where
  transition := M.transition
  reward t s a s' := M.reward t s a s' + M.discount t s a s' * Φ (t + 1) s' - Φ t s
  discount := M.discount

/-- Definitional unfolding of `shapedNVMDP`. -/
theorem shapedNVMDP_def (M : NVMDP S A) (Φ : ℕ → S → ℝ) :
    shapedNVMDP M Φ =
      ⟨M.transition,
        fun t s a s' ↦ M.reward t s a s' + M.discount t s a s' * Φ (t + 1) s' - Φ t s,
        M.discount⟩ := rfl

/-- Transition kernel of `shapedNVMDP`. -/
@[simp, grind =] theorem shapedNVMDP_transition (M : NVMDP S A) (Φ : ℕ → S → ℝ) :
    (shapedNVMDP M Φ).transition = M.transition := rfl

/-- Reward function of `shapedNVMDP`. -/
@[simp, grind =] theorem shapedNVMDP_reward (M : NVMDP S A) (Φ : ℕ → S → ℝ)
    (t : ℕ) (s : S) (a : A) (s' : S) :
    (shapedNVMDP M Φ).reward t s a s' =
      M.reward t s a s' + M.discount t s a s' * Φ (t + 1) s' - Φ t s := rfl

/-- Discount function of `shapedNVMDP`. -/
@[simp, grind =] theorem shapedNVMDP_discount (M : NVMDP S A) (Φ : ℕ → S → ℝ) :
    (shapedNVMDP M Φ).discount = M.discount := rfl

/-- Shaping twice with `Φ` and `-Φ` recovers the original NVMDP `M`. -/
@[simp] theorem shapedNVMDP_neg_self (M : NVMDP S A) (Φ : ℕ → S → ℝ) :
    shapedNVMDP (shapedNVMDP M Φ) (fun t s ↦ -Φ t s) = M := by
  ext <;> simp [sub_eq_add_neg, add_assoc]

/-- Reward shaping that keeps shaped rewards bounded preserves NVMDP regularity. -/
theorem isRegularNVMDP_shapedNVMDP_of_boundedRewards {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hr' : HasBoundedRewards (shapedNVMDP M Φ)) :
    IsRegularNVMDP (shapedNVMDP M Φ) where
  nonnegDiscount := hM.nonnegDiscount
  boundedRewards := hr'
  boundedDiscountSum := hM.boundedDiscountSum
  vanishingDiscountProd := hM.vanishingDiscountProd

/-- Reward shaping with a uniformly bounded potential preserves NVMDP regularity. -/
theorem isRegularNVMDP_shapedNVMDP {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hΦ : ∃ Φ_B : ℝ, 0 < Φ_B ∧ ∀ t s, |Φ t s| ≤ Φ_B) :
    IsRegularNVMDP (shapedNVMDP M Φ) := by
  refine isRegularNVMDP_shapedNVMDP_of_boundedRewards hM ?_
  rcases hM.boundedRewards with ⟨R_B, _, hr_le⟩; rcases hΦ with ⟨Φ_B, _, hΦ_le⟩
  let Γ_C := Classical.choose hM.boundedDiscountSum
  have hΓ_C : 0 < Γ_C := (Classical.choose_spec hM.boundedDiscountSum).1
  refine ⟨R_B + Γ_C * Φ_B + Φ_B, by positivity, fun t s a s' ↦ ?_⟩
  rw [shapedNVMDP_reward]
  have hdisc : |M.discount t s a s' * Φ (t + 1) s'| ≤ Γ_C * Φ_B := by
    rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount t s a s')]
    exact mul_le_mul (discount_le_of_boundedDiscountSum'
      hM.nonnegDiscount hM.boundedDiscountSum t s a s') (hΦ_le (t + 1) s')
      (abs_nonneg _) hΓ_C.le
  calc |M.reward t s a s' + M.discount t s a s' * Φ (t + 1) s' - Φ t s|
    _ ≤ (|M.reward t s a s'| + |M.discount t s a s' * Φ (t + 1) s'|) + |Φ t s| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ R_B + Γ_C * Φ_B + Φ_B := add_le_add (add_le_add (hr_le t s a s') hdisc) (hΦ_le t s)

private lemma shaped_oneStep_eq {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} {Φ_B : ℕ → ℝ} (hΦ_le : ∀ t s, |Φ t s| ≤ Φ_B t)
    (hM' : IsRegularNVMDP (shapedNVMDP M Φ)) (π : Policy S A) (k : ℕ) (u : S) (b : A) :
    actionValue (shapedNVMDP M Φ) π k u b - (actionValue M π k u b - Φ k u) =
      ∑' s' : S, (M.transition k u b s').toReal * (M.discount k u b s' *
        ∑' a' : A, (π (k + 1) s' a').toReal *
          (actionValue (shapedNVMDP M Φ) π (k + 1) s' a' -
            (actionValue M π (k + 1) s' a' - Φ (k + 1) s'))) := by
  rcases hM.exists_value_bound with ⟨V_B, _, hVbnd, hQbnd, _⟩
  rcases hM'.exists_value_bound with ⟨V_B', _, hVbnd', hQbnd', _⟩
  rw [actionValue_eq_avgReward_add hM'.nonnegDiscount hM'.boundedRewards
      hM'.boundedDiscountSum π k u b,
    actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π k u b]
  simp only [shapedNVMDP_transition, shapedNVMDP_discount]
  have hsΦ_s := summable_transition_discount_mul
    hM.nonnegDiscount hM.boundedDiscountSum k u b (hΦ_le (k + 1))
  have havg : avgReward (shapedNVMDP M Φ) k u b = avgReward M k u b +
      (∑' s' : S, (M.transition k u b s').toReal * M.discount k u b s' * Φ (k + 1) s') - Φ k u := by
    rw [avgReward_def, avgReward_def]; simp only [shapedNVMDP_transition, shapedNVMDP_reward]
    have hs1 := summable_avgReward (Classical.choose_spec hM.boundedRewards).2 k u b
    have hs3 : Summable (fun s' : S ↦ (M.transition k u b s').toReal * Φ k u) :=
      (pmf_summable_toReal'' (M.transition k u b)).mul_right _
    have hrew_r : (fun s' : S ↦ (M.transition k u b s').toReal *
        (M.reward k u b s' + M.discount k u b s' * Φ (k + 1) s' - Φ k u)) =
        fun s' ↦ ((M.transition k u b s').toReal * M.reward k u b s' +
          (M.transition k u b s').toReal * M.discount k u b s' * Φ (k + 1) s') -
          (M.transition k u b s').toReal * Φ k u := funext fun s' ↦ by ring
    rw [hrew_r, (hs1.add hsΦ_s).tsum_sub hs3, hs1.tsum_add hsΦ_s, tsum_mul_right,
      pmf_tsum_toReal_eq_one'' (M.transition k u b), one_mul]
  have hsum_v' := summable_transition_discount_mul
    hM.nonnegDiscount hM.boundedDiscountSum k u b (hVbnd' π (k + 1))
  have hsum_v := summable_transition_discount_mul
    hM.nonnegDiscount hM.boundedDiscountSum k u b (hVbnd π (k + 1))
  rw [havg, show ∀ x y z w : ℝ, (x + y - Φ k u + z) - (x + w - Φ k u) = z + y - w from
    fun _ _ _ _ ↦ by ring, ← hsum_v'.tsum_add hsΦ_s, ← (hsum_v'.add hsΦ_s).tsum_sub hsum_v]
  refine tsum_congr fun s' ↦ ?_
  have hsQ' := pmf_summable_toReal_mul'' (π (k + 1) s') (hQbnd' π (k + 1) s')
  have hsQ := pmf_summable_toReal_mul'' (π (k + 1) s') (hQbnd π (k + 1) s')
  have hsΦ := (pmf_summable_toReal'' (π (k + 1) s')).mul_right (Φ (k + 1) s')
  have hΦ_eq : Φ (k + 1) s' = ∑' a' : A, (π (k + 1) s' a').toReal * Φ (k + 1) s' := by
    rw [tsum_mul_right, pmf_tsum_toReal_eq_one'' (π (k + 1) s'), one_mul]
  rw [stateValue_eq_tsum_actionValue hM'.nonnegDiscount hM'.boundedRewards
      hM'.boundedDiscountSum π (k + 1) s',
    stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards
      hM.boundedDiscountSum π (k + 1) s',
    show ∀ x y z : ℝ, (M.transition k u b s').toReal * M.discount k u b s' * x +
      (M.transition k u b s').toReal * M.discount k u b s' * y -
      (M.transition k u b s').toReal * M.discount k u b s' * z =
      (M.transition k u b s').toReal * (M.discount k u b s' * (x + y - z)) from
      fun _ _ _ ↦ by ring]
  congr 2; nth_rw 1 [hΦ_eq]
  rw [← hsQ'.tsum_add hsΦ, ← (hsQ'.add hsΦ).tsum_sub hsQ]
  exact tsum_congr fun a' ↦ by ring

private lemma exists_vanishing_of_bounded {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hΦ : ∃ Φ_B : ℝ, 0 < Φ_B ∧ ∀ t s, |Φ t s| ≤ Φ_B) :
    ∃ Φ_B : ℕ → ℝ, (∀ t s, |Φ t s| ≤ Φ_B t) ∧
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m * Φ_B m) atTop (𝓝 0) := by
  rcases hΦ with ⟨Φ_B, _, hΦ_le⟩
  exact ⟨fun _ ↦ Φ_B, hΦ_le, fun t ↦ by simpa using (hM.vanishingDiscountProd t).mul_const Φ_B⟩

/-- Action-value shift under potential-based reward shaping with bounded shaped rewards and
vanishing discounted potential envelope:
$Q^\pi_{\widetilde{M}, t}(s, a) = Q^\pi_{M, t}(s, a) - \Phi_t(s)$. -/
theorem actionValue_shapedNVMDP_of_tendsto_zero {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hr' : HasBoundedRewards (shapedNVMDP M Φ))
    (hΦ_van : ∃ Φ_B : ℕ → ℝ, (∀ t s, |Φ t s| ≤ Φ_B t) ∧
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m * Φ_B m) atTop (𝓝 0))
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue (shapedNVMDP M Φ) π t s a = actionValue M π t s a - Φ t s := by
  have hM' := isRegularNVMDP_shapedNVMDP_of_boundedRewards hM hr'
  rcases hM.exists_value_bound with ⟨V_B, _, _, hQbnd, _⟩
  rcases hM'.exists_value_bound with ⟨V_B', _, _, hQbnd', _⟩
  rcases hΦ_van with ⟨Φ_B, hΦ_le, hΦ_lim⟩
  let Δ (k : ℕ) (u : S) (b : A) : ℝ :=
    actionValue (shapedNVMDP M Φ) π k u b - (actionValue M π k u b - Φ k u)
  have hiter : ∀ (m k : ℕ) (u : S) (b : A),
      |Δ k u b| ≤ maxDiscountProd M k (k + m) * (V_B' + V_B) +
        maxDiscountProd M k (k + m) * Φ_B (k + m) := by
    intro m; induction m with
    | zero =>
      intro k u b; rw [Nat.add_zero, maxDiscountProd_self, one_mul, one_mul]; dsimp only [Δ]
      exact ((abs_sub _ _).trans (add_le_add (hQbnd' π k u b)
        ((abs_sub _ _).trans (add_le_add (hQbnd π k u b) (hΦ_le k u))))).trans_eq
        (add_assoc _ _ _).symm
    | succ m ih =>
      intro k u b
      rw [show k + (m + 1) = (k + 1) + m by omega,
        maxDiscountProd_succ_split M (by omega),
        show maxDiscount M k * maxDiscountProd M (k + 1) ((k + 1) + m) * (V_B' + V_B) +
            maxDiscount M k * maxDiscountProd M (k + 1) ((k + 1) + m) * Φ_B ((k + 1) + m) =
          maxDiscount M k * (maxDiscountProd M (k + 1) ((k + 1) + m) * (V_B' + V_B) +
            maxDiscountProd M (k + 1) ((k + 1) + m) * Φ_B ((k + 1) + m)) from by ring]
      dsimp only [Δ]; rw [shaped_oneStep_eq hM hΦ_le hM' π k u b]
      refine pmf_abs_tsum_toReal_mul_le'' (M.transition k u b) fun s' ↦ ?_
      rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount k u b s')]
      exact mul_le_mul (discount_le_maxDiscount_of_boundedDiscountSum
        hM.nonnegDiscount hM.boundedDiscountSum k u b s')
        (pmf_abs_tsum_toReal_mul_le'' (π (k + 1) s') (ih (k + 1) s'))
        (abs_nonneg _) (maxDiscount_nonneg hM.nonnegDiscount k)
  have hadd : Tendsto (fun m : ℕ ↦ t + m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hlim : Tendsto (fun m : ℕ ↦
      maxDiscountProd M t (t + m) * (V_B' + V_B) +
        maxDiscountProd M t (t + m) * Φ_B (t + m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      (tendsto_maxDiscountProd_mul_const_zero hM t (V_B' + V_B)).add ((hΦ_lim t).comp hadd)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun m ↦ hiter m t s a))

/-- Action-value shift under potential-based reward shaping with a uniformly bounded potential:
$Q^\pi_{\widetilde{M}, t}(s, a) = Q^\pi_{M, t}(s, a) - \Phi_t(s)$. -/
theorem actionValue_shapedNVMDP {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hΦ : ∃ Φ_B : ℝ, 0 < Φ_B ∧ ∀ t s, |Φ t s| ≤ Φ_B)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue (shapedNVMDP M Φ) π t s a = actionValue M π t s a - Φ t s :=
  actionValue_shapedNVMDP_of_tendsto_zero hM (isRegularNVMDP_shapedNVMDP hM hΦ).boundedRewards
    (exists_vanishing_of_bounded hM hΦ) π t s a

/-- State-value shift under potential-based reward shaping with bounded shaped rewards and
vanishing discounted potential envelope:
$V^\pi_{\widetilde{M}, t}(s) = V^\pi_{M, t}(s) - \Phi_t(s)$. -/
theorem stateValue_shapedNVMDP_of_tendsto_zero {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hr' : HasBoundedRewards (shapedNVMDP M Φ))
    (hΦ_van : ∃ Φ_B : ℕ → ℝ, (∀ t s, |Φ t s| ≤ Φ_B t) ∧
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m * Φ_B m) atTop (𝓝 0))
    (π : Policy S A) (t : ℕ) (s : S) :
    stateValue (shapedNVMDP M Φ) π t s = stateValue M π t s - Φ t s := by
  have hM' := isRegularNVMDP_shapedNVMDP_of_boundedRewards hM hr'
  rw [stateValue_eq_tsum_actionValue hM'.nonnegDiscount hM'.boundedRewards hM'.boundedDiscountSum π,
    stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π]
  simp_rw [actionValue_shapedNVMDP_of_tendsto_zero hM hr' hΦ_van π t s, mul_sub]
  rcases hM.exists_value_bound with ⟨V_B, _, _, hQbnd, _⟩
  rw [(pmf_summable_toReal_mul'' (π t s) (hQbnd π t s)).tsum_sub
      ((pmf_summable_toReal'' (π t s)).mul_right _),
    tsum_mul_right, pmf_tsum_toReal_eq_one'' (π t s), one_mul]

/-- State-value shift under potential-based reward shaping with a uniformly bounded potential:
$V^\pi_{\widetilde{M}, t}(s) = V^\pi_{M, t}(s) - \Phi_t(s)$. -/
theorem stateValue_shapedNVMDP {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hΦ : ∃ Φ_B : ℝ, 0 < Φ_B ∧ ∀ t s, |Φ t s| ≤ Φ_B)
    (π : Policy S A) (t : ℕ) (s : S) :
    stateValue (shapedNVMDP M Φ) π t s = stateValue M π t s - Φ t s :=
  stateValue_shapedNVMDP_of_tendsto_zero hM (isRegularNVMDP_shapedNVMDP hM hΦ).boundedRewards
    (exists_vanishing_of_bounded hM hΦ) π t s

/-- Corollary 2.7, generalized with exact boundary-decay
hypothesis: potential-based reward shaping preserves optimal policies whenever the shaped rewards
are bounded and the discounted potential envelope vanishes at infinity. -/
theorem isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hr' : HasBoundedRewards (shapedNVMDP M Φ))
    (hΦ_van : ∃ Φ_B : ℕ → ℝ, (∀ t s, |Φ t s| ≤ Φ_B t) ∧
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m * Φ_B m) atTop (𝓝 0))
    (π : Policy S A) :
    IsOptimalPolicy (shapedNVMDP M Φ) π ↔ IsOptimalPolicy M π := by
  have : Nonempty (Policy S A) := ⟨π⟩
  have hV_opt (t : ℕ) (s : S) :
      optimalStateValue (shapedNVMDP M Φ) t s = optimalStateValue M t s - Φ t s := by
    simpa only [optimalStateValue_def, stateValue_shapedNVMDP_of_tendsto_zero hM hr' hΦ_van] using
      sSup_range_sub_const (fun ρ : Policy S A ↦ stateValue M ρ t s) (Φ t s)
        (bddAbove_range_stateValue hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum t s)
  have hQ_opt (t : ℕ) (s : S) (a : A) :
      optimalActionValue (shapedNVMDP M Φ) t s a = optimalActionValue M t s a - Φ t s := by
    simpa only [optimalActionValue_def,
      actionValue_shapedNVMDP_of_tendsto_zero hM hr' hΦ_van] using
      sSup_range_sub_const (fun ρ : Policy S A ↦ actionValue M ρ t s a) (Φ t s)
        (bddAbove_range_actionValue hM.nonnegDiscount hM.boundedRewards
          hM.boundedDiscountSum t s a)
  simp only [isOptimalPolicy_iff, stateValue_shapedNVMDP_of_tendsto_zero hM hr' hΦ_van,
    actionValue_shapedNVMDP_of_tendsto_zero hM hr' hΦ_van, hV_opt, hQ_opt, sub_left_inj]

/-- Corollary 2.7: potential-based reward shaping with a
uniformly bounded potential `Φ` preserves the set of optimal policies. -/
theorem isOptimalPolicy_shapedNVMDP_iff {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {Φ : ℕ → S → ℝ} (hΦ : ∃ Φ_B : ℝ, 0 < Φ_B ∧ ∀ t s, |Φ t s| ≤ Φ_B) (π : Policy S A) :
    IsOptimalPolicy (shapedNVMDP M Φ) π ↔ IsOptimalPolicy M π :=
  isOptimalPolicy_shapedNVMDP_iff_of_tendsto_zero hM
    (isRegularNVMDP_shapedNVMDP hM hΦ).boundedRewards (exists_vanishing_of_bounded hM hΦ) π

private noncomputable def shapeExNVMDP : NVMDP Bool Bool where
  transition _ _ _ := PMF.pure true
  reward _ _ _ _ := 0
  discount t _ a _ := if a then (1 / 2 : ℝ) else 1 / 2 - (1 / 2 : ℝ) ^ (t + 1)

private def shapeExPotential (t : ℕ) (_ : Bool) : ℝ := (2 : ℝ) ^ t

/-- Counterexample showing that the literal statement of Corollary 2.7 fails without a
boundary-decay assumption on `Φ`: even when
both `M` and `shapedNVMDP M Φ` are regular (`IsRegularNVMDP`), an unbounded potential `Φ_t(s) = 2^t`
can produce bounded shaped rewards while invalidating optimality of a policy `π`. -/
theorem exists_counterexample_rewardShaping_unbounded :
    ∃ (M : NVMDP Bool Bool) (Φ : ℕ → Bool → ℝ) (π : Policy Bool Bool),
      IsRegularNVMDP M ∧ HasBoundedRewards (shapedNVMDP M Φ) ∧
        IsRegularNVMDP (shapedNVMDP M Φ) ∧
        IsOptimalPolicy M π ∧ ¬ IsOptimalPolicy (shapedNVMDP M Φ) π := by
  have hγ0 : HasNonnegDiscount shapeExNVMDP := by
    intro t _ a _
    cases a
    · simp only [shapeExNVMDP, Bool.false_eq_true, ↓reduceIte]
      have hpow : (1 / 2 : ℝ) ^ (t + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    · simp only [shapeExNVMDP, ↓reduceIte]; norm_num
  have hr0 : HasBoundedRewards shapeExNVMDP :=
    ⟨1, one_pos, fun _ _ _ _ ↦ by simp [shapeExNVMDP]⟩
  have hγ_le : ∀ t s a s', shapeExNVMDP.discount t s a s' ≤ (1 / 2 : ℝ) := by
    intro t _ a _
    cases a
    · simp only [shapeExNVMDP, Bool.false_eq_true, ↓reduceIte]
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
      linarith
    · simp only [shapeExNVMDP, ↓reduceIte]; rfl
  have hM : IsRegularNVMDP shapeExNVMDP :=
    isRegularNVMDP_of_discount_lt_one hγ0 hr0 (by norm_num) (by norm_num) hγ_le
  have hrew' : ∀ t s a s',
      (shapedNVMDP shapeExNVMDP shapeExPotential).reward t s a s' = if a then 0 else -1 := by
    intro t _ a _
    simp only [shapedNVMDP_reward, shapeExNVMDP, shapeExPotential]
    cases a
    · have hmul : (1 / 2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (t + 1) = 1 := by
        rw [← mul_pow]; norm_num
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sub_mul, hmul, pow_succ]; ring
    · simp only [↓reduceIte]; rw [pow_succ]; ring
  have hr' : HasBoundedRewards (shapedNVMDP shapeExNVMDP shapeExPotential) := by
    refine ⟨1, one_pos, fun t s a s' ↦ ?_⟩
    rw [hrew' t s a s']
    cases a <;> norm_num
  have hM' : IsRegularNVMDP (shapedNVMDP shapeExNVMDP shapeExPotential) :=
    isRegularNVMDP_shapedNVMDP_of_boundedRewards hM hr'
  let π : Policy Bool Bool := fun _ _ ↦ PMF.pure false
  have hret0 : ∀ (traj : ℕ → Bool × Bool) (t : ℕ), discountedReturn shapeExNVMDP traj t = 0 := by
    intro traj t; rw [discountedReturn_def]; simp [shapeExNVMDP]
  have hQ0 : ∀ (ρ : Policy Bool Bool) (t : ℕ) (s a : Bool),
      actionValue shapeExNVMDP ρ t s a = 0 := fun ρ t s a ↦ by
    have hfn : (fun ω : TrajSpace Bool Bool ↦ discountedReturn shapeExNVMDP (↑ω) t) =
        fun _ ↦ 0 := funext fun ω ↦ hret0 (↑ω) t
    rw [actionValue_def, hfn]; exact integral_zero _ _
  have hV0 : ∀ (ρ : Policy Bool Bool) (t : ℕ) (s : Bool),
      stateValue shapeExNVMDP ρ t s = 0 := fun ρ t s ↦ by
    have hfn : (fun ω : TrajSpace Bool Bool ↦ discountedReturn shapeExNVMDP (↑ω) t) =
        fun _ ↦ 0 := funext fun ω ↦ hret0 (↑ω) t
    rw [stateValue_def, hfn]; exact integral_zero _ _
  have : Nonempty (Policy Bool Bool) := ⟨π⟩
  have hopt_M : IsOptimalPolicy shapeExNVMDP π := by
    refine ⟨fun t s ↦ ?_, fun t s a ↦ ?_⟩
    · simp [optimalStateValue_def, hV0, Set.range_const]
    · simp [optimalActionValue_def, hQ0, Set.range_const]
  refine ⟨shapeExNVMDP, shapeExPotential, π, hM, hr', hM', hopt_M, fun hopt' ↦ ?_⟩
  have hVfalse : stateValue (shapedNVMDP shapeExNVMDP shapeExPotential) π 0 true = -1 := by
    rw [stateValue_of_pure_eq hM'.nonnegDiscount hM'.boundedRewards
        hM'.boundedDiscountSum (rfl : π 0 true = PMF.pure false),
      actionValue_eq_avgReward_add hM'.nonnegDiscount hM'.boundedRewards
        hM'.boundedDiscountSum π 0 true false]
    have hdisc0 : ∀ s', (shapedNVMDP shapeExNVMDP shapeExPotential).discount 0 true false s' = 0 :=
      fun s' ↦ by simp [shapeExNVMDP]
    have havg : avgReward (shapedNVMDP shapeExNVMDP shapeExPotential) 0 true false = -1 := by
      rw [avgReward_def]
      simp_rw [hrew' 0 true false]
      simp [shapeExNVMDP]
    simp_rw [hdisc0, mul_zero, zero_mul, tsum_zero, add_zero, havg]
  let π_true : Policy Bool Bool := fun _ _ ↦ PMF.pure true
  rcases hM'.exists_value_bound with ⟨V_B', _, hVbnd', _, _⟩
  have hVtrue_bnd : ∀ (m t : ℕ) (s : Bool),
      |stateValue (shapedNVMDP shapeExNVMDP shapeExPotential) π_true t s| ≤
        (1 / 2 : ℝ) ^ m * V_B' := by
    intro m; induction m with
    | zero => intro t s; simpa using hVbnd' π_true t s
    | succ m ih =>
      intro t s
      rw [stateValue_of_pure_eq hM'.nonnegDiscount hM'.boundedRewards
          hM'.boundedDiscountSum (rfl : π_true t s = PMF.pure true),
        actionValue_eq_avgReward_add hM'.nonnegDiscount hM'.boundedRewards
          hM'.boundedDiscountSum π_true t s true]
      have havg : avgReward (shapedNVMDP shapeExNVMDP shapeExPotential) t s true = 0 := by
        rw [avgReward_def]; simp_rw [hrew' t s true]; simp
      rw [havg, zero_add]
      simp_rw [shapedNVMDP_transition, shapedNVMDP_discount, mul_assoc]
      have hdisc1 : ∀ s', shapeExNVMDP.discount t s true s' = (1 / 2 : ℝ) :=
        fun s' ↦ by simp [shapeExNVMDP]
      simp_rw [hdisc1]
      refine pmf_abs_tsum_toReal_mul_le'' (shapeExNVMDP.transition t s true) fun s' ↦ ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (t + 1) s') (by norm_num)
  have hVtrue : stateValue (shapedNVMDP shapeExNVMDP shapeExPotential) π_true 0 true = 0 := by
    have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * V_B') atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const V_B'
    exact abs_nonpos_iff.1 (ge_of_tendsto' hlim fun m ↦ hVtrue_bnd m 0 true)
  have hle : stateValue (shapedNVMDP shapeExNVMDP shapeExPotential) π_true 0 true ≤
      optimalStateValue (shapedNVMDP shapeExNVMDP shapeExPotential) 0 true :=
    stateValue_le_optimalStateValue hM'.nonnegDiscount hM'.boundedRewards
      hM'.boundedDiscountSum π_true 0 true
  have heq : stateValue (shapedNVMDP shapeExNVMDP shapeExPotential) π 0 true =
      optimalStateValue (shapedNVMDP shapeExNVMDP shapeExPotential) 0 true := hopt'.1 0 true
  linarith

/-! ### Policy improvement theorem (Theorem 2.8) -/

/-- Theorem 2.8(1), state-value policy improvement: if `π'` and `π`
agree from time `n` onward and `π'` improves `π` one-step-wise at all times `t < n`, then
$V^{\pi'}_t(s) \ge V^\pi_t(s)$ for all `t, s` (with equality for `t ≥ n`). -/
theorem policy_improvement_stateValue [Fintype A] {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {π π' : Policy S A} {n : ℕ}
    (hagree : ∀ t ≥ n, ∀ s, π' t s = π t s)
    (himpr : ∀ t < n, ∀ s,
      stateValue M π t s ≤ ∑ a : A, (π' t s a).toReal * actionValue M π t s a)
    (t : ℕ) (s : S) : stateValue M π t s ≤ stateValue M π' t s := by
  have hboth : ∀ k : ℕ,
      (∀ t, n ≤ t + k → ∀ s, stateValue M π t s ≤ stateValue M π' t s) ∧
      (∀ t, n ≤ t + 1 + k → ∀ s a, actionValue M π t s a ≤ actionValue M π' t s a) := by
    intro k; induction k with
    | zero =>
      exact ⟨fun t ht s ↦ (stateValue_eq_of_policy_eq_ge hM hagree t ht s).ge,
        fun t ht s a ↦ (actionValue_eq_of_policy_eq_ge hM hagree t ht s a).ge⟩
    | succ k ih =>
      have hV_succ : ∀ t, n ≤ t + (k + 1) → ∀ s, stateValue M π t s ≤ stateValue M π' t s := by
        intro t ht s
        by_cases htn : n ≤ t
        · exact (stateValue_eq_of_policy_eq_ge hM hagree t htn s).ge
        · refine (himpr t (Nat.lt_of_not_le htn) s).trans ?_
          rw [stateValue_eq_sum_actionValue hM.nonnegDiscount hM.boundedRewards
            hM.boundedDiscountSum π' t s]
          exact Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (ih.2 t (by omega) s a) ENNReal.toReal_nonneg
      exact ⟨hV_succ, fun t ht s a ↦
        actionValue_le_of_stateValue_next_le hM (hV_succ (t + 1) (by omega)) s a⟩
  exact (hboth n).1 t (by omega) s

/-- Theorem 2.8(2), action-value policy improvement: under the
hypotheses of `policy_improvement_stateValue`, $Q^{\pi'}_t(s, a) \ge Q^\pi_t(s, a)$ for all
`t, s, a` (with equality for `t + 1 ≥ n`). -/
theorem policy_improvement_actionValue [Fintype A] {M : NVMDP S A} (hM : IsRegularNVMDP M)
    {π π' : Policy S A} {n : ℕ}
    (hagree : ∀ t ≥ n, ∀ s, π' t s = π t s)
    (himpr : ∀ t < n, ∀ s,
      stateValue M π t s ≤ ∑ a : A, (π' t s a).toReal * actionValue M π t s a)
    (t : ℕ) (s : S) (a : A) : actionValue M π t s a ≤ actionValue M π' t s a :=
  actionValue_le_of_stateValue_next_le hM
    (policy_improvement_stateValue hM hagree himpr (t + 1)) s a

/-! ### Special cases: stationary MDPs and finite-horizon MDPs (Theorem 2.9 & Section 2.5) -/

/-- A stationary NVMDP is invariant under time-shifting. -/
theorem shiftNVMDP_eq_self_of_stationary {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s') (k : ℕ) :
    shiftNVMDP M k = M := by
  ext t s a s'
  · simp [hp (k + t) s a, hp t s a]
  · simp [hr (k + t) s a s', hr t s a s']
  · simp [hγ (k + t) s a s', hγ t s a s']

/-- Any stationary NVMDP with bounded rewards and discount rates in `[0, γ_M]` (`γ_M < 1`) is
regular. -/
theorem isRegularNVMDP_of_stationary_discount_lt_one {M : NVMDP S A}
    (hr_bdd : HasBoundedRewards M) (hγ0 : HasNonnegDiscount M)
    {γ_M : ℝ} (hγM0 : 0 ≤ γ_M) (hγM1 : γ_M < 1)
    (hγ_le : ∀ t s a s', M.discount t s a s' ≤ γ_M) :
    IsRegularNVMDP M :=
  isRegularNVMDP_of_discount_lt_one hγ0 hr_bdd hγM0 hγM1 hγ_le

/-- Theorem 2.9(1), time-invariance of optimal
state-values in a stationary NVMDP: $V^*_t(s) = V^*_k(s)$ for all $t, k \ge 0$. -/
theorem optimalStateValue_eq_of_stationary {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (t k : ℕ) (s : S) :
    optimalStateValue M t s = optimalStateValue M k s := by
  have h0 (n : ℕ) : optimalStateValue M n s = optimalStateValue M 0 s := by
    have hsh := optimalStateValue_shift M n 0 s
    rw [shiftNVMDP_eq_self_of_stationary hp hr hγ n, Nat.add_zero] at hsh; exact hsh.symm
  rw [h0 t, h0 k]

/-- Theorem 2.9(1), time-invariance of optimal
action-values in a stationary NVMDP: $Q^*_t(s, a) = Q^*_k(s, a)$ for all $t, k \ge 0$. -/
theorem optimalActionValue_eq_of_stationary {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (t k : ℕ) (s : S) (a : A) :
    optimalActionValue M t s a = optimalActionValue M k s a := by
  have h0 (n : ℕ) : optimalActionValue M n s a = optimalActionValue M 0 s a := by
    have hsh := optimalActionValue_shift M n 0 s a
    rw [shiftNVMDP_eq_self_of_stationary hp hr hγ n, Nat.add_zero] at hsh; exact hsh.symm
  rw [h0 t, h0 k]

/-- Theorem 2.9(2): in a stationary NVMDP with bounded
rewards and transition-dependent discount rates in `[0, γ_M]` (`γ_M < 1`), cloning the time-`k̄`
decision rule of any optimal policy `π_star` across all time steps yields a stationary optimal
policy `stationaryPolicy (π_star k̄)`. -/
theorem isOptimalPolicy_stationaryPolicy_of_stationary {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr_stat : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ_stat : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (hr_bdd : HasBoundedRewards M) (hγ0 : HasNonnegDiscount M)
    {γ_M : ℝ} (hγM0 : 0 ≤ γ_M) (hγM1 : γ_M < 1)
    (hγ_le : ∀ t s a s', M.discount t s a s' ≤ γ_M)
    {π_star : Policy S A} (hopt : IsOptimalPolicy M π_star) (k_bar : ℕ) :
    IsOptimalPolicy M (stationaryPolicy (π_star k_bar)) := by
  have hM := isRegularNVMDP_of_stationary_discount_lt_one hr_bdd hγ0 hγM0 hγM1 hγ_le
  rcases hM.exists_optimal_value_bound with ⟨V_B, hVB, hVbnd, hQbnd, _, hQopt_bnd⟩
  let π_bar : Policy S A := stationaryPolicy (π_star k_bar)
  have hV_stat (t : ℕ) (s : S) :
      optimalStateValue M t s = ∑' a : A, (π_bar t s a).toReal * optimalActionValue M t s a := by
    rw [optimalStateValue_eq_of_stationary hp hr_stat hγ_stat t k_bar s, ← hopt.1 k_bar s,
      stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards
        hM.boundedDiscountSum π_star k_bar s]
    refine tsum_congr fun a ↦ ?_; dsimp only [π_bar]
    rw [stationaryPolicy_apply, hopt.2 k_bar s a,
      optimalActionValue_eq_of_stationary hp hr_stat hγ_stat k_bar t s a]
  have hQ_star_bell (t : ℕ) (s : S) (a : A) :
      optimalActionValue M t s a = avgReward M t s a +
        ∑' s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          ∑' a' : A, (π_bar (t + 1) s' a').toReal * optimalActionValue M (t + 1) s' a' := by
    rw [← hopt.2 t s a,
      actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
        hM.boundedDiscountSum π_star t s a]
    congr 1; exact tsum_congr fun s' ↦ by rw [hopt.1 (t + 1) s', hV_stat (t + 1) s']
  have hiter : ∀ (m t : ℕ) (s : S) (a : A),
      |actionValue M π_bar t s a - optimalActionValue M t s a| ≤ γ_M ^ m * (2 * V_B) := by
    intro m; induction m with
    | zero =>
      intro t s a; rw [pow_zero, one_mul]
      exact (abs_sub _ _).trans (by linarith [hQbnd π_bar t s a, hQopt_bnd t s a])
    | succ m ih =>
      intro t s a; rw [pow_succ', mul_assoc,
        actionValue_eq_avgReward_add hM.nonnegDiscount hM.boundedRewards
          hM.boundedDiscountSum π_bar t s a,
        hQ_star_bell t s a, add_sub_add_left_eq_sub]
      have hsum1 := summable_transition_discount_mul
        hM.nonnegDiscount hM.boundedDiscountSum t s a (hVbnd π_bar (t + 1))
      have hsum2 := summable_transition_discount_mul
        hM.nonnegDiscount hM.boundedDiscountSum t s a
        (fun s' ↦ pmf_abs_tsum_toReal_mul_le'' (π_bar (t + 1) s') (hQopt_bnd (t + 1) s'))
      rw [← hsum1.tsum_sub hsum2]
      have hsub_s' : (fun s' : S ↦
          (M.transition t s a s').toReal * M.discount t s a s' * stateValue M π_bar (t + 1) s' -
          (M.transition t s a s').toReal * M.discount t s a s' *
            ∑' a' : A, (π_bar (t + 1) s' a').toReal * optimalActionValue M (t + 1) s' a') =
          fun s' ↦ (M.transition t s a s').toReal * (M.discount t s a s' *
            ∑' a' : A, (π_bar (t + 1) s' a').toReal *
              (actionValue M π_bar (t + 1) s' a' - optimalActionValue M (t + 1) s' a')) := by
        funext s'
        have hsA1 := pmf_summable_toReal_mul'' (π_bar (t + 1) s') (hQbnd π_bar (t + 1) s')
        have hsA2 := pmf_summable_toReal_mul'' (π_bar (t + 1) s') (hQopt_bnd (t + 1) s')
        rw [stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards
            hM.boundedDiscountSum π_bar (t + 1) s',
          ← mul_sub, ← hsA1.tsum_sub hsA2, mul_assoc]
        congr 2; exact tsum_congr fun a' ↦ by ring
      rw [hsub_s']
      refine pmf_abs_tsum_toReal_mul_le'' (M.transition t s a) fun s' ↦ ?_
      rw [abs_mul, abs_of_nonneg (hM.nonnegDiscount t s a s')]
      exact mul_le_mul (hγ_le t s a s')
        (pmf_abs_tsum_toReal_mul_le'' (π_bar (t + 1) s') (ih (t + 1) s')) (abs_nonneg _) hγM0
  have hQ_eq : ∀ t s a, actionValue M π_bar t s a = optimalActionValue M t s a := by
    intro t s a
    have hlim : Tendsto (fun m : ℕ ↦ γ_M ^ m * (2 * V_B)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγM0 hγM1).mul_const (2 * V_B)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun m ↦ hiter m t s a))
  refine ⟨fun t s ↦ ?_, hQ_eq⟩
  rw [stateValue_eq_tsum_actionValue hM.nonnegDiscount hM.boundedRewards
    hM.boundedDiscountSum π_bar t s, hV_stat t s]
  exact tsum_congr fun a ↦ by rw [hQ_eq t s a]

private lemma exists_bounds_of_stationary_of_finite [Finite S] [Finite A] {M : NVMDP S A}
    (hr_stat : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ_stat : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (hγ_range : ∀ s a s', 0 ≤ M.discount 0 s a s' ∧ M.discount 0 s a s' < 1) :
    HasBoundedRewards M ∧ HasNonnegDiscount M ∧
      ∃ γ_M : ℝ, 0 ≤ γ_M ∧ γ_M < 1 ∧ ∀ t s a s', M.discount t s a s' ≤ γ_M := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  refine ⟨?_, fun t s a s' ↦ by rw [hγ_stat]; exact (hγ_range s a s').1, ?_⟩
  · let f : S × A × S → ℝ := fun p ↦ |M.reward 0 p.1 p.2.1 p.2.2|
    refine ⟨1 + ∑ p, f p,
      by linarith [Finset.sum_nonneg (s := Finset.univ) (f := f) fun _ _ ↦ abs_nonneg _],
      fun t s a s' ↦ ?_⟩
    rw [hr_stat t s a s']
    linarith [Finset.single_le_sum (f := f) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s, a, s'))]
  · let g : S × A × S → ℝ := fun p ↦ M.discount 0 p.1 p.2.1 p.2.2
    by_cases hne : (Finset.univ : Finset (S × A × S)).Nonempty
    · refine ⟨Finset.univ.sup' hne g, ?_, ?_, fun t s a s' ↦ ?_⟩
      · rcases hne with ⟨p, hp⟩
        exact (hγ_range p.1 p.2.1 p.2.2).1.trans (Finset.le_sup' (f := g) hp)
      · exact (Finset.sup'_lt_iff hne).2 fun p _ ↦ (hγ_range p.1 p.2.1 p.2.2).2
      · rw [hγ_stat t s a s']; exact Finset.le_sup' (f := g) (Finset.mem_univ (s, a, s'))
    · exact ⟨0, le_rfl, zero_lt_one, fun _ s a s' ↦
        False.elim (hne ⟨(s, a, s'), Finset.mem_univ _⟩)⟩

/-- Theorem 2.9(2), finite-MDP specialization: in a
stationary NVMDP on finite state and action spaces with transition-dependent discount rates in
`[0, 1)`, cloning the time-`k̄` decision rule of any optimal policy `π_star` across all time steps
yields a stationary optimal policy `stationaryPolicy (π_star k̄)`. -/
theorem isOptimalPolicy_stationaryPolicy_of_stationary_of_finite [Finite S] [Finite A]
    {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr_stat : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ_stat : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (hγ_range : ∀ s a s', 0 ≤ M.discount 0 s a s' ∧ M.discount 0 s a s' < 1)
    {π_star : Policy S A} (hopt : IsOptimalPolicy M π_star) (k_bar : ℕ) :
    IsOptimalPolicy M (stationaryPolicy (π_star k_bar)) := by
  obtain ⟨hr_bdd, hγ0, γ_M, hγM0, hγM1, hγ_le⟩ :=
    exists_bounds_of_stationary_of_finite hr_stat hγ_stat hγ_range
  exact isOptimalPolicy_stationaryPolicy_of_stationary hp hr_stat hγ_stat hr_bdd hγ0 hγM0 hγM1
    hγ_le hopt k_bar

/-- Corollary of Theorems 2.4 and 2.9: every stationary NVMDP on finite state and finite
nonempty action spaces with discount rates in `[0, 1)` admits a deterministic stationary optimal
policy. -/
theorem exists_stationary_optimalPolicy_of_stationary_of_finite [Finite S] [Finite A] [Nonempty A]
    {M : NVMDP S A}
    (hp : ∀ t s a, M.transition t s a = M.transition 0 s a)
    (hr_stat : ∀ t s a s', M.reward t s a s' = M.reward 0 s a s')
    (hγ_stat : ∀ t s a s', M.discount t s a s' = M.discount 0 s a s')
    (hγ_range : ∀ s a s', 0 ≤ M.discount 0 s a s' ∧ M.discount 0 s a s' < 1) :
    ∃ π : Policy S A, IsDeterministicPolicy π ∧ IsStationaryPolicy π ∧ IsOptimalPolicy M π := by
  obtain ⟨hr_bdd, hγ0, γ_M, hγM0, hγM1, hγ_le⟩ :=
    exists_bounds_of_stationary_of_finite hr_stat hγ_stat hγ_range
  have hM := isRegularNVMDP_of_stationary_discount_lt_one hr_bdd hγ0 hγM0 hγM1 hγ_le
  obtain ⟨π_star, hdet, hopt⟩ := exists_deterministic_optimalPolicy hM
  exact ⟨stationaryPolicy (π_star 0), fun _ s ↦ hdet 0 s, isStationaryPolicy_stationaryPolicy _,
    isOptimalPolicy_stationaryPolicy_of_stationary hp hr_stat hγ_stat hr_bdd hγ0 hγM0 hγM1
      hγ_le hopt 0⟩

/-- Section 2.5: setting $\gamma_{t+1}(s, a, s') = 0$ for all
`t ≥ H` with bounded pre-horizon discounts guarantees `IsRegularNVMDP M`. -/
theorem isRegularNVMDP_of_discount_zero_ge {M : NVMDP S A}
    (hγ0 : HasNonnegDiscount M) (hr : HasBoundedRewards M) {H : ℕ}
    (hγ_zero : ∀ t ≥ H, ∀ s a s', M.discount t s a s' = 0)
    (hγ_pre : ∃ D_B : ℝ, 0 < D_B ∧ ∀ t < H, ∀ s a s', M.discount t s a s' ≤ D_B) :
    IsRegularNVMDP M where
  nonnegDiscount := hγ0
  boundedRewards := hr
  boundedDiscountSum := by
    rcases hγ_pre with ⟨D_B, hDB, hDB_le⟩
    refine ⟨∑ i ∈ Finset.range (H + 1), D_B ^ i,
      Finset.sum_pos (fun i _ ↦ pow_pos hDB i) ⟨0, Finset.mem_range.2 (by omega)⟩, fun traj t ↦ ?_⟩
    have hzero : ∀ i ≥ H + 1, discountProd M traj t (t + i) = 0 := fun i hi ↦ by
      rw [discountProd_def]
      exact Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (hγ_zero (t + i - 1) (by omega) _ _ _)
    refine ⟨summable_of_ne_finset_zero (s := Finset.range (H + 1))
        (fun i hi ↦ hzero i (by simp only [Finset.mem_range] at hi; omega)), ?_⟩
    rw [tsum_eq_sum (s := Finset.range (H + 1))
      (fun i hi ↦ hzero i (by simp only [Finset.mem_range] at hi; omega))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [discountProd_def]
    calc ∏ j ∈ Finset.Ico t (t + i), M.discount j (traj j).1 (traj j).2 (traj (j + 1)).1
      _ ≤ ∏ _ ∈ Finset.Ico t (t + i), D_B := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ hγ0 j _ _ _) fun j _ ↦ ?_
        by_cases hjH : j < H
        · exact hDB_le j hjH _ _ _
        · rw [hγ_zero j (by omega) _ _ _]; exact hDB.le
      _ = D_B ^ i := by simp
  vanishingDiscountProd := by
    intro t
    refine tendsto_atTop_of_eventually_const (i₀ := max t H + 1) fun m hm ↦ ?_
    have hmax0 : maxDiscount M (max t H) = 0 :=
      le_antisymm (maxDiscount_le_of_nonneg le_rfl fun s a s' ↦ by
        rw [hγ_zero (max t H) (le_max_right t H) s a s']) (maxDiscount_nonneg hγ0 _)
    rw [maxDiscountProd_def]
    exact Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨le_max_left t H, by omega⟩) hmax0

/-- Section 2.5, finite-space specialization: on finite state
and action spaces, setting $\gamma_{t+1}(s, a, s') = 0$ for all `t ≥ H` with nonnegative
discounts and bounded rewards automatically guarantees `IsRegularNVMDP M`. -/
theorem isRegularNVMDP_of_discount_zero_ge_of_finite [Finite S] [Finite A] {M : NVMDP S A}
    (hγ0 : HasNonnegDiscount M) (hr : HasBoundedRewards M) {H : ℕ}
    (hγ_zero : ∀ t ≥ H, ∀ s a s', M.discount t s a s' = 0) :
    IsRegularNVMDP M := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  let f : Fin H × S × A × S → ℝ := fun p ↦ M.discount p.1.1 p.2.1 p.2.2.1 p.2.2.2
  refine isRegularNVMDP_of_discount_zero_ge hγ0 hr hγ_zero ⟨1 + ∑ p, f p,
    by linarith [Finset.sum_nonneg (s := Finset.univ) (f := f) fun _ _ ↦ hγ0 _ _ _ _],
    fun t ht s a s' ↦ ?_⟩
  linarith [Finset.single_le_sum (f := f) (fun _ _ ↦ hγ0 _ _ _ _)
    (Finset.mem_univ (⟨t, ht⟩, s, a, s'))]

/-- Section 2.5, finite-horizon action-value cutoff: if
$\gamma_{t+1}(s, a, s') = 0$ for all `t ≥ H`, then $Q^\pi_H(s, a) = \bar{r}_H(s, a)$
without modifying the reward structure. -/
theorem actionValue_eq_avgReward_of_discount_zero_ge {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {H : ℕ} (hγ_zero : ∀ t ≥ H, ∀ s a s', M.discount t s a s' = 0)
    (π : Policy S A) (s : S) (a : A) :
    actionValue M π H s a = avgReward M H s a := by
  rw [actionValue_eq_avgReward_add hγ hr hΓ π H s a]; simp [hγ_zero H le_rfl]

/-- Section 2.5, finite-horizon post-horizon state-value
vanishing: if $r_t(s, a, s') = 0$ for all `t ≥ H + 1`, then $V^\pi_{H+1}(s) = 0$. -/
theorem stateValue_eq_zero_of_reward_zero_ge {M : NVMDP S A}
    {H : ℕ} (hr_zero : ∀ t ≥ H + 1, ∀ s a s', M.reward t s a s' = 0)
    (π : Policy S A) (s : S) :
    stateValue M π (H + 1) s = 0 := by
  have hret0 : ∀ ω : TrajSpace S A, discountedReturn M (↑ω) (H + 1) = 0 := fun ω ↦ by
    rw [discountedReturn_def M (↑ω) (H + 1)]
    have hterm0 : ∀ i : ℕ, discountProd M (↑ω) (H + 1) (H + 1 + i) *
        M.reward (H + 1 + i) (ω (H + 1 + i)).1 (ω (H + 1 + i)).2 (ω (H + 1 + i + 1)).1 = 0 :=
      fun i ↦ by rw [hr_zero (H + 1 + i) (by omega) _ _ _, mul_zero]
    simp [hterm0]
  rw [stateValue_def]; simp [hret0]

/-- Section 2.5: if $\gamma_{k+1} \equiv 0$ whenever
`H ≤ k + 1`, then for `t < H` the return truncates to the finite sum over `Finset.Ico t H`. -/
theorem discountedReturn_eq_sum_Ico_of_discount_zero_ge {M : NVMDP S A} {H : ℕ}
    (hγ_zero : ∀ k, H ≤ k + 1 → ∀ s a s', M.discount k s a s' = 0)
    (traj : ℕ → S × A) {t : ℕ} (ht : t < H) :
    discountedReturn M traj t =
      ∑ i ∈ Finset.Ico t H,
        discountProd M traj t i * M.reward i (traj i).1 (traj i).2 (traj (i + 1)).1 := by
  rw [discountedReturn_def, tsum_eq_sum (s := Finset.range (H - t))]
  · rw [Finset.sum_Ico_eq_sum_range]
  · intro i hi; simp only [Finset.mem_range] at hi
    rw [discountProd_def, Finset.prod_eq_zero (i := H - 1)
      (Finset.mem_Ico.2 ⟨by omega, by omega⟩) (hγ_zero (H - 1) (by omega) _ _ _), zero_mul]

/-- Section 2.5: if $r_k \equiv 0$ whenever `H ≤ k`, then for
`t ≤ H` the return truncates to the finite sum over `Finset.Ico t H`. -/
theorem discountedReturn_eq_sum_Ico_of_reward_zero_ge {M : NVMDP S A} {H : ℕ}
    (hr_zero : ∀ k, H ≤ k → ∀ s a s', M.reward k s a s' = 0)
    (traj : ℕ → S × A) {t : ℕ} (ht : t ≤ H) :
    discountedReturn M traj t =
      ∑ i ∈ Finset.Ico t H,
        discountProd M traj t i * M.reward i (traj i).1 (traj i).2 (traj (i + 1)).1 := by
  rw [discountedReturn_def, tsum_eq_sum (s := Finset.range (H - t))]
  · rw [Finset.sum_Ico_eq_sum_range]
  · intro i hi; simp only [Finset.mem_range] at hi
    rw [hr_zero (t + i) (by omega) _ _ _, mul_zero]

/-- Section 2.5, finite-horizon trajectory-return equivalence:
zeroing discounts for `H ≤ k + 1` yields the same trajectory return for all `t < H` as zeroing
rewards for `H ≤ k`. -/
theorem discountedReturn_eq_of_finiteHorizon_equiv {M₁ M₂ : NVMDP S A} {H : ℕ}
    (hr_eq : ∀ k < H, ∀ s a s', M₁.reward k s a s' = M₂.reward k s a s')
    (hγ_eq : ∀ k, k + 1 < H → ∀ s a s', M₁.discount k s a s' = M₂.discount k s a s')
    (hγ₁_zero : ∀ k, H ≤ k + 1 → ∀ s a s', M₁.discount k s a s' = 0)
    (hr₂_zero : ∀ k, H ≤ k → ∀ s a s', M₂.reward k s a s' = 0)
    (traj : ℕ → S × A) {t : ℕ} (ht : t < H) :
    discountedReturn M₁ traj t = discountedReturn M₂ traj t := by
  rw [discountedReturn_eq_sum_Ico_of_discount_zero_ge hγ₁_zero traj ht,
    discountedReturn_eq_sum_Ico_of_reward_zero_ge hr₂_zero traj ht.le]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi; rw [hr_eq i hi.2, discountProd_def, discountProd_def]
  congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj; exact hγ_eq j (by omega) _ _ _

private lemma trajMeasureFromStateAction_eq_of_transition_eq {M₁ M₂ : NVMDP S A}
    (hp_eq : ∀ k s a, M₁.transition k s a = M₂.transition k s a)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    trajMeasureFromStateAction M₁ π t s a = trajMeasureFromStateAction M₂ π t s a := by
  have hker : stepKernel M₁ π = stepKernel M₂ π := funext fun n ↦
    ProbabilityTheory.Kernel.ext fun h ↦ by simp only [stepKernel_apply, stepPMF_def, hp_eq]
  have haux : ∀ (κ₁ κ₂ : (n : ℕ) → @ProbabilityTheory.Kernel (Π _ : Finset.Iic n, S × A) (S × A)
        (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ S × A) (fun _ ↦ ⊤)) ⊤)
      (h₁ : ∀ n, ProbabilityTheory.IsMarkovKernel (κ₁ n))
      (h₂ : ∀ n, ProbabilityTheory.IsMarkovKernel (κ₂ n)), κ₁ = κ₂ →
      @ProbabilityTheory.Kernel.traj (fun _ ↦ S × A) (fun _ ↦ ⊤) κ₁ h₁ t (fun _ ↦ (s, a)) =
      @ProbabilityTheory.Kernel.traj (fun _ ↦ S × A) (fun _ ↦ ⊤) κ₂ h₂ t (fun _ ↦ (s, a)) := by
    rintro κ _ h₁ h₂ rfl; rfl
  exact haux _ _ _ _ hker

/-- Section 2.5, finite-horizon state-value equivalence:
zeroing discounts for `H ≤ k + 1` yields the same state-value $V^\pi_t(s)$ for all `t < H` as
zeroing rewards for `H ≤ k`. -/
theorem stateValue_eq_of_finiteHorizon_equiv {M₁ M₂ : NVMDP S A} {H : ℕ}
    (hp_eq : ∀ k s a, M₁.transition k s a = M₂.transition k s a)
    (hr_eq : ∀ k < H, ∀ s a s', M₁.reward k s a s' = M₂.reward k s a s')
    (hγ_eq : ∀ k, k + 1 < H → ∀ s a s', M₁.discount k s a s' = M₂.discount k s a s')
    (hγ₁_zero : ∀ k, H ≤ k + 1 → ∀ s a s', M₁.discount k s a s' = 0)
    (hr₂_zero : ∀ k, H ≤ k → ∀ s a s', M₂.reward k s a s' = 0)
    (π : Policy S A) {t : ℕ} (ht : t < H) (s : S) :
    stateValue M₁ π t s = stateValue M₂ π t s := by
  have hμ : trajMeasureFromState M₁ π t s = trajMeasureFromState M₂ π t s := by
    simp only [trajMeasureFromState_def, trajMeasureFromStateAction_eq_of_transition_eq hp_eq]
  rw [stateValue_def, stateValue_def, hμ]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    discountedReturn_eq_of_finiteHorizon_equiv hr_eq hγ_eq hγ₁_zero hr₂_zero ω ht)

/-- Section 2.5, finite-horizon action-value equivalence:
zeroing discounts for `H ≤ k + 1` yields the same action-value $Q^\pi_t(s, a)$ for all `t < H` as
zeroing rewards for `H ≤ k`. -/
theorem actionValue_eq_of_finiteHorizon_equiv {M₁ M₂ : NVMDP S A} {H : ℕ}
    (hp_eq : ∀ k s a, M₁.transition k s a = M₂.transition k s a)
    (hr_eq : ∀ k < H, ∀ s a s', M₁.reward k s a s' = M₂.reward k s a s')
    (hγ_eq : ∀ k, k + 1 < H → ∀ s a s', M₁.discount k s a s' = M₂.discount k s a s')
    (hγ₁_zero : ∀ k, H ≤ k + 1 → ∀ s a s', M₁.discount k s a s' = 0)
    (hr₂_zero : ∀ k, H ≤ k → ∀ s a s', M₂.reward k s a s' = 0)
    (π : Policy S A) {t : ℕ} (ht : t < H) (s : S) (a : A) :
    actionValue M₁ π t s a = actionValue M₂ π t s a := by
  rw [actionValue_def, actionValue_def, trajMeasureFromStateAction_eq_of_transition_eq hp_eq]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    discountedReturn_eq_of_finiteHorizon_equiv hr_eq hγ_eq hγ₁_zero hr₂_zero ω ht)

end Optimality

end Papers.arxiv_2511_17598
