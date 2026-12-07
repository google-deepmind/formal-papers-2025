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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Non-stationary and Varying-discounting Markov Decision Processes: Core Definitions

This module formalizes Section 2.1 of Zhizuo Chen and Theodore T. Allen,
*Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **NVMDP structures and policies**: `NVMDP`, `NVMDP.stepDiscount`, `Policy`,
   `IsDeterministicPolicy`, `deterministicPolicy`, `IsStationaryPolicy`, `stationaryPolicy`,
   time-shifting operators `shiftNVMDP` and `shiftPolicy`, and shift composition identities.
2. **Discount products and discounted returns**: cumulative discount factors `discountProd`,
   infinite-horizon trajectory returns `discountedReturn`, splitting identities, nonnegativity,
   and time-shift invariance.
3. **Maximal discount factors, standing assumptions, and return bounds**: `maxDiscount`,
   `maxDiscountProd`, `HasNonnegDiscount`, `HasBoundedRewards`, `HasBoundedDiscountSum`
   (including `hasBoundedDiscountSum_iff_partial_sums`), `HasVanishingDiscountProd`,
   `IsRegularNVMDP`, geometric specialization `isRegularNVMDP_of_discount_lt_one`,
   `summable_discountedReturn`, and `abs_discountedReturn_le`.
4. **Canonical Ionescu–Tulcea trajectory measures**: `TrajSpace` equipped with the discrete
   product $\sigma$-algebra (avoiding `MeasurableSpace` diamonds on `S` or `A`), `stepPMF`,
   `stepKernel`, `trajMeasureFromStateAction`, `trajMeasureFromState`,
   `trajMeasureFromState_eq_sum`, one-step disintegration via
   `ProbabilityTheory.Kernel.integral_traj_partialTraj`, and trajectory integrability.
   (Value functions `stateValue`, `actionValue`, `advantage`, `avgReward`, and Lemmas 2.1–2.2
   are defined in `Papers.arxiv_2511_17598.ValueFunctions`.)

## Main declarations

* `Papers.arxiv_2511_17598.NVMDP`, `Papers.arxiv_2511_17598.NVMDP.stepDiscount`,
  `Papers.arxiv_2511_17598.Policy`, `Papers.arxiv_2511_17598.IsDeterministicPolicy`,
  `Papers.arxiv_2511_17598.deterministicPolicy`, `Papers.arxiv_2511_17598.IsStationaryPolicy`,
  `Papers.arxiv_2511_17598.stationaryPolicy`, `Papers.arxiv_2511_17598.shiftNVMDP`,
  `Papers.arxiv_2511_17598.shiftPolicy`.
* `Papers.arxiv_2511_17598.discountProd`, `Papers.arxiv_2511_17598.discountedReturn`,
  `Papers.arxiv_2511_17598.maxDiscount`, `Papers.arxiv_2511_17598.maxDiscountProd`.
* `Papers.arxiv_2511_17598.HasNonnegDiscount`, `Papers.arxiv_2511_17598.HasBoundedRewards`,
  `Papers.arxiv_2511_17598.HasBoundedDiscountSum`,
  `Papers.arxiv_2511_17598.hasBoundedDiscountSum_iff_partial_sums`,
  `Papers.arxiv_2511_17598.HasVanishingDiscountProd`, `Papers.arxiv_2511_17598.IsRegularNVMDP`,
  `Papers.arxiv_2511_17598.isRegularNVMDP_of_discount_lt_one`,
  `Papers.arxiv_2511_17598.summable_discountedReturn`,
  `Papers.arxiv_2511_17598.abs_discountedReturn_le`.
* `Papers.arxiv_2511_17598.TrajSpace`, `Papers.arxiv_2511_17598.stepPMF`,
  `Papers.arxiv_2511_17598.stepKernel`,
  `Papers.arxiv_2511_17598.trajMeasureFromStateAction`,
  `Papers.arxiv_2511_17598.trajMeasureFromState`,
  `Papers.arxiv_2511_17598.trajMeasureFromState_eq_sum`,
  `Papers.arxiv_2511_17598.integral_trajMeasureFromStateAction_oneStep`.

## Source correspondence

* `NVMDP.tex`:
  * `\label{sec:nvmdp-fda}`: section overview and foundational definitions.
  * `\label{asm:nonneg-gamma-nvmdp}`: `NVMDP.stepDiscount`, `HasNonnegDiscount`,
    `hasNonnegDiscount_iff_stepDiscount`.
  * `\label{return-nvmdp}`, `\label{Gamma-def}`: `discountedReturn`, `discountProd`.
  * `\label{asm:rwd-absbnd-nvmdp}`: `HasBoundedRewards`.
  * `\label{asm:Gamma-sum-absbnd-nvmdp}`: `HasBoundedDiscountSum`,
    `hasBoundedDiscountSum_iff_partial_sums`.
  * `\label{sv-av-bnd}`: `abs_discountedReturn_le`.
  * `\label{asm:gamma-bellman-cond-nvmdp}`: `maxDiscount`, `maxDiscountProd`,
    `HasVanishingDiscountProd`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_17598

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Non-stationary and varying-discounting MDPs and policies -/

section CoreDefs

variable {S A : Type*}

/-- A non-stationary and varying-discounting Markov decision process (NVMDP) with state space `S`
and action space `A`. -/
@[ext]
structure NVMDP (S A : Type*) where
  /-- Time-dependent state transition distribution $p_t(\cdot \mid s, a)$. -/
  transition : ℕ → S → A → PMF S
  /-- Time- and transition-dependent immediate reward $r_t(s, a, s')$. -/
  reward : ℕ → S → A → S → ℝ
  /-- Time- and transition-dependent discount rate $\gamma_{t+1}(s, a, s')$ for $t \ge 0$. -/
  discount : ℕ → S → A → S → ℝ

/-- Full time-indexed discount rate $\gamma_k(s, a, s')$ for $k \in \mathbb{N}$, equal to `1` at
`k = 0` and `M.discount t s a s'` at `k = t + 1`. -/
def NVMDP.stepDiscount (M : NVMDP S A) (k : ℕ) (s : S) (a : A) (s' : S) : ℝ :=
  match k with | 0 => 1 | t + 1 => M.discount t s a s'

/-- Definitional unfolding of `NVMDP.stepDiscount`. -/
theorem NVMDP.stepDiscount_def (M : NVMDP S A) (k : ℕ) (s : S) (a : A) (s' : S) :
    M.stepDiscount k s a s' = match k with | 0 => 1 | t + 1 => M.discount t s a s' := rfl

/-- At `k = 0`, `NVMDP.stepDiscount` equals `1`. -/
@[simp, grind =] theorem NVMDP.stepDiscount_zero (M : NVMDP S A) (s : S) (a : A) (s' : S) :
    M.stepDiscount 0 s a s' = 1 := rfl

/-- At `k = t + 1`, `NVMDP.stepDiscount` equals `M.discount t s a s'`. -/
@[simp, grind =] theorem NVMDP.stepDiscount_succ (M : NVMDP S A) (t : ℕ) (s : S) (a : A) (s' : S) :
    M.stepDiscount (t + 1) s a s' = M.discount t s a s' := rfl

/-- A non-stationary randomized policy $\pi = (\pi_0, \pi_1, \dots)$. -/
abbrev Policy (S A : Type*) := ℕ → S → PMF A

/-- A policy is deterministic if at every time and state it places probability `1` on a single
action. -/
def IsDeterministicPolicy (π : Policy S A) : Prop := ∀ t s, ∃ a, π t s = PMF.pure a

/-- Definitional unfolding of `IsDeterministicPolicy`. -/
theorem isDeterministicPolicy_def (π : Policy S A) :
    IsDeterministicPolicy π = ∀ t s, ∃ a, π t s = PMF.pure a := rfl

/-- Characterization of `IsDeterministicPolicy`. -/
@[simp, grind =] theorem isDeterministicPolicy_iff {π : Policy S A} :
    IsDeterministicPolicy π ↔ ∀ t s, ∃ a, π t s = PMF.pure a := Iff.rfl

/-- Construct a deterministic policy from a time- and state-dependent action selector `f`. -/
noncomputable def deterministicPolicy (f : ℕ → S → A) : Policy S A := fun t s ↦ PMF.pure (f t s)

/-- Definitional unfolding of `deterministicPolicy`. -/
theorem deterministicPolicy_def (f : ℕ → S → A) :
    deterministicPolicy f = fun t s ↦ PMF.pure (f t s) := rfl

/-- Pointwise evaluation of `deterministicPolicy`. -/
@[simp, grind =] theorem deterministicPolicy_apply (f : ℕ → S → A) (t : ℕ) (s : S) :
    deterministicPolicy f t s = PMF.pure (f t s) := rfl

/-- Every policy constructed via `deterministicPolicy` is deterministic. -/
theorem isDeterministicPolicy_deterministicPolicy (f : ℕ → S → A) :
    IsDeterministicPolicy (deterministicPolicy f) := fun t s ↦ ⟨f t s, rfl⟩

/-- A policy is stationary if its action distribution at every time `t` coincides with time `0`. -/
def IsStationaryPolicy (π : Policy S A) : Prop := ∀ t s, π t s = π 0 s

/-- Definitional unfolding of `IsStationaryPolicy`. -/
theorem isStationaryPolicy_def (π : Policy S A) :
    IsStationaryPolicy π = ∀ t s, π t s = π 0 s := rfl

/-- Characterization of `IsStationaryPolicy`. -/
@[simp, grind =] theorem isStationaryPolicy_iff {π : Policy S A} :
    IsStationaryPolicy π ↔ ∀ t s, π t s = π 0 s := Iff.rfl

/-- Characterization of `IsStationaryPolicy` via existence of a time-independent decision rule. -/
theorem isStationaryPolicy_iff_exists {π : Policy S A} :
    IsStationaryPolicy π ↔ ∃ μ : S → PMF A, ∀ t s, π t s = μ s :=
  ⟨fun h ↦ ⟨π 0, h⟩, fun ⟨μ, hμ⟩ t s ↦ by rw [hμ t s, hμ 0 s]⟩

/-- Construct a stationary policy from a time-independent decision rule `μ : S → PMF A`. -/
def stationaryPolicy (μ : S → PMF A) : Policy S A := fun _ s ↦ μ s

/-- Definitional unfolding of `stationaryPolicy`. -/
theorem stationaryPolicy_def (μ : S → PMF A) : stationaryPolicy μ = fun _ s ↦ μ s := rfl

/-- Pointwise evaluation of `stationaryPolicy`. -/
@[simp, grind =] theorem stationaryPolicy_apply (μ : S → PMF A) (t : ℕ) (s : S) :
    stationaryPolicy μ t s = μ s := rfl

/-- Every policy constructed via `stationaryPolicy` is stationary. -/
theorem isStationaryPolicy_stationaryPolicy (μ : S → PMF A) :
    IsStationaryPolicy (stationaryPolicy μ) := fun _ _ ↦ rfl

/-- Time-shift an NVMDP forward by `k` steps, re-indexing step `t` to `k + t`. -/
def shiftNVMDP (M : NVMDP S A) (k : ℕ) : NVMDP S A where
  transition t s a := M.transition (k + t) s a
  reward t s a s' := M.reward (k + t) s a s'
  discount t s a s' := M.discount (k + t) s a s'

/-- Definitional unfolding of `shiftNVMDP`. -/
theorem shiftNVMDP_def (M : NVMDP S A) (k : ℕ) :
    shiftNVMDP M k = ⟨fun t s a ↦ M.transition (k + t) s a,
      fun t s a s' ↦ M.reward (k + t) s a s', fun t s a s' ↦ M.discount (k + t) s a s'⟩ := rfl

/-- Transition kernel of `shiftNVMDP`. -/
@[simp, grind =] theorem shiftNVMDP_transition (M : NVMDP S A) (k t : ℕ) (s : S) (a : A) :
    (shiftNVMDP M k).transition t s a = M.transition (k + t) s a := rfl

/-- Reward function of `shiftNVMDP`. -/
@[simp, grind =] theorem shiftNVMDP_reward (M : NVMDP S A) (k t : ℕ) (s : S) (a : A) (s' : S) :
    (shiftNVMDP M k).reward t s a s' = M.reward (k + t) s a s' := rfl

/-- Discount function of `shiftNVMDP`. -/
@[simp, grind =] theorem shiftNVMDP_discount (M : NVMDP S A) (k t : ℕ) (s : S) (a : A) (s' : S) :
    (shiftNVMDP M k).discount t s a s' = M.discount (k + t) s a s' := rfl

/-- Shifting an NVMDP by `0` leaves it unchanged. -/
@[simp] theorem shiftNVMDP_zero (M : NVMDP S A) : shiftNVMDP M 0 = M := by ext <;> simp

/-- Composition of two NVMDP time-shifts. -/
@[simp] theorem shiftNVMDP_shiftNVMDP (M : NVMDP S A) (k m : ℕ) :
    shiftNVMDP (shiftNVMDP M k) m = shiftNVMDP M (k + m) := by ext <;> simp [Nat.add_assoc]

/-- Time-shift a policy forward by `k` steps, re-indexing step `t` to `k + t`. -/
def shiftPolicy (π : Policy S A) (k : ℕ) : Policy S A := fun t s ↦ π (k + t) s

/-- Definitional unfolding of `shiftPolicy`. -/
theorem shiftPolicy_def (π : Policy S A) (k : ℕ) :
    shiftPolicy π k = fun t s ↦ π (k + t) s := rfl

/-- Pointwise evaluation of `shiftPolicy`. -/
@[simp, grind =] theorem shiftPolicy_apply (π : Policy S A) (k t : ℕ) (s : S) :
    shiftPolicy π k t s = π (k + t) s := rfl

/-- Shifting a policy by `0` leaves it unchanged. -/
@[simp] theorem shiftPolicy_zero (π : Policy S A) : shiftPolicy π 0 = π := by funext t s; simp

/-- Composition of two policy time-shifts. -/
@[simp] theorem shiftPolicy_shiftPolicy (π : Policy S A) (k m : ℕ) :
    shiftPolicy (shiftPolicy π k) m = shiftPolicy π (k + m) := by
  funext t s; simp [Nat.add_assoc]

/-- Deterministic policies are closed under time-shifting. -/
theorem isDeterministicPolicy_shiftPolicy {π : Policy S A} (hπ : IsDeterministicPolicy π)
    (k : ℕ) : IsDeterministicPolicy (shiftPolicy π k) := fun t s ↦ hπ (k + t) s

/-- Stationary policies are closed under time-shifting. -/
theorem isStationaryPolicy_shiftPolicy {π : Policy S A} (hπ : IsStationaryPolicy π)
    (k : ℕ) : IsStationaryPolicy (shiftPolicy π k) := fun t s ↦ by
  simp [hπ (k + t) s, hπ k s]

/-- Shifting a stationary policy leaves it invariant. -/
theorem shiftPolicy_eq_of_isStationaryPolicy {π : Policy S A} (hπ : IsStationaryPolicy π)
    (k : ℕ) : shiftPolicy π k = π := by
  funext t s; rw [shiftPolicy_apply, hπ (k + t) s, hπ t s]

/-! ### Cumulative discount products and discounted returns -/

/-- Cumulative discount product $\Gamma^\tau_{t, i} = \prod_{j=t}^{i-1}
\gamma_{j+1}(s_j, a_j, s_{j+1})$ along a trajectory `traj`, equal to `1` whenever `i ≤ t`. -/
def discountProd (M : NVMDP S A) (traj : ℕ → S × A) (t i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico t i, M.discount j (traj j).1 (traj j).2 (traj (j + 1)).1

/-- Definitional unfolding of `discountProd`. -/
theorem discountProd_def (M : NVMDP S A) (traj : ℕ → S × A) (t i : ℕ) :
    discountProd M traj t i =
      ∏ j ∈ Finset.Ico t i, M.discount j (traj j).1 (traj j).2 (traj (j + 1)).1 := rfl

/-- When `i ≤ t`, `discountProd M traj t i = 1`. -/
@[simp, grind =] theorem discountProd_of_le (M : NVMDP S A) (traj : ℕ → S × A) {t i : ℕ}
    (h : i ≤ t) : discountProd M traj t i = 1 := by simp [discountProd, Finset.Ico_eq_empty_of_le h]

/-- At equal endpoints, `discountProd M traj t t = 1`. -/
theorem discountProd_self (M : NVMDP S A) (traj : ℕ → S × A) (t : ℕ) :
    discountProd M traj t t = 1 := discountProd_of_le M traj le_rfl

/-- One-step cumulative discount product `discountProd M traj t (t + 1)`. -/
@[simp] theorem discountProd_succ_left (M : NVMDP S A) (traj : ℕ → S × A) (t : ℕ) :
    discountProd M traj t (t + 1) = M.discount t (traj t).1 (traj t).2 (traj (t + 1)).1 := by
  simp [discountProd]

/-- Right-endpoint splitting of `discountProd` for `t ≤ i`. -/
theorem discountProd_succ_right (M : NVMDP S A) (traj : ℕ → S × A) {t i : ℕ} (h : t ≤ i) :
    discountProd M traj t (i + 1) =
      discountProd M traj t i * M.discount i (traj i).1 (traj i).2 (traj (i + 1)).1 := by
  simp [discountProd, Finset.prod_Ico_succ_top h]

/-- Multiplicativity of `discountProd` across `t ≤ k ≤ i`. -/
theorem discountProd_mul_discountProd (M : NVMDP S A) (traj : ℕ → S × A) {t k i : ℕ}
    (htk : t ≤ k) (hki : k ≤ i) :
    discountProd M traj t k * discountProd M traj k i = discountProd M traj t i := by
  simpa [discountProd] using
    Finset.prod_Ico_consecutive
      (fun j ↦ M.discount j (traj j).1 (traj j).2 (traj (j + 1)).1) htk hki

/-- Left-endpoint splitting of `discountProd` for `t < i`. -/
theorem discountProd_succ_split (M : NVMDP S A) (traj : ℕ → S × A) {t i : ℕ} (h : t < i) :
    discountProd M traj t i =
      M.discount t (traj t).1 (traj t).2 (traj (t + 1)).1 * discountProd M traj (t + 1) i := by
  rw [← discountProd_mul_discountProd M traj (Nat.le_succ t) (Nat.succ_le_of_lt h),
    discountProd_succ_left]

/-- Nonnegativity of `discountProd` under nonnegative one-step discounts. -/
theorem discountProd_nonneg {M : NVMDP S A}
    (hγ : ∀ j s a s', 0 ≤ M.discount j s a s') (traj : ℕ → S × A) (t i : ℕ) :
    0 ≤ discountProd M traj t i := Finset.prod_nonneg fun j _ ↦ hγ j _ _ _

/-- Congruence of `discountProd` when two trajectories agree on `Finset.Icc t i`. -/
theorem discountProd_congr (M : NVMDP S A) {traj₁ traj₂ : ℕ → S × A} {t i : ℕ}
    (h : ∀ j, t ≤ j → j ≤ i → traj₁ j = traj₂ j) :
    discountProd M traj₁ t i = discountProd M traj₂ t i := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj; rw [h j hj.1 hj.2.le, h (j + 1) (by omega) hj.2]

/-- Time-shift invariance of `discountProd`. -/
theorem discountProd_shift (M : NVMDP S A) (traj : ℕ → S × A) (k t i : ℕ) :
    discountProd (shiftNVMDP M k) (fun n ↦ traj (k + n)) t i =
      discountProd M traj (k + t) (k + i) := by
  rcases le_or_gt i t with hit | hti
  · rw [discountProd_of_le _ _ hit, discountProd_of_le _ _ (Nat.add_le_add_left hit k)]
  · induction i, hti using Nat.le_induction with
    | base =>
      rw [discountProd_succ_left, shiftNVMDP_discount, Nat.add_succ k t,
        discountProd_succ_left]
    | succ m hm ih =>
      have hle : t ≤ m := Nat.le_of_succ_le hm
      rw [discountProd_succ_right _ _ hle, ih, shiftNVMDP_discount, ← Nat.add_assoc k m 1,
        discountProd_succ_right _ _ (Nat.add_le_add_left hle k)]

/-- Infinite-horizon discounted return $G_t(\tau_t) = \sum_{i=0}^\infty \Gamma^\tau_{t, t+i}
r_{t+i}(s_{t+i}, a_{t+i}, s_{t+i+1})$ along a trajectory `traj` starting at time `t`. -/
noncomputable def discountedReturn (M : NVMDP S A) (traj : ℕ → S × A) (t : ℕ) : ℝ :=
  ∑' i : ℕ, discountProd M traj t (t + i) *
    M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1

/-- Definitional unfolding of `discountedReturn`. -/
theorem discountedReturn_def (M : NVMDP S A) (traj : ℕ → S × A) (t : ℕ) :
    discountedReturn M traj t =
      ∑' i : ℕ, discountProd M traj t (t + i) *
        M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1 := rfl

/-- Congruence of `discountedReturn` when two trajectories agree from time `t` onward. -/
theorem discountedReturn_congr (M : NVMDP S A) {traj₁ traj₂ : ℕ → S × A} {t : ℕ}
    (h : ∀ k ≥ t, traj₁ k = traj₂ k) :
    discountedReturn M traj₁ t = discountedReturn M traj₂ t := by
  refine tsum_congr fun i ↦ ?_
  rw [discountProd_congr M (fun j hj _ ↦ h j hj),
    h (t + i) (Nat.le_add_right t i), h (t + i + 1) (by omega)]

/-- Time-shift invariance of `discountedReturn`. -/
theorem discountedReturn_shift (M : NVMDP S A) (traj : ℕ → S × A) (k t : ℕ) :
    discountedReturn (shiftNVMDP M k) (fun n ↦ traj (k + n)) t =
      discountedReturn M traj (k + t) := by
  refine tsum_congr fun i ↦ ?_
  rw [discountProd_shift, shiftNVMDP_reward, Nat.add_assoc k t i]; rfl

/-- One-step recursive unfolding of `discountedReturn` when the return series is summable. -/
theorem discountedReturn_succ {M : NVMDP S A} {traj : ℕ → S × A} {t : ℕ}
    (hsum : Summable (fun i : ℕ ↦ discountProd M traj t (t + i) *
      M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1)) :
    discountedReturn M traj t =
      M.reward t (traj t).1 (traj t).2 (traj (t + 1)).1 +
        M.discount t (traj t).1 (traj t).2 (traj (t + 1)).1 *
          discountedReturn M traj (t + 1) := by
  rw [discountedReturn_def, hsum.tsum_eq_zero_add]
  simp only [Nat.add_zero, discountProd_self, one_mul, discountedReturn_def, ← tsum_mul_left]
  congr 1; refine tsum_congr fun i ↦ ?_
  rw [discountProd_succ_split M traj (by omega)]
  have heq : t + (i + 1) = t + 1 + i := by omega
  rw [heq, mul_assoc]

/-- Finite-horizon $m$-step decomposition of `discountedReturn`. -/
theorem discountedReturn_eq_sum_range_add {M : NVMDP S A} {traj : ℕ → S × A} {t : ℕ}
    (hsum : ∀ k ≥ t, Summable (fun i : ℕ ↦ discountProd M traj k (k + i) *
      M.reward (k + i) (traj (k + i)).1 (traj (k + i)).2 (traj (k + i + 1)).1)) (m : ℕ) :
    discountedReturn M traj t =
      (∑ i ∈ Finset.range m, discountProd M traj t (t + i) *
        M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1) +
      discountProd M traj t (t + m) * discountedReturn M traj (t + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    rw [discountedReturn_succ (hsum (t + m) (Nat.le_add_right t m)), mul_add, ← mul_assoc,
      ← discountProd_succ_right M traj (Nat.le_add_right t m)]; rfl

/-! ### Maximal discount products, standing assumptions, and return bounds -/

/-- Supremum of the single-step discount rate $\gamma_{j+1}(s, a, s')$ over all transitions. -/
noncomputable def maxDiscount (M : NVMDP S A) (j : ℕ) : ℝ :=
  sSup (Set.range fun p : S × A × S ↦ M.discount j p.1 p.2.1 p.2.2)

/-- Definitional unfolding of `maxDiscount`. -/
theorem maxDiscount_def (M : NVMDP S A) (j : ℕ) :
    maxDiscount M j = sSup (Set.range fun p : S × A × S ↦ M.discount j p.1 p.2.1 p.2.2) := rfl

/-- Nonnegativity of `maxDiscount` under nonnegative discount rates. -/
theorem maxDiscount_nonneg {M : NVMDP S A} (hγ : ∀ j s a s', 0 ≤ M.discount j s a s') (j : ℕ) :
    0 ≤ maxDiscount M j := Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ hγ j p.1 p.2.1 p.2.2

/-- Upper bound `M.discount j s a s' ≤ maxDiscount M j` when the range is bounded above. -/
theorem discount_le_maxDiscount {M : NVMDP S A} {j : ℕ}
    (hbdd : BddAbove (Set.range fun p : S × A × S ↦ M.discount j p.1 p.2.1 p.2.2))
    (s : S) (a : A) (s' : S) : M.discount j s a s' ≤ maxDiscount M j :=
  le_csSup hbdd ⟨(s, a, s'), rfl⟩

/-- On finite state and action spaces, `M.discount j s a s' ≤ maxDiscount M j` holds. -/
theorem discount_le_maxDiscount_of_finite [Finite S] [Finite A] (M : NVMDP S A) (j : ℕ)
    (s : S) (a : A) (s' : S) : M.discount j s a s' ≤ maxDiscount M j :=
  discount_le_maxDiscount (Set.finite_range _).bddAbove s a s'

/-- Upper bound on `maxDiscount M j` from a uniform nonnegative upper bound `c ≥ 0`. -/
theorem maxDiscount_le_of_nonneg {M : NVMDP S A} {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s a s', M.discount j s a s' ≤ c) : maxDiscount M j ≤ c :=
  Real.sSup_le (fun _ ⟨p, hp⟩ ↦ hp ▸ h p.1 p.2.1 p.2.2) hc

/-- Time-shift invariance of `maxDiscount`. -/
theorem maxDiscount_shift (M : NVMDP S A) (k j : ℕ) :
    maxDiscount (shiftNVMDP M k) j = maxDiscount M (k + j) := rfl

/-- Product of maximal single-step discount rates $\prod_{j=t}^{m-1} \max_{s,a,s'}
\gamma_{j+1}(s, a, s')$. -/
noncomputable def maxDiscountProd (M : NVMDP S A) (t m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico t m, maxDiscount M j

/-- Definitional unfolding of `maxDiscountProd`. -/
theorem maxDiscountProd_def (M : NVMDP S A) (t m : ℕ) :
    maxDiscountProd M t m = ∏ j ∈ Finset.Ico t m, maxDiscount M j := rfl

/-- When `m ≤ t`, `maxDiscountProd M t m = 1`. -/
@[simp, grind =] theorem maxDiscountProd_of_le (M : NVMDP S A) {t m : ℕ} (h : m ≤ t) :
    maxDiscountProd M t m = 1 := by simp [maxDiscountProd, Finset.Ico_eq_empty_of_le h]

/-- At equal endpoints, `maxDiscountProd M t t = 1`. -/
theorem maxDiscountProd_self (M : NVMDP S A) (t : ℕ) :
    maxDiscountProd M t t = 1 := maxDiscountProd_of_le M le_rfl

/-- One-step maximal discount product `maxDiscountProd M t (t + 1) = maxDiscount M t`. -/
@[simp] theorem maxDiscountProd_succ_left (M : NVMDP S A) (t : ℕ) :
    maxDiscountProd M t (t + 1) = maxDiscount M t := by simp [maxDiscountProd]

/-- Right-endpoint splitting of `maxDiscountProd` for `t ≤ m`. -/
theorem maxDiscountProd_succ_right (M : NVMDP S A) {t m : ℕ} (h : t ≤ m) :
    maxDiscountProd M t (m + 1) = maxDiscountProd M t m * maxDiscount M m := by
  simp [maxDiscountProd, Finset.prod_Ico_succ_top h]

/-- Multiplicativity of `maxDiscountProd` across `t ≤ k ≤ m`. -/
theorem maxDiscountProd_mul_maxDiscountProd (M : NVMDP S A) {t k m : ℕ}
    (htk : t ≤ k) (hkm : k ≤ m) :
    maxDiscountProd M t k * maxDiscountProd M k m = maxDiscountProd M t m := by
  simpa [maxDiscountProd] using Finset.prod_Ico_consecutive (maxDiscount M) htk hkm

/-- Left-endpoint splitting of `maxDiscountProd` for `t < m`. -/
theorem maxDiscountProd_succ_split (M : NVMDP S A) {t m : ℕ} (h : t < m) :
    maxDiscountProd M t m = maxDiscount M t * maxDiscountProd M (t + 1) m := by
  rw [← maxDiscountProd_mul_maxDiscountProd M (Nat.le_succ t) (Nat.succ_le_of_lt h),
    maxDiscountProd_succ_left]

/-- Nonnegativity of `maxDiscountProd` under nonnegative discount rates. -/
theorem maxDiscountProd_nonneg {M : NVMDP S A}
    (hγ : ∀ j s a s', 0 ≤ M.discount j s a s') (t m : ℕ) :
    0 ≤ maxDiscountProd M t m := Finset.prod_nonneg fun j _ ↦ maxDiscount_nonneg hγ j

/-- Domination of `discountProd` by `maxDiscountProd` when discounts are nonnegative and bounded
above at each step. -/
theorem discountProd_le_maxDiscountProd {M : NVMDP S A}
    (hγ : ∀ j s a s', 0 ≤ M.discount j s a s')
    (hbdd : ∀ j, BddAbove (Set.range fun p : S × A × S ↦ M.discount j p.1 p.2.1 p.2.2))
    (traj : ℕ → S × A) (t m : ℕ) : discountProd M traj t m ≤ maxDiscountProd M t m := by
  rw [discountProd_def, maxDiscountProd_def]
  exact Finset.prod_le_prod₀ (fun j _ ↦ hγ j _ _ _)
    (fun j _ ↦ discount_le_maxDiscount (hbdd j) _ _ _)

/-- On finite state and action spaces, `discountProd` is bounded above by `maxDiscountProd`. -/
theorem discountProd_le_maxDiscountProd_of_finite [Finite S] [Finite A] {M : NVMDP S A}
    (hγ : ∀ j s a s', 0 ≤ M.discount j s a s') (traj : ℕ → S × A) (t m : ℕ) :
    discountProd M traj t m ≤ maxDiscountProd M t m :=
  discountProd_le_maxDiscountProd hγ (fun _ ↦ (Set.finite_range _).bddAbove) traj t m

/-- Time-shift invariance of `maxDiscountProd`. -/
theorem maxDiscountProd_shift (M : NVMDP S A) (k t m : ℕ) :
    maxDiscountProd (shiftNVMDP M k) t m = maxDiscountProd M (k + t) (k + m) := by
  rcases le_or_gt m t with hmt | htm
  · rw [maxDiscountProd_of_le _ hmt, maxDiscountProd_of_le _ (Nat.add_le_add_left hmt k)]
  · induction m, htm using Nat.le_induction with
    | base =>
      rw [maxDiscountProd_succ_left, maxDiscount_shift, Nat.add_succ k t,
        maxDiscountProd_succ_left]
    | succ r hr ih =>
      have hle : t ≤ r := Nat.le_of_succ_le hr
      rw [maxDiscountProd_succ_right _ hle, ih, maxDiscount_shift, ← Nat.add_assoc k r 1,
        maxDiscountProd_succ_right _ (Nat.add_le_add_left hle k)]

/-- Standing assumption of nonnegative discount rates: $\gamma_{t+1}(s, a, s') \ge 0$ for all
$t \ge 0$ and $(s, a, s')$, alongside $\gamma_0 = 1$ encoded by `NVMDP.stepDiscount`. -/
def HasNonnegDiscount (M : NVMDP S A) : Prop := ∀ t s a s', 0 ≤ M.discount t s a s'

/-- Definitional unfolding of `HasNonnegDiscount`. -/
theorem hasNonnegDiscount_def (M : NVMDP S A) :
    HasNonnegDiscount M = ∀ t s a s', 0 ≤ M.discount t s a s' := rfl

/-- Characterization of `HasNonnegDiscount`. -/
@[simp, grind =] theorem hasNonnegDiscount_iff {M : NVMDP S A} :
    HasNonnegDiscount M ↔ ∀ t s a s', 0 ≤ M.discount t s a s' := Iff.rfl

/-- Equivalence of `HasNonnegDiscount` with `stepDiscount 0 = 1` and `stepDiscount k ≥ 0`. -/
theorem hasNonnegDiscount_iff_stepDiscount (M : NVMDP S A) :
    HasNonnegDiscount M ↔
      (∀ s a s', M.stepDiscount 0 s a s' = 1) ∧ (∀ k s a s', 0 ≤ M.stepDiscount k s a s') := by
  refine ⟨fun h ↦ ⟨fun _ _ _ ↦ rfl, fun k s a s' ↦ ?_⟩, fun ⟨_, h⟩ t s a s' ↦ h (t + 1) s a s'⟩
  cases k with
  | zero => simp
  | succ t => exact h t s a s'

/-- Nonnegative discounting is preserved under time-shifting. -/
theorem hasNonnegDiscount_shiftNVMDP {M : NVMDP S A} (h : HasNonnegDiscount M) (k : ℕ) :
    HasNonnegDiscount (shiftNVMDP M k) := fun t s a s' ↦ h (k + t) s a s'

/-- Standing assumption of uniformly bounded rewards:
$\exists R_B > 0,\ |r_t(s, a, s')| \le R_B$. -/
def HasBoundedRewards (M : NVMDP S A) : Prop :=
  ∃ R_B : ℝ, 0 < R_B ∧ ∀ t s a s', |M.reward t s a s'| ≤ R_B

/-- Definitional unfolding of `HasBoundedRewards`. -/
theorem hasBoundedRewards_def (M : NVMDP S A) :
    HasBoundedRewards M = ∃ R_B : ℝ, 0 < R_B ∧ ∀ t s a s', |M.reward t s a s'| ≤ R_B := rfl

/-- Characterization of `HasBoundedRewards`. -/
@[simp, grind =] theorem hasBoundedRewards_iff {M : NVMDP S A} :
    HasBoundedRewards M ↔ ∃ R_B : ℝ, 0 < R_B ∧ ∀ t s a s', |M.reward t s a s'| ≤ R_B := Iff.rfl

/-- Bounded rewards are preserved under time-shifting. -/
theorem hasBoundedRewards_shiftNVMDP {M : NVMDP S A} (h : HasBoundedRewards M) (k : ℕ) :
    HasBoundedRewards (shiftNVMDP M k) := by
  rcases h with ⟨R_B, hR, h⟩; exact ⟨R_B, hR, fun t s a s' ↦ h (k + t) s a s'⟩

/-- Standing assumption of uniformly bounded cumulative discount sums: $\exists \Gamma_B > 0$
such that $\sum_{i=0}^\infty \Gamma^\tau_{t, t+i} \le \Gamma_B$ for all trajectories and times. -/
def HasBoundedDiscountSum (M : NVMDP S A) : Prop :=
  ∃ Γ_B : ℝ, 0 < Γ_B ∧ ∀ (traj : ℕ → S × A) (t : ℕ),
    Summable (fun i : ℕ ↦ discountProd M traj t (t + i)) ∧
    ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B

/-- Definitional unfolding of `HasBoundedDiscountSum`. -/
theorem hasBoundedDiscountSum_def (M : NVMDP S A) :
    HasBoundedDiscountSum M =
      ∃ Γ_B : ℝ, 0 < Γ_B ∧ ∀ (traj : ℕ → S × A) (t : ℕ),
        Summable (fun i : ℕ ↦ discountProd M traj t (t + i)) ∧
        ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B := rfl

/-- Characterization of `HasBoundedDiscountSum`. -/
@[simp, grind =] theorem hasBoundedDiscountSum_iff {M : NVMDP S A} :
    HasBoundedDiscountSum M ↔
      ∃ Γ_B : ℝ, 0 < Γ_B ∧ ∀ (traj : ℕ → S × A) (t : ℕ),
        Summable (fun i : ℕ ↦ discountProd M traj t (t + i)) ∧
        ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B := Iff.rfl

/-- Under nonnegative discount rates, `HasBoundedDiscountSum` is equivalent to uniform boundedness
of all finite partial sums $\sum_{i=0}^{N-1} \Gamma^\tau_{t, t+i} \le \Gamma_B$. -/
theorem hasBoundedDiscountSum_iff_partial_sums {M : NVMDP S A} (hγ : HasNonnegDiscount M) :
    HasBoundedDiscountSum M ↔
      ∃ Γ_B : ℝ, 0 < Γ_B ∧ ∀ (traj : ℕ → S × A) (t N : ℕ),
        ∑ i ∈ Finset.range N, discountProd M traj t (t + i) ≤ Γ_B := by
  refine ⟨fun ⟨Γ_B, hΓ, h⟩ ↦ ⟨Γ_B, hΓ, fun traj t N ↦ ?_⟩,
    fun ⟨Γ_B, hΓ, h⟩ ↦ ⟨Γ_B, hΓ, fun traj t ↦ ?_⟩⟩
  · exact ((h traj t).1.sum_le_tsum (Finset.range N)
      (fun i _ ↦ discountProd_nonneg hγ traj t (t + i))).trans (h traj t).2
  · exact ⟨summable_of_sum_range_le
      (fun i ↦ discountProd_nonneg hγ traj t (t + i)) (h traj t),
      Real.tsum_le_of_sum_range_le (fun i ↦ discountProd_nonneg hγ traj t (t + i)) (h traj t)⟩

/-- Uniformly bounded cumulative discount sums are preserved under time-shifting. -/
theorem hasBoundedDiscountSum_shiftNVMDP {M : NVMDP S A} (h : HasBoundedDiscountSum M) (k : ℕ) :
    HasBoundedDiscountSum (shiftNVMDP M k) := by
  rcases h with ⟨Γ_B, hΓ, h⟩; refine ⟨Γ_B, hΓ, fun traj t ↦ ?_⟩
  let traj' : ℕ → S × A := fun n ↦ traj (n - k)
  have hshift : (fun i : ℕ ↦ discountProd (shiftNVMDP M k) traj t (t + i)) =
      (fun i : ℕ ↦ discountProd M traj' (k + t) (k + t + i)) := by
    funext i
    have htraj : (fun n : ℕ ↦ traj' (k + n)) = traj := by funext n; simp [traj']
    have h1 := discountProd_shift M traj' k t (t + i)
    rw [htraj, ← Nat.add_assoc k t i] at h1; exact h1
  rw [hshift]; exact h traj' (k + t)

/-- Standing assumption of vanishing maximal discount products: for every time `t`,
$\lim_{m \to \infty} \prod_{j=t}^{m-1} \max_{s,a,s'} \gamma_{j+1}(s, a, s') = 0$. -/
def HasVanishingDiscountProd (M : NVMDP S A) : Prop :=
  ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m) atTop (𝓝 0)

/-- Definitional unfolding of `HasVanishingDiscountProd`. -/
theorem hasVanishingDiscountProd_def (M : NVMDP S A) :
    HasVanishingDiscountProd M =
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m) atTop (𝓝 0) := rfl

/-- Characterization of `HasVanishingDiscountProd`. -/
@[simp, grind =] theorem hasVanishingDiscountProd_iff {M : NVMDP S A} :
    HasVanishingDiscountProd M ↔
      ∀ t : ℕ, Tendsto (fun m : ℕ ↦ maxDiscountProd M t m) atTop (𝓝 0) := Iff.rfl

/-- Vanishing maximal discount products are preserved under time-shifting. -/
theorem hasVanishingDiscountProd_shiftNVMDP {M : NVMDP S A}
    (h : HasVanishingDiscountProd M) (k : ℕ) :
    HasVanishingDiscountProd (shiftNVMDP M k) := by
  intro t
  have h1 : (fun m : ℕ ↦ maxDiscountProd (shiftNVMDP M k) t m) =
      (fun m : ℕ ↦ maxDiscountProd M (k + t) (k + m)) :=
    funext fun m ↦ maxDiscountProd_shift M k t m
  have hadd : Tendsto (fun m : ℕ ↦ k + m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  rw [h1]; exact (h (k + t)).comp hadd

/-- An NVMDP is regular if it satisfies all four standing assumptions: nonnegative discounts,
uniformly bounded rewards, uniformly bounded discount sums, and vanishing maximal discount
products. -/
structure IsRegularNVMDP (M : NVMDP S A) : Prop where
  /-- Nonnegative single-step discount rates. -/
  nonnegDiscount : HasNonnegDiscount M
  /-- Uniformly bounded immediate rewards. -/
  boundedRewards : HasBoundedRewards M
  /-- Uniformly bounded cumulative discount factor sums. -/
  boundedDiscountSum : HasBoundedDiscountSum M
  /-- Vanishing maximal cumulative discount products. -/
  vanishingDiscountProd : HasVanishingDiscountProd M

/-- Regularity of an NVMDP is preserved under time-shifting. -/
theorem IsRegularNVMDP.shiftNVMDP {M : NVMDP S A} (h : IsRegularNVMDP M) (k : ℕ) :
    IsRegularNVMDP (Papers.arxiv_2511_17598.shiftNVMDP M k) where
  nonnegDiscount := hasNonnegDiscount_shiftNVMDP h.nonnegDiscount k
  boundedRewards := hasBoundedRewards_shiftNVMDP h.boundedRewards k
  boundedDiscountSum := hasBoundedDiscountSum_shiftNVMDP h.boundedDiscountSum k
  vanishingDiscountProd := hasVanishingDiscountProd_shiftNVMDP h.vanishingDiscountProd k

/-- Any NVMDP with bounded rewards and discount rates uniformly bounded in `[0, γ]` for some
`γ < 1` is regular. -/
theorem isRegularNVMDP_of_discount_lt_one {M : NVMDP S A}
    (hγ_nonneg : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ_le : ∀ t s a s', M.discount t s a s' ≤ γ) :
    IsRegularNVMDP M where
  nonnegDiscount := hγ_nonneg
  boundedRewards := hr
  boundedDiscountSum := by
    refine ⟨(1 - γ)⁻¹, inv_pos.2 (sub_pos.2 hγ1), fun traj t ↦ ?_⟩
    have hdom : ∀ i : ℕ, discountProd M traj t (t + i) ≤ γ ^ i := fun i ↦ by
      rw [discountProd_def]
      calc ∏ j ∈ Finset.Ico t (t + i), M.discount j (traj j).1 (traj j).2 (traj (j + 1)).1
        _ ≤ ∏ _ ∈ Finset.Ico t (t + i), γ :=
          Finset.prod_le_prod₀ (fun j _ ↦ hγ_nonneg j _ _ _) (fun j _ ↦ hγ_le j _ _ _)
        _ = γ ^ i := by simp
    have hgeom : Summable (fun i : ℕ ↦ γ ^ i) := summable_geometric_of_lt_one hγ0 hγ1
    have hsum := Summable.of_nonneg_of_le (fun i ↦ discountProd_nonneg hγ_nonneg traj t (t + i))
      hdom hgeom
    exact ⟨hsum, (hsum.tsum_le_tsum hdom hgeom).trans_eq (tsum_geometric_of_lt_one hγ0 hγ1)⟩
  vanishingDiscountProd := by
    intro t
    have hmax : ∀ j, maxDiscount M j ≤ γ := fun j ↦ maxDiscount_le_of_nonneg hγ0 (hγ_le j)
    have hbound : ∀ m : ℕ, 0 ≤ maxDiscountProd M t m ∧ maxDiscountProd M t m ≤ γ ^ (m - t) := by
      intro m; refine ⟨maxDiscountProd_nonneg hγ_nonneg t m, ?_⟩; rw [maxDiscountProd_def]
      calc ∏ j ∈ Finset.Ico t m, maxDiscount M j
        _ ≤ ∏ _ ∈ Finset.Ico t m, γ :=
          Finset.prod_le_prod₀ (fun j _ ↦ maxDiscount_nonneg hγ_nonneg j) (fun j _ ↦ hmax j)
        _ = γ ^ (m - t) := by simp
    have hsub : Tendsto (fun m : ℕ ↦ m - t) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + t, fun m hm ↦ by omega⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp hsub)
      (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)

/-- Summability of the infinite-horizon discounted return series along every trajectory under
nonnegative discounts, bounded rewards, and bounded cumulative discount sums. -/
theorem summable_discountedReturn {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (traj : ℕ → S × A) (t : ℕ) :
    Summable (fun i : ℕ ↦ discountProd M traj t (t + i) *
      M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1) := by
  rcases hr with ⟨R_B, _, hr_le⟩; rcases hΓ with ⟨Γ_B, _, hΓ_le⟩
  refine Summable.of_norm_bounded ((hΓ_le traj t).1.mul_right R_B) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ traj t (t + i))]
  exact mul_le_mul_of_nonneg_left (hr_le _ _ _ _) (discountProd_nonneg hγ traj t (t + i))

/-- Summability of `discountedReturn` for any regular NVMDP. -/
theorem IsRegularNVMDP.summable_discountedReturn {M : NVMDP S A} (hM : IsRegularNVMDP M)
    (traj : ℕ → S × A) (t : ℕ) :
    Summable (fun i : ℕ ↦ discountProd M traj t (t + i) *
      M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1) :=
  Papers.arxiv_2511_17598.summable_discountedReturn
    hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum traj t

/-- Trajectory-wise return bound $|G_t(\tau_t)| \le \left(\sum_{i=0}^\infty \Gamma^\tau_{t, t+i}
\right) R_B$. -/
theorem abs_discountedReturn_le_tsum_mul {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B : ℝ}
    (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B) {traj : ℕ → S × A} {t : ℕ}
    (hsum : Summable (fun i : ℕ ↦ discountProd M traj t (t + i))) :
    |discountedReturn M traj t| ≤ (∑' i : ℕ, discountProd M traj t (t + i)) * R_B := by
  have hbound : ∀ i : ℕ,
      ‖discountProd M traj t (t + i) *
        M.reward (t + i) (traj (t + i)).1 (traj (t + i)).2 (traj (t + i + 1)).1‖ ≤
      discountProd M traj t (t + i) * R_B := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ traj t (t + i))]
    exact mul_le_mul_of_nonneg_left (hr _ _ _ _) (discountProd_nonneg hγ traj t (t + i))
  simpa only [Real.norm_eq_abs, discountedReturn_def, tsum_mul_right] using
    tsum_of_norm_bounded (hsum.mul_right R_B).hasSum hbound

/-- Uniform trajectory return bound $|G_t(\tau_t)| \le \Gamma_B R_B$. -/
theorem abs_discountedReturn_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (traj : ℕ → S × A) (t : ℕ) : |discountedReturn M traj t| ≤ Γ_B * R_B :=
  (abs_discountedReturn_le_tsum_mul hγ hr (hΓ_sum traj t)).trans
    (mul_le_mul_of_nonneg_right (hΓ_le traj t) hR)

/-- Every regular NVMDP admits a positive uniform return bound $V_B > 0$ such that
$|G_t(\tau_t)| \le V_B$ for all trajectories and times. -/
theorem IsRegularNVMDP.abs_discountedReturn_le {M : NVMDP S A} (hM : IsRegularNVMDP M) :
    ∃ V_B : ℝ, 0 < V_B ∧ ∀ (traj : ℕ → S × A) (t : ℕ), |discountedReturn M traj t| ≤ V_B := by
  rcases hM.boundedRewards with ⟨R_B, hR, hr⟩
  rcases hM.boundedDiscountSum with ⟨Γ_B, hΓ, hΓ_sum⟩
  exact ⟨Γ_B * R_B, mul_pos hΓ hR, fun traj t ↦
    Papers.arxiv_2511_17598.abs_discountedReturn_le
      hM.nonnegDiscount hR.le hr (fun tr k ↦ (hΓ_sum tr k).1)
      (fun tr k ↦ (hΓ_sum tr k).2) traj t⟩

/-! ### Canonical Ionescu–Tulcea trajectory space and policy measures -/

/-- Canonical infinite-horizon trajectory space `(S × A)^ℕ` of state-action sequences, equipped
with the discrete-product $\sigma$-algebra to avoid `MeasurableSpace` diamonds on `S` or `A`. -/
def TrajSpace (S A : Type*) := ℕ → S × A

instance : CoeFun (TrajSpace S A) (fun _ ↦ ℕ → S × A) := ⟨fun ω ↦ ω⟩
instance : Coe (ℕ → S × A) (TrajSpace S A) := ⟨fun ω ↦ ω⟩
instance : Coe (TrajSpace S A) (ℕ → S × A) := ⟨fun ω ↦ ω⟩

/-- Extensionality for trajectories in `TrajSpace S A`. -/
@[ext]
theorem TrajSpace.ext {ω₁ ω₂ : TrajSpace S A} (h : ∀ n, ω₁ n = ω₂ n) : ω₁ = ω₂ := funext h

@[reducible]
instance instMeasurableSpaceTrajSpace (S A : Type*) : MeasurableSpace (TrajSpace S A) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤)

/-- One-step state-action transition PMF at time `n`. -/
noncomputable def stepPMF (M : NVMDP S A) (π : Policy S A) (n : ℕ) (sa : S × A) : PMF (S × A) :=
  (M.transition n sa.1 sa.2).bind fun s' ↦ (π (n + 1) s').map fun a' ↦ (s', a')

/-- Definitional unfolding of `stepPMF`. -/
theorem stepPMF_def (M : NVMDP S A) (π : Policy S A) (n : ℕ) (sa : S × A) :
    stepPMF M π n sa =
      (M.transition n sa.1 sa.2).bind fun s' ↦ (π (n + 1) s').map fun a' ↦ (s', a') := rfl

/-- Pointwise evaluation of `stepPMF`. -/
@[simp, grind =]
theorem stepPMF_apply (M : NVMDP S A) (π : Policy S A) (n : ℕ) (sa sa' : S × A) :
    stepPMF M π n sa sa' = M.transition n sa.1 sa.2 sa'.1 * π (n + 1) sa'.1 sa'.2 := by
  classical
  rcases sa' with ⟨s', a'⟩
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single s']
  · simp
  · intro s'' hs''; simp [hs''.symm]

/-- Time-shift invariance of `stepPMF`. -/
theorem stepPMF_shift (M : NVMDP S A) (π : Policy S A) (k n : ℕ) (sa : S × A) :
    stepPMF (shiftNVMDP M k) (shiftPolicy π k) n sa = stepPMF M π (k + n) sa := by
  ext ⟨s', a'⟩; simp [stepPMF_apply, Nat.add_assoc]

/-- One-step Markov transition kernel from finite trajectory prefixes up to time `n` to the
state-action pair at time `n + 1`, with respect to discrete coordinate $\sigma$-algebras. -/
noncomputable def stepKernel (M : NVMDP S A) (π : Policy S A) (n : ℕ) :
    @ProbabilityTheory.Kernel (Π _ : Finset.Iic n, S × A) (S × A)
      (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ S × A) (fun _ ↦ ⊤)) ⊤ :=
  @ProbabilityTheory.Kernel.mk (Π _ : Finset.Iic n, S × A) (S × A)
    (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ S × A) (fun _ ↦ ⊤)) ⊤
    (fun h ↦ @PMF.toMeasure (S × A) ⊤ (stepPMF M π n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)))
    (fun s _ ↦ (@measurable_pi_apply _ (fun _ : Finset.Iic n ↦ S × A) (fun _ ↦ ⊤)
      ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      (t := (fun sa ↦ @PMF.toMeasure (S × A) ⊤ (stepPMF M π n sa)) ⁻¹' s) trivial)

/-- Definitional unfolding of `stepKernel`. -/
theorem stepKernel_def (M : NVMDP S A) (π : Policy S A) (n : ℕ) :
    (stepKernel M π n : (Π _ : Finset.Iic n, S × A) → @Measure (S × A) ⊤) =
      fun h ↦ @PMF.toMeasure (S × A) ⊤ (stepPMF M π n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)) := rfl

/-- Pointwise evaluation of `stepKernel`. -/
@[simp, grind =]
theorem stepKernel_apply (M : NVMDP S A) (π : Policy S A) (n : ℕ)
    (h : Π _ : Finset.Iic n, S × A) :
    stepKernel M π n h =
      @PMF.toMeasure (S × A) ⊤ (stepPMF M π n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)) := rfl

instance instIsMarkovKernelStepKernel (M : NVMDP S A) (π : Policy S A) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (stepKernel M π n) where
  isProbabilityMeasure h :=
    @PMF.toMeasure.isProbabilityMeasure (S × A) ⊤
      (stepPMF M π n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩))

/-- Canonical Ionescu–Tulcea trajectory measure on `TrajSpace S A` starting at time `t` from
state-action pair `(s, a)` and following policy `π` in NVMDP `M`. -/
noncomputable def trajMeasureFromStateAction (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) : Measure (TrajSpace S A) :=
  @ProbabilityTheory.Kernel.traj (fun _ ↦ S × A) (fun _ ↦ ⊤)
    (stepKernel M π) (instIsMarkovKernelStepKernel M π) t (fun _ ↦ (s, a))

/-- Definitional unfolding of `trajMeasureFromStateAction`. -/
theorem trajMeasureFromStateAction_def (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) :
    trajMeasureFromStateAction M π t s a =
      @ProbabilityTheory.Kernel.traj (fun _ ↦ S × A) (fun _ ↦ ⊤)
        (stepKernel M π) (instIsMarkovKernelStepKernel M π) t (fun _ ↦ (s, a)) := rfl

instance instIsProbabilityMeasureTrajMeasureFromStateAction (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) :
    IsProbabilityMeasure (trajMeasureFromStateAction M π t s a) := by
  rw [trajMeasureFromStateAction_def]
  exact @ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure _ _ _ _
    (@ProbabilityTheory.Kernel.traj (fun _ ↦ S × A) (fun _ ↦ ⊤)
      (stepKernel M π) (instIsMarkovKernelStepKernel M π) t)
    inferInstance (fun _ ↦ (s, a))

/-- Canonical Ionescu–Tulcea trajectory measure on `TrajSpace S A` starting at time `t` from
state `s`, sampling initial action $a \sim \pi_t(\cdot \mid s)$ and following policy `π`. -/
noncomputable def trajMeasureFromState (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) : Measure (TrajSpace S A) :=
  @Measure.bind A (TrajSpace S A) ⊤ (instMeasurableSpaceTrajSpace S A)
    (@PMF.toMeasure A ⊤ (π t s)) (fun a ↦ trajMeasureFromStateAction M π t s a)

/-- Definitional unfolding of `trajMeasureFromState`. -/
theorem trajMeasureFromState_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    trajMeasureFromState M π t s =
      (@PMF.toMeasure A ⊤ (π t s)).bind (fun a ↦ trajMeasureFromStateAction M π t s a) := rfl

/-- Extend a constant prefix up to time `t` by a state-action pair `sa'` at time `t + 1`. -/
def stepPrefix (t : ℕ) (sa sa' : S × A) : Π _ : Finset.Iic (t + 1), S × A :=
  fun i ↦ if i.1 ≤ t then sa else sa'

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_eq_one {α : Type*} (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  have h1 : ENNReal.ofReal (∑' a, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal p)]
    simp [ENNReal.ofReal_toReal (p.apply_ne_top _), p.tsum_coe]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma pmf_summable_toReal_mul {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : Summable (fun a ↦ (p a).toReal * f a) := by
  refine Summable.of_norm_bounded ((pmf_summable_toReal p).mul_right C) fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg

private lemma pmf_abs_tsum_toReal_mul_le {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |∑' a, (p a).toReal * f a| ≤ C := by
  have hbound : ∀ a, ‖(p a).toReal * f a‖ ≤ (p a).toReal * C := fun a ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
  calc |∑' a, (p a).toReal * f a|
    _ ≤ ∑' a, (p a).toReal * C := by
      simpa only [Real.norm_eq_abs] using
        tsum_of_norm_bounded ((pmf_summable_toReal p).mul_right C).hasSum hbound
    _ = C := by rw [tsum_mul_right, pmf_tsum_toReal_eq_one p, one_mul]

private lemma lintegral_pmf_toMeasure_top {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (g : α → ℝ≥0∞) :
    ∫⁻ a, g a ∂p.toMeasure = ∑' a, p a * g a := by
  rw [← p.restrict_toMeasure_support, lintegral_countable g p.support_countable]
  have hsub : (∑' a : p.support, g a * p.toMeasure {a.1}) = ∑' a : p.support, p a.1 * g a.1 :=
    tsum_congr fun a ↦ by
      rw [p.toMeasure_apply_singleton a.1 (measurableSet_singleton a.1), mul_comm]
  rw [hsub]
  refine tsum_subtype_eq_of_support_subset (f := fun a ↦ p a * g a) fun a ha ↦ ?_
  by_contra hnot; exact ha (by simp [(p.apply_eq_zero_iff a).2 hnot])

private lemma summable_pmf_toReal_mul_of_integrable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) {f : α → ℝ} (hf : Integrable f p.toMeasure) :
    Summable (fun a ↦ (p a).toReal * f a) := by
  have hlt : ∫⁻ a, ‖f a‖ₑ ∂p.toMeasure < ∞ := hf.2
  rw [lintegral_pmf_toMeasure_top] at hlt
  refine Summable.of_norm ?_
  convert ENNReal.summable_toReal hlt.ne using 1
  ext a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

section ActionDisintegration

/-- Discrete measurable space on `A` for action disintegration. -/
local instance (priority := low) instMeasurableSpaceA : MeasurableSpace A := ⊤
local instance (priority := low) instMeasurableSingletonClassA :
    MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩

private noncomputable def actionTrajKernel (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    ProbabilityTheory.Kernel A (TrajSpace S A) where
  toFun a := trajMeasureFromStateAction M π t s a
  measurable' := fun _ _ ↦ trivial

private instance instIsMarkovKernelActionTrajKernel (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) : ProbabilityTheory.IsMarkovKernel (actionTrajKernel M π t s) where
  isProbabilityMeasure a := instIsProbabilityMeasureTrajMeasureFromStateAction M π t s a

instance instIsProbabilityMeasureTrajMeasureFromState (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) : IsProbabilityMeasure (trajMeasureFromState M π t s) where
  measure_univ := by
    have hbind : trajMeasureFromState M π t s =
        (π t s).toMeasure.bind (actionTrajKernel M π t s) := rfl
    rw [hbind, Measure.bind_apply MeasurableSet.univ (actionTrajKernel M π t s).aemeasurable]
    simp [measure_univ]

/-- Disintegration of `trajMeasureFromState` on measurable trajectory sets as an infinite sum over
initial actions. -/
theorem trajMeasureFromState_apply (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S)
    {E : Set (TrajSpace S A)} (hE : MeasurableSet E) :
    trajMeasureFromState M π t s E =
      ∑' a : A, π t s a * trajMeasureFromStateAction M π t s a E := by
  have hbind : trajMeasureFromState M π t s =
      (π t s).toMeasure.bind (actionTrajKernel M π t s) := rfl
  rw [hbind, Measure.bind_apply hE (actionTrajKernel M π t s).aemeasurable]
  exact lintegral_pmf_toMeasure_top (π t s) (fun a ↦ trajMeasureFromStateAction M π t s a E)

/-- On finite action spaces, `trajMeasureFromState` decomposes on measurable sets as a finite sum
over initial actions. -/
theorem trajMeasureFromState_eq_sum [Fintype A] (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S)
    {E : Set (TrajSpace S A)} (hE : MeasurableSet E) :
    trajMeasureFromState M π t s E =
      ∑ a : A, π t s a * trajMeasureFromStateAction M π t s a E := by
  rw [trajMeasureFromState_apply M π t s hE, tsum_fintype]

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- On finite action spaces, `trajMeasureFromState` equals the finite linear combination of
`trajMeasureFromStateAction` weighted by `π t s`. -/
theorem trajMeasureFromState_eq_sum_measures [Fintype A] (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) :
    trajMeasureFromState M π t s = ∑ a : A, π t s a • trajMeasureFromStateAction M π t s a := by
  ext E hE
  rw [trajMeasureFromState_eq_sum M π t s hE, measure_finset_sum_apply]
  simp [smul_apply, smul_eq_mul]

/-- Disintegration of trajectory expectations under `trajMeasureFromState` over the initial
action distribution `π t s`. -/
theorem integral_trajMeasureFromState (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S)
    {f : TrajSpace S A → ℝ} (hf : Integrable f (trajMeasureFromState M π t s)) :
    ∫ ω, f ω ∂(trajMeasureFromState M π t s) =
      ∑' a : A, (π t s a).toReal * ∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a) := by
  have hcomp : trajMeasureFromState M π t s =
      ((actionTrajKernel M π t s) ∘ₖ ProbabilityTheory.Kernel.const Unit (π t s).toMeasure) () := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]; rfl
  rw [hcomp] at hf ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hf, ProbabilityTheory.Kernel.const_apply]
  have hint_outer : Integrable
      (fun a : A ↦ ∫ ω, f ω ∂(actionTrajKernel M π t s a)) (π t s).toMeasure := by
    simpa [ProbabilityTheory.Kernel.const_apply] using hf.integral_comp
  rw [PMF.integral_eq_tsum _ _ hint_outer]; rfl

/-- On finite action spaces, trajectory expectations under `trajMeasureFromState` expand as a
finite sum over initial actions. -/
theorem integral_trajMeasureFromState_fintype [Fintype A] (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) {f : TrajSpace S A → ℝ}
    (hf : ∀ a : A, Integrable f (trajMeasureFromStateAction M π t s a)) :
    ∫ ω, f ω ∂(trajMeasureFromState M π t s) =
      ∑ a : A, (π t s a).toReal * ∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a) := by
  have hint : Integrable f (trajMeasureFromState M π t s) := by
    rw [trajMeasureFromState_eq_sum_measures, integrable_finsetSum_measure]
    exact fun a _ ↦ (hf a).smul_measure (PMF.apply_ne_top (π t s) a)
  rw [integral_trajMeasureFromState M π t s hint, tsum_fintype]

end ActionDisintegration

section DiscreteTraj

/-- Discrete measurable space on `S × A` for trajectory disintegration. -/
@[reducible]
local instance (priority := low) instMeasurableSpaceProdSA : MeasurableSpace (S × A) := ⊤

local instance (priority := low) instMeasurableSingletonClassProdSA :
    MeasurableSingletonClass (S × A) := ⟨fun _ ↦ trivial⟩

/-- Integral against `stepKernel M π n h` expressed as an infinite sum over next state-action
pairs. -/
theorem integral_stepKernel (M : NVMDP S A) (π : Policy S A) (n : ℕ)
    (h : Π _ : Finset.Iic n, S × A) {g : S × A → ℝ} (hg : Integrable g (stepKernel M π n h)) :
    ∫ sa', g sa' ∂(stepKernel M π n h) =
      ∑' sa' : S × A,
        (M.transition n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 sa'.1).toReal *
          (π (n + 1) sa'.1 sa'.2).toReal * g sa' := by
  rw [stepKernel_apply] at hg ⊢; rw [PMF.integral_eq_tsum _ g hg]
  exact tsum_congr fun sa' ↦ by rw [smul_eq_mul, stepPMF_apply, ENNReal.toReal_mul]

/-- On finite state and action spaces, the integral against `stepKernel M π n h` is a double finite
sum over `S` and `A`. -/
theorem integral_stepKernel_fintype [Fintype S] [Fintype A] (M : NVMDP S A) (π : Policy S A)
    (n : ℕ) (h : Π _ : Finset.Iic n, S × A) (g : S × A → ℝ) :
    ∫ sa', g sa' ∂(stepKernel M π n h) =
      ∑ s' : S, ∑ a' : A,
        (M.transition n (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s').toReal *
          (π (n + 1) s' a').toReal * g (s', a') := by
  rw [stepKernel_apply, PMF.integral_eq_sum _ g, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [smul_eq_mul, stepPMF_apply, ENNReal.toReal_mul]

private def glueStep (n : ℕ) (w : Π _ : Finset.Iic n, S × A) (sa' : S × A) :
    Π _ : Finset.Iic (n + 1), S × A :=
  IicProdIoc (X := fun _ ↦ S × A) n (n + 1)
    (w, MeasurableEquiv.piSingleton (X := fun _ ↦ S × A) n sa')

private lemma measurable_glueStep (n : ℕ) (w : Π _ : Finset.Iic n, S × A) :
    Measurable (glueStep n w) :=
  measurable_IicProdIoc.comp
    (measurable_const.prodMk (MeasurableEquiv.piSingleton (X := fun _ ↦ S × A) n).measurable)

private lemma partialTraj_succ_eq_map (M : NVMDP S A) (π : Policy S A) (n : ℕ)
    (w : Π _ : Finset.Iic n, S × A) :
    ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A) (stepKernel M π) n (n + 1) w =
      (stepPMF M π n (w ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure.map (glueStep n w) := by
  have h1 := ProbabilityTheory.Kernel.partialTraj_succ_self
    (X := fun _ ↦ S × A) (κ := stepKernel M π) n
  have hmeas_sing : Measurable (MeasurableEquiv.piSingleton (X := fun _ ↦ S × A) n) :=
    (MeasurableEquiv.piSingleton n).measurable
  have hmeas_glue : Measurable (IicProdIoc (X := fun _ ↦ S × A) n (n + 1)) :=
    measurable_IicProdIoc
  have hmeas_prod : Measurable (Prod.mk w : (Π _ : Finset.Ioc n (n + 1), S × A) → _) :=
    measurable_prodMk_left
  rw [h1, ProbabilityTheory.Kernel.map_apply _ hmeas_glue, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.map_apply _ hmeas_sing,
    stepKernel_apply, Measure.dirac_prod, Measure.map_map hmeas_prod hmeas_sing,
    Measure.map_map hmeas_glue (hmeas_prod.comp hmeas_sing)]
  rfl

private lemma partialTraj_succ_const (M : NVMDP S A) (π : Policy S A) (t : ℕ) (sa : S × A) :
    ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A) (stepKernel M π) t (t + 1)
      (fun _ ↦ sa) = (stepPMF M π t sa).toMeasure.map (stepPrefix t sa) := by
  rw [partialTraj_succ_eq_map]; congr 1; funext sa' ⟨i, hi⟩
  simp only [glueStep, IicProdIoc, MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, stepPrefix]
  split_ifs with hle
  · rfl
  · have heq : i = t + 1 := by rw [Finset.mem_Iic] at hi; omega
    subst heq; rfl

/-- Multi-step disintegration of `∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a)` at any
intermediate time `b ≥ t` via `ProbabilityTheory.Kernel.integral_traj_partialTraj`. -/
theorem integral_trajMeasureFromStateAction_partialTraj (M : NVMDP S A) (π : Policy S A)
    {t b : ℕ} (htb : t ≤ b) (s : S) (a : A) {f : TrajSpace S A → ℝ}
    (hf : Integrable f (trajMeasureFromStateAction M π t s a)) :
    ∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a) =
      ∫ x, ∫ y, f y
        ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) b x)
        ∂(ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel M π) t b (fun _ ↦ (s, a))) := by
  rw [trajMeasureFromStateAction_def] at hf ⊢
  exact (ProbabilityTheory.Kernel.integral_traj_partialTraj
    (X := fun _ ↦ S × A) (κ := stepKernel M π) htb hf).symm

/-- One-step disintegration of `∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a)` using
`ProbabilityTheory.Kernel.integral_traj_partialTraj` at `b = t + 1`. -/
theorem integral_trajMeasureFromStateAction_partialTraj_succ (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) {f : TrajSpace S A → ℝ}
    (hf : Integrable f (trajMeasureFromStateAction M π t s a)) :
    ∫ ω, f ω ∂(trajMeasureFromStateAction M π t s a) =
      ∑' s' : S, ∑' a' : A,
        (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          ∫ y, f y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) (t + 1)
            (stepPrefix t (s, a) (s', a'))) := by
  let g : (ℕ → S × A) → ℝ := fun y ↦ f y
  have hg : Integrable g (trajMeasureFromStateAction M π t s a) := hf
  change ∫ ω, g ω ∂(trajMeasureFromStateAction M π t s a) =
    ∑' s' : S, ∑' a' : A,
      (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
        ∫ y, g y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) (t + 1)
          (stepPrefix t (s, a) (s', a')))
  rw [integral_trajMeasureFromStateAction_partialTraj M π (Nat.le_succ t) s a hg,
    partialTraj_succ_const]
  let κ := stepKernel M π
  have hmeas_pref : Measurable (stepPrefix t (s, a)) :=
    measurable_pi_iff.2 fun _ ↦ (fun _ _ ↦ trivial)
  have hint_part : Integrable
      (fun x ↦ ∫ y, g y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1) x))
      ((stepPMF M π t (s, a)).toMeasure.map (stepPrefix t (s, a))) := by
    rw [← partialTraj_succ_const]
    rw [trajMeasureFromStateAction_def,
      ← ProbabilityTheory.Kernel.traj_comp_partialTraj
        (X := fun _ ↦ S × A) (κ := κ) (Nat.le_succ t)] at hg
    exact hg.integral_comp
  rw [integral_map hmeas_pref.aemeasurable hint_part.1]
  have hint_pmf : Integrable
      (fun sa' : S × A ↦ ∫ y, g y
        ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1)
          (stepPrefix t (s, a) sa')))
      (stepPMF M π t (s, a)).toMeasure := hint_part.comp_measurable hmeas_pref
  rw [PMF.integral_eq_tsum _ _ hint_pmf]
  have hsum_prod := summable_pmf_toReal_mul_of_integrable (stepPMF M π t (s, a)) hint_pmf
  simp_rw [smul_eq_mul]; rw [hsum_prod.tsum_prod]
  exact tsum_congr fun s' ↦ tsum_congr fun a' ↦ by rw [stepPMF_apply, ENNReal.toReal_mul]

private lemma map_shift_traj_const (M : NVMDP S A) (π : Policy S A) (m : ℕ)
    (x : Π _ : Finset.Iic m, S × A) :
    (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x).map
      (fun ω : ℕ → S × A ↦ (fun n : ℕ ↦ ω (m + n))) =
      ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
        (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) 0
        (fun _ : Finset.Iic 0 ↦ x ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
  let sa := x ⟨m, Finset.mem_Iic.2 le_rfl⟩
  let shiftTraj : (ℕ → S × A) → (ℕ → S × A) := fun ω n ↦ ω (m + n)
  have hshift_meas : Measurable shiftTraj :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (m + n)
  let shiftPref (b : ℕ) (w : Π _ : Finset.Iic (m + b), S × A) : Π _ : Finset.Iic b, S × A :=
    fun i ↦ w ⟨m + i.1, Finset.mem_Iic.2 (Nat.add_le_add_left (Finset.mem_Iic.1 i.2) m)⟩
  have hpref_meas (b : ℕ) : Measurable (shiftPref b) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hlim := ProbabilityTheory.Kernel.isProjectiveLimit_trajFun (X := fun _ ↦ S × A)
    (κ := stepKernel (shiftNVMDP M m) (shiftPolicy π m)) 0 (fun _ : Finset.Iic 0 ↦ sa)
  have hfam := ProbabilityTheory.Kernel.isProjectiveMeasureFamily_partialTraj
    (X := fun _ ↦ S × A) (stepKernel (shiftNVMDP M m) (shiftPolicy π m))
    (fun _ : Finset.Iic 0 ↦ sa)
  have hfin : ∀ i : Finset ℕ, IsFiniteMeasure (MeasureTheory.inducedFamily (X := fun _ ↦ S × A)
      (fun n ↦ ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) 0 n (fun _ : Finset.Iic 0 ↦ sa)) i) :=
    fun i ↦ by rw [MeasureTheory.inducedFamily]; exact Measure.isFiniteMeasure_map _ _
  nth_rw 2 [ProbabilityTheory.Kernel.traj_apply]
  refine (@MeasureTheory.IsProjectiveLimit.unique _ _ _ _ _ _ hfin hlim
    ((MeasureTheory.isProjectiveLimit_nat_iff hfam _).2 fun b ↦ ?_)).symm
  rw [MeasureTheory.inducedFamily_Iic]
  have hcomp_map :
      ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
        (stepKernel M π) m x).map shiftTraj).map
        (Preorder.frestrictLe (π := fun _ ↦ S × A) b) =
      ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
        (stepKernel M π) m x).map
        (Preorder.frestrictLe (π := fun _ ↦ S × A) (m + b))).map (shiftPref b) := by
    rw [Measure.map_map (Preorder.measurable_frestrictLe b) hshift_meas,
      Measure.map_map (hpref_meas b) (Preorder.measurable_frestrictLe (m + b))]; rfl
  rw [hcomp_map, ProbabilityTheory.Kernel.traj_map_frestrictLe_apply]; clear hcomp_map
  induction b with
  | zero =>
    have hpt0 : (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel M π) m (m + 0) x) = Measure.dirac x :=
      DFunLike.congr_fun (ProbabilityTheory.Kernel.partialTraj_self
        (X := fun _ ↦ S × A) (κ := stepKernel M π) m) x
    rw [hpt0, ProbabilityTheory.Kernel.partialTraj_self, ProbabilityTheory.Kernel.id_apply]
    have hshift0 : shiftPref 0 x = fun _ : Finset.Iic 0 ↦ sa := by
      funext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi); subst hi0; rfl
    classical
    ext E hE
    rw [Measure.map_apply (hpref_meas 0) hE, Measure.dirac_apply' _ hE,
      Measure.dirac_apply' _ (hpref_meas 0 hE),
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, hshift0]; rfl
  | succ b ih =>
    have hle : m ≤ m + b := Nat.le_add_right m b
    have hpt_succ : (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel M π) m (m + (b + 1)) x) =
        (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel M π) (m + b) (m + b + 1) ∘ₖ
          ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
            (stepKernel M π) m (m + b)) x :=
      DFunLike.congr_fun (ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
        (X := fun _ ↦ S × A) (κ := stepKernel M π) hle) x
    rw [hpt_succ, ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
        (X := fun _ ↦ S × A) (κ := stepKernel (shiftNVMDP M m) (shiftPolicy π m)) (Nat.zero_le b),
      ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.comp_apply, ← ih]
    have hstep_comm : ∀ w : Π _ : Finset.Iic (m + b), S × A,
        (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel M π) (m + b) (m + b + 1) w).map (shiftPref (b + 1)) =
        ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) b (b + 1) (shiftPref b w) := by
      intro w
      rw [partialTraj_succ_eq_map, partialTraj_succ_eq_map, stepPMF_shift M π m b _]
      have hfun : shiftPref (b + 1) ∘ glueStep (m + b) w = glueStep b (shiftPref b w) := by
        funext sa' ⟨i, hi⟩
        simp only [Function.comp_apply, shiftPref, glueStep, IicProdIoc,
          MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; omega
        · exfalso; omega
        · have hi_eq : i = b + 1 := by rw [Finset.mem_Iic] at hi; omega
          subst hi_eq; rfl
      ext E hE
      rw [Measure.map_apply (hpref_meas (b + 1)) hE,
        Measure.map_apply (measurable_glueStep (m + b) w) (hpref_meas (b + 1) hE),
        Measure.map_apply (measurable_glueStep b (shiftPref b w)) hE, ← Set.preimage_comp, hfun]
    ext E hE
    rw [Measure.map_apply (hpref_meas (b + 1)) hE,
      Measure.bind_apply (hpref_meas (b + 1) hE)
        (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel M π) (m + b) (m + b + 1)).measurable.aemeasurable,
      Measure.bind_apply hE
        (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) b (b + 1)).measurable.aemeasurable,
      lintegral_map ((ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) b (b + 1)).measurable_coe hE)
        (hpref_meas b)]
    exact lintegral_congr fun w ↦ by rw [← hstep_comm w, Measure.map_apply (hpref_meas (b + 1)) hE]

private def liftPrefix (m : ℕ) (x : Π _ : Finset.Iic m, S × A) (z : ℕ → S × A) : ℕ → S × A :=
  Function.updateFinset (fun n ↦ z (n - m)) (Finset.Iic m) x

private lemma measurable_liftPrefix (m : ℕ) (x : Π _ : Finset.Iic m, S × A) :
    Measurable (liftPrefix m x) := by
  rw [measurable_pi_iff]; intro n
  by_cases hn : n ∈ Finset.Iic m
  · have hconst : (fun z : ℕ → S × A ↦ liftPrefix m x z n) = fun _ ↦ x ⟨n, hn⟩ := by
      funext z; simp [liftPrefix, Function.updateFinset, hn]
    rw [hconst]; exact measurable_const
  · have hvar : (fun z : ℕ → S × A ↦ liftPrefix m x z n) = fun z ↦ z (n - m) := by
      funext z; simp [liftPrefix, Function.updateFinset, hn]
    rw [hvar]; exact measurable_pi_apply (n - m)

private lemma ae_coord_eq_of_traj (M : NVMDP S A) (π : Policy S A) (m : ℕ)
    (x : Π _ : Finset.Iic m, S × A) (i : Finset.Iic m) :
    ∀ᵐ y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x),
      y i.1 = x i := by
  rw [ae_iff]
  have hmeas : MeasurableSet {y : ℕ → S × A | y i.1 = x i} := by
    change MeasurableSet ((fun f : ℕ → S × A ↦ f i.1) ⁻¹' {x i})
    exact measurable_pi_apply i.1 (measurableSet_singleton (x i))
  nth_rw 1 [← ProbabilityTheory.Kernel.traj_map_updateFinset
    (X := fun _ ↦ S × A) (κ := stepKernel M π) x]
  change (Measure.map (fun y ↦ Function.updateFinset y (Finset.Iic m) x)
    (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x))
    {y : ℕ → S × A | y i.1 = x i}ᶜ = 0
  rw [Measure.map_apply measurable_updateFinset_left hmeas.compl]
  have hemp :
      (Function.updateFinset · (Finset.Iic m) x) ⁻¹' {y : ℕ → S × A | y i.1 = x i}ᶜ = ∅ := by
    ext y; simp [Function.updateFinset, i.2]
  rw [hemp, measure_empty]

private lemma integral_traj_of_dependsOn_ge (M : NVMDP S A) (π : Policy S A) (m : ℕ)
    {g : (ℕ → S × A) → ℝ} (hg_dep : ∀ y₁ y₂, (∀ k ≥ m, y₁ k = y₂ k) → g y₁ = g y₂)
    {x₁ x₂ : Π _ : Finset.Iic m, S × A}
    (hx : x₁ ⟨m, Finset.mem_Iic.2 le_rfl⟩ = x₂ ⟨m, Finset.mem_Iic.2 le_rfl⟩)
    (hg_meas1 : AEStronglyMeasurable g
      (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x₁)) :
    ∫ y, g y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x₁) =
      ∫ y, g y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x₂) := by
  let sa := x₁ ⟨m, Finset.mem_Iic.2 le_rfl⟩
  let μ₀ := ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
    (stepKernel (shiftNVMDP M m) (shiftPolicy π m)) 0 (fun _ : Finset.Iic 0 ↦ sa)
  let h : (ℕ → S × A) → ℝ := fun z ↦ g (fun n ↦ z (n - m))
  let shiftTraj : (ℕ → S × A) → (ℕ → S × A) := fun ω n ↦ ω (m + n)
  have hshift_meas : Measurable shiftTraj :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (m + n)
  have hae0 : ∀ᵐ z ∂μ₀, z 0 = sa :=
    ae_coord_eq_of_traj (shiftNVMDP M m) (shiftPolicy π m) 0 (fun _ : Finset.Iic 0 ↦ sa)
      ⟨0, Finset.mem_Iic.2 le_rfl⟩
  have hlift_ae : (g ∘ liftPrefix m x₁) =ᵐ[μ₀] h := by
    filter_upwards [hae0] with z hz0
    refine hg_dep _ _ fun k hk ↦ ?_
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [liftPrefix, Function.updateFinset, sa, hz0]
    · have hk_not : k ∉ Finset.Iic m := by rw [Finset.mem_Iic]; omega
      simp [liftPrefix, Function.updateFinset, hk_not]
  have hh : AEStronglyMeasurable h μ₀ := by
    have hmap1 : (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x₁).map
        shiftTraj = μ₀ := map_shift_traj_const M π m x₁
    have hcomp_upd : (liftPrefix m x₁ ∘ shiftTraj) =
        (Function.updateFinset · (Finset.Iic m) x₁) := by
      funext y n; simp only [Function.comp_apply, liftPrefix, shiftTraj, Function.updateFinset]
      split_ifs with hmem_n
      · rfl
      · rw [Finset.mem_Iic, not_le] at hmem_n; rw [Nat.add_sub_of_le (Nat.le_of_lt hmem_n)]
    have hg_meas1' : AEStronglyMeasurable g (μ₀.map (liftPrefix m x₁)) := by
      rw [← hmap1, Measure.map_map (measurable_liftPrefix m x₁) hshift_meas, hcomp_upd,
        ProbabilityTheory.Kernel.traj_map_updateFinset
          (X := fun _ ↦ S × A) (κ := stepKernel M π) x₁]
      exact hg_meas1
    exact (hg_meas1'.comp_measurable (measurable_liftPrefix m x₁)).congr hlift_ae
  have eval_eq : ∀ x : Π _ : Finset.Iic m, S × A,
      x ⟨m, Finset.mem_Iic.2 le_rfl⟩ = sa →
      ∫ y, g y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x) =
        ∫ z, h z ∂μ₀ := by
    intro x hx_sa
    have hmap := map_shift_traj_const M π m x; rw [hx_sa] at hmap
    have hcomp_ae : g =ᵐ[ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) m x]
        (fun y ↦ h (shiftTraj y)) := by
      filter_upwards [ae_coord_eq_of_traj M π m x ⟨m, Finset.mem_Iic.2 le_rfl⟩] with y hym
      refine hg_dep _ _ fun k hk ↦ ?_
      rcases eq_or_lt_of_le hk with rfl | hgt
      · simp [hym, hx_sa, shiftTraj]
      · simp [shiftTraj, Nat.add_sub_of_le hk]
    have hh_map : AEStronglyMeasurable h
        ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
          (stepKernel M π) m x).map shiftTraj) := by rwa [hmap]
    rw [integral_congr_ae hcomp_ae, ← integral_map hshift_meas.aemeasurable hh_map, hmap]
  rw [eval_eq x₁ rfl, eval_eq x₂ hx.symm]

private lemma integrable_traj_stepPrefix (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A)
    {s' : S} {a' : A} (hs' : M.transition t s a s' ≠ 0) (ha' : π (t + 1) s' a' ≠ 0)
    {f : (ℕ → S × A) → ℝ} (hf : Integrable f (trajMeasureFromStateAction M π t s a)) :
    Integrable f (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) (t + 1)
      (stepPrefix t (s, a) (s', a'))) := by
  let κ := stepKernel M π
  have hmeas_pref : Measurable (stepPrefix t (s, a)) :=
    measurable_pi_iff.2 fun _ ↦ (fun _ _ ↦ trivial)
  have hmeas_traj : Measurable (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1)) :=
    (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1)).measurable
  have hint_bind : Integrable f ((stepPMF M π t (s, a)).toMeasure.bind
      (fun sa' ↦ ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1)
        (stepPrefix t (s, a) sa'))) := by
    rw [← Measure.bind_map hmeas_pref.aemeasurable hmeas_traj.aemeasurable,
      ← partialTraj_succ_const, ← ProbabilityTheory.Kernel.comp_apply,
      ProbabilityTheory.Kernel.traj_comp_partialTraj
        (X := fun _ ↦ S × A) (κ := κ) (Nat.le_succ t), ← trajMeasureFromStateAction_def]
    exact hf
  have hae_int := ((integrable_comp_iff (a := ())
    (κ := ProbabilityTheory.Kernel.const Unit (stepPMF M π t (s, a)).toMeasure)
    (η := (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1)).comap
      (stepPrefix t (s, a)) hmeas_pref) hint_bind.1).1 hint_bind).1
  rw [ae_iff] at hae_int
  by_contra hnot
  have hsub : {(s', a')} ⊆ {sa' | ¬ Integrable f
      (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1) (stepPrefix t (s, a) sa'))} :=
    fun z hz ↦ by rw [Set.mem_singleton_iff] at hz; subst hz; exact hnot
  have hm0 := measure_mono_null hsub hae_int
  rw [ProbabilityTheory.Kernel.const_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.apply_eq_zero_iff,
    PMF.mem_support_iff, stepPMF_apply] at hm0
  exact hm0 (mul_ne_zero hs' ha')

/-- One-step disintegration of trajectory expectations of functions depending on
`(ω t, ω (t + 1))` and the tail coordinates `k ≥ t + 1`, proved via
`ProbabilityTheory.Kernel.integral_traj_partialTraj`. -/
theorem integral_trajMeasureFromStateAction_oneStep (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) (Φ : (S × A) → (S × A) → TrajSpace S A → ℝ)
    (hdep : ∀ s' a' y₁ y₂,
      (∀ k ≥ t + 1, y₁ k = y₂ k) → Φ (s, a) (s', a') y₁ = Φ (s, a) (s', a') y₂)
    (hint : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a)) :
    ∫ ω, Φ (ω t) (ω (t + 1)) ω ∂(trajMeasureFromStateAction M π t s a) =
      ∑' s' : S, ∑' a' : A,
        (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          ∫ y, Φ (s, a) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a') := by
  let Φ' : (S × A) → (S × A) → (ℕ → S × A) → ℝ := fun u v y ↦ Φ u v y
  have hint' : Integrable (fun ω : ℕ → S × A ↦ Φ' (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) := hint
  change ∫ ω, Φ' (ω t) (ω (t + 1)) ω ∂(trajMeasureFromStateAction M π t s a) =
    ∑' s' : S, ∑' a' : A,
      (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
        ∫ y, Φ' (s, a) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a')
  rw [integral_trajMeasureFromStateAction_partialTraj_succ M π t s a hint']
  refine tsum_congr fun s' ↦ tsum_congr fun a' ↦ ?_
  by_cases hzero : M.transition t s a s' = 0 ∨ π (t + 1) s' a' = 0
  · rcases hzero with h0 | h0 <;> simp [h0]
  push Not at hzero; congr 1
  let κ := stepKernel M π
  let x₁ : Π _ : Finset.Iic (t + 1), S × A := stepPrefix t (s, a) (s', a')
  let x₂ : Π _ : Finset.Iic (t + 1), S × A := fun _ ↦ (s', a')
  have hint_x1 := integrable_traj_stepPrefix M π t s a hzero.1 hzero.2 hint'
  have hae_t : ∀ᵐ y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1) x₁),
      y t = (s, a) := by
    simpa [x₁, stepPrefix] using
      ae_coord_eq_of_traj M π (t + 1) x₁ ⟨t, Finset.mem_Iic.2 (Nat.le_succ t)⟩
  have hae_t1 : ∀ᵐ y ∂(ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1) x₁),
      y (t + 1) = (s', a') := by
    simpa [x₁, stepPrefix] using
      ae_coord_eq_of_traj M π (t + 1) x₁ ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩
  have hae_eq : (fun y : ℕ → S × A ↦ Φ' (y t) (y (t + 1)) y) =ᵐ[
      ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) κ (t + 1) x₁] Φ' (s, a) (s', a') := by
    filter_upwards [hae_t, hae_t1] with y hyt hyt1; rw [hyt, hyt1]
  have hx12 : x₁ ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩ = x₂ ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩ := by
    simp [x₁, x₂, stepPrefix]
  rw [integral_congr_ae hae_eq,
    integral_traj_of_dependsOn_ge M π (t + 1) (hdep s' a') hx12 (hint_x1.1.congr hae_eq),
    trajMeasureFromStateAction_def]; rfl

end DiscreteTraj

end CoreDefs

end Papers.arxiv_2511_17598
