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

public import Papers.arxiv_2511_17598.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Value Functions, Uniform Bounds, and Bellman Recursions for NVMDPs

This module formalizes Section 2.1 of Zhizuo Chen and Theodore T. Allen,
*Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement Learning*
(`arXiv:2511.17598v2`), in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Value functions and expected immediate rewards**: `stateValue` ($V^\pi_t(s)$),
`actionValue` ($Q^\pi_t(s, a)$), `advantage`
   ($A^\pi_t(s, a)$), and `avgReward` ($\bar{r}_t(s, a)$), together with finite-sum
   specializations and reward bounds.
2. **Measurability, integrability, uniform value bounds, and time-shift invariance**:
   measurability and trajectory integrability of `discountedReturn` under `HasNonnegDiscount`,
   `HasBoundedRewards`, and `HasBoundedDiscountSum`; uniform bounds `abs_stateValue_le`,
   `abs_actionValue_le`, `abs_advantage_le`, and
   `IsRegularNVMDP.exists_value_bound`; and time-shift invariance `avgReward_shift`,
   `actionValue_shift`, `stateValue_shift`, and `advantage_shift`.
3. **One-step Bellman policy evaluation equations (Lemma 2.1)**:
   `stateValue_eq_tsum_actionValue` and `stateValue_eq_sum_actionValue`,
   `tsum_action_mul_advantage_eq_zero`, `actionValue_eq_tsum_transition` and
   `actionValue_eq_sum_transition`, and `actionValue_eq_avgReward_add`.
4. **Average-reward value representations (Lemma 2.2) and
   finite-horizon rollouts**: `stateValue_eq_integral_avgReward`,
   `actionValue_eq_integral_avgReward`, and $m$-step rollout identities
   `stateValue_eq_sum_range_add`, `actionValue_eq_sum_range_add`,
   `stateValue_eq_sum_range_add_stateValue`, and `actionValue_eq_sum_range_add_stateValue`.

## Main declarations

* **Value functions & immediate rewards**: `stateValue`, `actionValue`, `advantage`,
  `avgReward`, `avgReward_eq_sum`, `summable_avgReward`, `abs_avgReward_le`.
* **Integrability, uniform bounds & time-shift invariance**:
  `integrable_discountedReturn_trajMeasureFromStateAction`,
  `integrable_discountedReturn_trajMeasureFromState`, `abs_stateValue_le`, `abs_actionValue_le`,
  `abs_advantage_le`, `IsRegularNVMDP.exists_value_bound`, `avgReward_shift`, `actionValue_shift`,
  `stateValue_shift`, `advantage_shift`.
* **Lemma 2.1 (Bellman policy evaluation)**: `stateValue_eq_tsum_actionValue`,
  `stateValue_eq_sum_actionValue`, `tsum_action_mul_advantage_eq_zero`,
  `sum_action_mul_advantage_eq_zero`, `actionValue_eq_tsum_transition`,
  `actionValue_eq_sum_transition`, `actionValue_eq_avgReward_add`,
  `actionValue_eq_avgReward_add_sum`.
* **Lemma 2.2 & $m$-step rollouts**: `stateValue_eq_integral_avgReward`,
  `actionValue_eq_integral_avgReward`, `stateValue_eq_sum_range_add`,
  `actionValue_eq_sum_range_add`, `stateValue_eq_sum_range_add_stateValue`,
  `actionValue_eq_sum_range_add_stateValue`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`):
  * `\label{sec:nvmdp-fda}`: section overview and value function definitions.
  * `\label{sv-nvmdp}`, `\label{adv-nvmdp}`: `stateValue`, `actionValue`,
    `advantage`.
  * `\label{sv-av-bnd}`: `abs_stateValue_le`, `abs_actionValue_le`, `abs_advantage_le`,
    `IsRegularNVMDP.exists_value_bound`.
  * `\label{thm:sv-av-nvmdp}`:
    `stateValue_eq_tsum_actionValue`, `stateValue_eq_sum_actionValue`,
    `actionValue_eq_tsum_transition`, `actionValue_eq_sum_transition`.
  * `\label{avg-rwd-nvmdp}`, `\label{av-iter-nvmdp-e}`: `avgReward`, `avgReward_eq_sum`,
    `actionValue_eq_avgReward_add`.
  * `\label{thm:sv-av-avgrwd-nvmdp}`: `stateValue_eq_integral_avgReward`,
    `actionValue_eq_integral_avgReward`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_17598

section ValueDefs

variable {S A : Type*}

/-! ### Value functions and expected immediate rewards -/

/-- State-value function $V^\pi_t(s) = \mathbb{E}^\pi[G_t(\tau_t) \mid s_t = s]$ at time `t`
and state `s` under policy `π`. -/
noncomputable def stateValue (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) : ℝ :=
  ∫ ω, discountedReturn M ω t ∂(trajMeasureFromState M π t s)

/-- Definitional unfolding of `stateValue`. -/
theorem stateValue_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    stateValue M π t s = ∫ ω, discountedReturn M ω t ∂(trajMeasureFromState M π t s) := rfl

/-- Action-value function $Q^\pi_t(s, a) = \mathbb{E}^\pi[G_t(\tau_t) \mid s_t = s, a_t = a]$ at
time `t` for state-action pair `(s, a)` under policy `π`. -/
noncomputable def actionValue (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) : ℝ :=
  ∫ ω, discountedReturn M ω t ∂(trajMeasureFromStateAction M π t s a)

/-- Definitional unfolding of `actionValue`. -/
theorem actionValue_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a =
      ∫ ω, discountedReturn M ω t ∂(trajMeasureFromStateAction M π t s a) := rfl

/-- Advantage function $A^\pi_t(s, a) = Q^\pi_t(s, a) - V^\pi_t(s)$. -/
noncomputable def advantage (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) : ℝ :=
  actionValue M π t s a - stateValue M π t s

/-- Definitional unfolding of `advantage`. -/
theorem advantage_def (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    advantage M π t s a = actionValue M π t s a - stateValue M π t s := rfl

/-- Pointwise evaluation of `advantage`. -/
@[simp, grind =] theorem advantage_apply (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    advantage M π t s a = actionValue M π t s a - stateValue M π t s := rfl

/-- Expected immediate reward
$\bar{r}_t(s, a) = \mathbb{E}^{s' \sim p_t(\cdot \mid s, a)}[r_t(s, a, s')]$. -/
noncomputable def avgReward (M : NVMDP S A) (t : ℕ) (s : S) (a : A) : ℝ :=
  ∑' s' : S, (M.transition t s a s').toReal * M.reward t s a s'

/-- Definitional unfolding of `avgReward`. -/
theorem avgReward_def (M : NVMDP S A) (t : ℕ) (s : S) (a : A) :
    avgReward M t s a = ∑' s' : S, (M.transition t s a s').toReal * M.reward t s a s' := rfl

/-- On finite state spaces, `avgReward` expands as a finite sum over next states. -/
theorem avgReward_eq_sum [Fintype S] (M : NVMDP S A) (t : ℕ) (s : S) (a : A) :
    avgReward M t s a = ∑ s' : S, (M.transition t s a s').toReal * M.reward t s a s' := by
  rw [avgReward_def, tsum_fintype]

private lemma pmf_summable_toReal' {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_eq_one' {α : Type*} (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  have h1 : ENNReal.ofReal (∑' a, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal' p)]
    simp [ENNReal.ofReal_toReal (p.apply_ne_top _), p.tsum_coe]
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma pmf_summable_toReal_mul' {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : Summable (fun a ↦ (p a).toReal * f a) := by
  refine Summable.of_norm_bounded ((pmf_summable_toReal' p).mul_right C) fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg

private lemma pmf_abs_tsum_toReal_mul_le' {α : Type*} (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |∑' a, (p a).toReal * f a| ≤ C := by
  have hb : ∀ a, ‖(p a).toReal * f a‖ ≤ (p a).toReal * C := fun a ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
  calc |∑' a, (p a).toReal * f a|
    _ ≤ ∑' a, (p a).toReal * C := by
      simpa only [Real.norm_eq_abs] using
        tsum_of_norm_bounded ((pmf_summable_toReal' p).mul_right C).hasSum hb
    _ = C := by rw [tsum_mul_right, pmf_tsum_toReal_eq_one' p, one_mul]

/-- Summability of the expected immediate reward series under bounded rewards. -/
theorem summable_avgReward {M : NVMDP S A} {R_B : ℝ}
    (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B) (t : ℕ) (s : S) (a : A) :
    Summable (fun s' : S ↦ (M.transition t s a s').toReal * M.reward t s a s') :=
  pmf_summable_toReal_mul' (M.transition t s a) (hr t s a)

/-- Uniform bound $|\bar{r}_t(s, a)| \le R_B$ on expected immediate rewards. -/
theorem abs_avgReward_le {M : NVMDP S A} {R_B : ℝ}
    (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B) (t : ℕ) (s : S) (a : A) :
    |avgReward M t s a| ≤ R_B :=
  pmf_abs_tsum_toReal_mul_le' (M.transition t s a) (hr t s a)

/-! ### Measurability, integrability, uniform value bounds, and time-shift invariance -/

private lemma measurable_traj_one (f : S × A → ℝ) (i : ℕ) :
    Measurable (fun ω : TrajSpace S A ↦ f (ω i)) := by
  let _ : MeasurableSpace (S × A) := ⊤
  have hf : Measurable f := fun _ _ ↦ trivial
  exact hf.comp (@measurable_pi_apply ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤) i)

private def HasCountableMarginals (μ : Measure (TrajSpace S A)) : Prop :=
  ∀ n : ℕ, ∃ C : Set (S × A), C.Countable ∧ ∀ᵐ ω ∂μ, ω n ∈ C

private lemma HasCountableMarginals.exists_measurable_ae_two {μ : Measure (TrajSpace S A)}
    (hμ : HasCountableMarginals μ) (f : (S × A) → (S × A) → ℝ) (i j : ℕ) :
    ∃ g : TrajSpace S A → ℝ, Measurable g ∧ g =ᵐ[μ] fun ω ↦ f (ω i) (ω j) := by
  classical
  obtain ⟨C₁, hC₁_cnt, hC₁_ae⟩ := hμ i
  obtain ⟨C₂, hC₂_cnt, hC₂_ae⟩ := hμ j
  refine ⟨fun ω ↦ if ω i ∈ C₁ ∧ ω j ∈ C₂ then f (ω i) (ω j) else 0, ?_, ?_⟩
  · intro E _
    have hcoord (k : ℕ) (u : S × A) : MeasurableSet {ω : TrajSpace S A | ω k = u} := by
      change MeasurableSet ((fun ω : TrajSpace S A ↦ ω k) ⁻¹' {u})
      exact (@measurable_pi_apply ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤) k) trivial
    have hmem (k : ℕ) {C : Set (S × A)} (hC : C.Countable) :
        MeasurableSet {ω : TrajSpace S A | ω k ∈ C} := by
      have heq : {ω : TrajSpace S A | ω k ∈ C} = ⋃ u ∈ C, {ω : TrajSpace S A | ω k = u} := by
        ext ω; simp
      rw [heq]; exact MeasurableSet.biUnion hC fun u _ ↦ hcoord k u
    let P : Set ((S × A) × (S × A)) := {p ∈ C₁ ×ˢ C₂ | f p.1 p.2 ∈ E}
    have hP_cnt : P.Countable := (hC₁_cnt.prod hC₂_cnt).mono fun _ hp ↦ hp.1
    have hpre : ((fun ω : TrajSpace S A ↦ if ω i ∈ C₁ ∧ ω j ∈ C₂ then f (ω i) (ω j) else 0) ⁻¹' E) =
        (⋃ p ∈ P, {ω : TrajSpace S A | ω i = p.1} ∩ {ω : TrajSpace S A | ω j = p.2}) ∪
          (if (0 : ℝ) ∈ E then {ω : TrajSpace S A | ¬(ω i ∈ C₁ ∧ ω j ∈ C₂)} else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_prod, P]
      by_cases h : ω i ∈ C₁ ∧ ω j ∈ C₂
      · simp only [h]; exact ⟨fun hE' ↦ Or.inl ⟨(ω i, ω j), ⟨h, hE'⟩, rfl, rfl⟩,
          fun hOr ↦ hOr.elim (fun ⟨_, ⟨_, hpE⟩, hp1, hp2⟩ ↦ hp1 ▸ hp2 ▸ hpE)
            (fun hR ↦ by split_ifs at hR <;> simp_all)⟩
      · simp only [h, ↓reduceIte]; split_ifs with h0 <;> simp_all
    rw [hpre]
    refine (MeasurableSet.biUnion hP_cnt fun p _ ↦ (hcoord i p.1).inter (hcoord j p.2)).union ?_
    split_ifs
    · exact ((hmem i hC₁_cnt).inter (hmem j hC₂_cnt)).compl
    · exact MeasurableSet.empty
  · filter_upwards [hC₁_ae, hC₂_ae] with ω h1 h2; simp [h1, h2]

private lemma HasCountableMarginals.exists_measurable_ae_discountProd
    {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginals μ) (M : NVMDP S A) (t i : ℕ) :
    ∃ g : TrajSpace S A → ℝ, Measurable g ∧ g =ᵐ[μ] fun ω ↦ discountProd M ω t i := by
  choose gf hgf_meas hgf_ae using fun j : ℕ ↦
    hμ.exists_measurable_ae_two (fun u v ↦ M.discount j u.1 u.2 v.1) j (j + 1)
  refine ⟨fun ω ↦ ∏ j ∈ Finset.Ico t i, gf j ω, Finset.measurable_prod _ fun j _ ↦ hgf_meas j, ?_⟩
  filter_upwards [ae_all_iff.2 hgf_ae] with ω hω
  rw [discountProd_def M (↑ω) t i]; exact Finset.prod_congr rfl fun j _ ↦ hω j

private lemma HasCountableMarginals.exists_measurable_ae_discountedReturn
    {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginals μ) (M : NVMDP S A) (t : ℕ) :
    ∃ g : TrajSpace S A → ℝ, Measurable g ∧ g =ᵐ[μ] fun ω ↦ discountedReturn M ω t := by
  have hterm (i : ℕ) : ∃ g : TrajSpace S A → ℝ, Measurable g ∧
      g =ᵐ[μ] fun ω ↦ discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1 := by
    obtain ⟨g₁, hg₁_m, hg₁_ae⟩ := hμ.exists_measurable_ae_discountProd M t (t + i)
    obtain ⟨g₂, hg₂_m, hg₂_ae⟩ :=
      hμ.exists_measurable_ae_two (fun u v ↦ M.reward (t + i) u.1 u.2 v.1) (t + i) (t + i + 1)
    exact ⟨fun ω ↦ g₁ ω * g₂ ω, hg₁_m.mul hg₂_m, hg₁_ae.mul hg₂_ae⟩
  choose gt hgt_meas hgt_ae using hterm
  refine ⟨fun ω ↦ ∑' i : ℕ, gt i ω, Measurable.tsum hgt_meas, ?_⟩
  filter_upwards [ae_all_iff.2 hgt_ae] with ω hω
  rw [discountedReturn_def M (↑ω) t]; congr 1; funext i; exact hω i

/-- Shifts a trajectory forward by `k` time steps, mapping step `n` to `ω (k + n)`. -/
def shiftTraj (k : ℕ) (ω : TrajSpace S A) : TrajSpace S A := fun n ↦ ω (k + n)

/-- Definitional unfolding of `shiftTraj`. -/
theorem shiftTraj_def (k : ℕ) (ω : TrajSpace S A) : shiftTraj k ω = fun n ↦ ω (k + n) := rfl

/-- Pointwise evaluation of `shiftTraj`. -/
@[simp, grind =]
theorem shiftTraj_apply (k : ℕ) (ω : TrajSpace S A) (n : ℕ) : shiftTraj k ω n = ω (k + n) := rfl

section ShiftMeasures

@[reducible]
private local instance (priority := low) instMeasurableSpaceProdSA' : MeasurableSpace (S × A) := ⊤

private lemma measurable_shiftTraj (k : ℕ) : Measurable (shiftTraj (S := S) (A := A) k) := by
  change @Measurable (ℕ → S × A) (ℕ → S × A) MeasurableSpace.pi MeasurableSpace.pi
    (fun ω n ↦ ω (k + n))
  exact measurable_pi_iff.2 fun n ↦ measurable_pi_apply (k + n)

private def glueStep' (n : ℕ) (w : Π _ : Finset.Iic n, S × A) (sa' : S × A) :
    Π _ : Finset.Iic (n + 1), S × A :=
  IicProdIoc (X := fun _ ↦ S × A) n (n + 1)
    (w, MeasurableEquiv.piSingleton (X := fun _ ↦ S × A) n sa')

private lemma measurable_glueStep' (n : ℕ) (w : Π _ : Finset.Iic n, S × A) :
    Measurable (glueStep' n w) :=
  measurable_IicProdIoc.comp
    (measurable_const.prodMk (MeasurableEquiv.piSingleton (X := fun _ ↦ S × A) n).measurable)

private lemma partialTraj_succ_eq_map' (M : NVMDP S A) (π : Policy S A) (n : ℕ)
    (w : Π _ : Finset.Iic n, S × A) :
    ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A) (stepKernel M π) n (n + 1) w =
      (stepPMF M π n (w ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure.map (glueStep' n w) := by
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

private lemma glueStep'_self (n : ℕ) (w : Π _ : Finset.Iic n, S × A) (sa' : S × A) :
    glueStep' n w sa' ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ = sa' := by
  simp only [glueStep', IicProdIoc, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  split_ifs with hle
  · exfalso; omega
  · rfl

private lemma glueStep'_of_le (n : ℕ) (w : Π _ : Finset.Iic n, S × A) (sa' : S × A)
    {j : ℕ} (hj : j ≤ n) :
    glueStep' n w sa' ⟨j, Finset.mem_Iic.2 (Nat.le_succ_of_le hj)⟩ =
      w ⟨j, Finset.mem_Iic.2 hj⟩ := by
  simp only [glueStep', IicProdIoc, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  split_ifs with hle
  · rfl
  · exfalso; omega

private lemma measurableSet_prefix_coord {m : ℕ} (j : Finset.Iic m) (s : Set (S × A)) :
    MeasurableSet {w : Π _ : Finset.Iic m, S × A | w j ∈ s} :=
  (@measurable_pi_apply (Finset.Iic m) (fun _ ↦ S × A) (fun _ ↦ ⊤) j) trivial

private lemma hasCountableMarginals_trajMeasureFromStateAction (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) :
    HasCountableMarginals (trajMeasureFromStateAction M π t s a) := by
  classical
  intro n
  rcases le_or_gt n t with hnt | htn
  · refine ⟨{(s, a)}, Set.countable_singleton (s, a), ?_⟩; rw [ae_iff]
    let E_pref : Set (Π _ : Finset.Iic t, S × A) := {w | w ⟨n, Finset.mem_Iic.2 hnt⟩ ≠ (s, a)}
    have hE_pref : MeasurableSet E_pref :=
      measurableSet_prefix_coord ⟨n, Finset.mem_Iic.2 hnt⟩ {(s, a)}ᶜ
    have hpre : {ω : TrajSpace S A | ¬ω n ∈ ({(s, a)} : Set (S × A))} =
        (Preorder.frestrictLe (π := fun _ ↦ S × A) t) ⁻¹' E_pref := by ext ω; rfl
    have hpt0 : ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel M π) t t (fun _ ↦ (s, a)) = Measure.dirac (fun _ ↦ (s, a)) :=
      DFunLike.congr_fun (ProbabilityTheory.Kernel.partialTraj_self
        (X := fun _ ↦ S × A) (κ := stepKernel M π) t) (fun _ ↦ (s, a))
    rw [hpre, trajMeasureFromStateAction_def]
    change (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) t
      (fun _ ↦ (s, a))) ((Preorder.frestrictLe (π := fun _ ↦ S × A) t) ⁻¹' E_pref) = 0
    rw [← Measure.map_apply (Preorder.measurable_frestrictLe t) hE_pref,
      ProbabilityTheory.Kernel.traj_map_frestrictLe_apply, hpt0, Measure.dirac_apply' _ hE_pref]
    simp [E_pref]
  · induction n, htn using Nat.le_induction with
    | base =>
      let C₁ : Set (S × A) := ⋃ sa' ∈ (stepPMF M π t (s, a)).support, {sa'}
      refine ⟨C₁, (stepPMF M π t (s, a)).support_countable.biUnion fun _ _ ↦
        Set.countable_singleton _, ?_⟩
      rw [ae_iff]
      let E_pref : Set (Π _ : Finset.Iic (t + 1), S × A) :=
        {w | w ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩ ∉ C₁}
      have hE_pref : MeasurableSet E_pref :=
        measurableSet_prefix_coord ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩ C₁ᶜ
      have hpre : {ω : TrajSpace S A | ¬ω (t + 1) ∈ C₁} =
          (Preorder.frestrictLe (π := fun _ ↦ S × A) (t + 1)) ⁻¹' E_pref := by ext ω; rfl
      rw [hpre, trajMeasureFromStateAction_def]
      change (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) t
        (fun _ ↦ (s, a))) ((Preorder.frestrictLe (π := fun _ ↦ S × A) (t + 1)) ⁻¹' E_pref) = 0
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe (t + 1)) hE_pref,
        ProbabilityTheory.Kernel.traj_map_frestrictLe_apply,
        partialTraj_succ_eq_map' M π t (fun _ ↦ (s, a)),
        Measure.map_apply (measurable_glueStep' t _) hE_pref]
      refine (PMF.toMeasure_apply_eq_zero_iff _
        (hE_pref.preimage (measurable_glueStep' t _))).2
        (Set.disjoint_left.2 fun sa' hsupp hmem ↦ ?_)
      simp only [Set.mem_preimage, E_pref, Set.mem_ofPred_eq, glueStep'_self] at hmem
      exact hmem (Set.mem_biUnion hsupp rfl)
    | succ r hr ih =>
      obtain ⟨C, hC_cnt, hC_ae⟩ := ih
      let C' : Set (S × A) := ⋃ sa ∈ C, (stepPMF M π r sa).support
      refine ⟨C', hC_cnt.biUnion fun sa _ ↦ (stepPMF M π r sa).support_countable, ?_⟩
      rw [ae_iff]
      let B₁ : Set (TrajSpace S A) := {ω | ω r ∉ C}
      let B₂ : Set (TrajSpace S A) := {ω | ω r ∈ C ∧ ω (r + 1) ∉ C'}
      have hsub : {ω : TrajSpace S A | ¬ω (r + 1) ∈ C'} ⊆ B₁ ∪ B₂ := fun ω hω ↦
        if hCr : ω r ∈ C then Or.inr ⟨hCr, hω⟩ else Or.inl hCr
      refine measure_mono_null hsub (measure_union_null (ae_iff.1 hC_ae) ?_)
      let E_pref : Set (Π _ : Finset.Iic (r + 1), S × A) :=
        {w | w ⟨r, Finset.mem_Iic.2 (Nat.le_succ r)⟩ ∈ C ∧
          w ⟨r + 1, Finset.mem_Iic.2 le_rfl⟩ ∉ C'}
      have hE_pref : MeasurableSet E_pref :=
        (measurableSet_prefix_coord ⟨r, Finset.mem_Iic.2 (Nat.le_succ r)⟩ C).inter
          (measurableSet_prefix_coord ⟨r + 1, Finset.mem_Iic.2 le_rfl⟩ C'ᶜ)
      have hB₂ : B₂ = (Preorder.frestrictLe (π := fun _ ↦ S × A) (r + 1)) ⁻¹' E_pref := by
        ext ω; rfl
      have htr : t ≤ r := Nat.le_of_succ_le hr
      rw [hB₂, trajMeasureFromStateAction_def]
      change (ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A) (stepKernel M π) t
        (fun _ ↦ (s, a))) ((Preorder.frestrictLe (π := fun _ ↦ S × A) (r + 1)) ⁻¹' E_pref) = 0
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe (r + 1)) hE_pref,
        ProbabilityTheory.Kernel.traj_map_frestrictLe_apply]
      have hcomp := DFunLike.congr_fun (ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
        (X := fun _ ↦ S × A) (κ := stepKernel M π) htr) (fun _ ↦ (s, a))
      rw [hcomp, ProbabilityTheory.Kernel.comp_apply,
        Measure.bind_apply hE_pref (ProbabilityTheory.Kernel.measurable _).aemeasurable]
      have hzero : ∀ w : Π _ : Finset.Iic r, S × A,
          ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
            (stepKernel M π) r (r + 1) w E_pref = 0 := by
        intro w
        rw [partialTraj_succ_eq_map', Measure.map_apply (measurable_glueStep' r w) hE_pref]
        refine (PMF.toMeasure_apply_eq_zero_iff _
          (hE_pref.preimage (measurable_glueStep' r w))).2
          (Set.disjoint_left.2 fun sa' hsupp hmem ↦ ?_)
        simp only [Set.mem_preimage, E_pref, Set.mem_ofPred_eq,
          glueStep'_of_le r w sa' le_rfl, glueStep'_self] at hmem
        exact hmem.2 (Set.mem_biUnion hmem.1 hsupp)
      simp [hzero]

/-- Pushing forward `trajMeasureFromStateAction M π (k + t) s a` by the `k`-step trajectory shift
yields `trajMeasureFromStateAction (shiftNVMDP M k) (shiftPolicy π k) t s a`. -/
theorem map_trajMeasureFromStateAction_shift (M : NVMDP S A) (π : Policy S A)
    (k t : ℕ) (s : S) (a : A) :
    (trajMeasureFromStateAction M π (k + t) s a).map (shiftTraj k) =
      trajMeasureFromStateAction (shiftNVMDP M k) (shiftPolicy π k) t s a := by
  let shiftPref (b : ℕ) (w : Π _ : Finset.Iic (k + b), S × A) : Π _ : Finset.Iic b, S × A :=
    fun i ↦ w ⟨k + i.1, Finset.mem_Iic.2 (Nat.add_le_add_left (Finset.mem_Iic.1 i.2) k)⟩
  have hpref_meas (b : ℕ) : Measurable (shiftPref b) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hshift_meas : @Measurable (ℕ → S × A) (ℕ → S × A) MeasurableSpace.pi MeasurableSpace.pi
      (fun ω n ↦ ω (k + n)) := measurable_pi_iff.2 fun n ↦ measurable_pi_apply (k + n)
  have hstep_comm : ∀ (r : ℕ) (w : Π _ : Finset.Iic (k + r), S × A),
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel M π) (k + r) (k + (r + 1)) w).map (shiftPref (r + 1)) =
      ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel (shiftNVMDP M k) (shiftPolicy π k)) r (r + 1) (shiftPref r w) := by
    intro r w
    have hpt_gen : ∀ (m : ℕ) (hm : m = k + r + 1),
        ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A) (stepKernel M π) (k + r) m w =
        (stepPMF M π (k + r) (w ⟨k + r, Finset.mem_Iic.2 le_rfl⟩)).toMeasure.map
          (fun sa' ⟨j, hj⟩ ↦ glueStep' (k + r) w sa'
            ⟨j, Finset.mem_Iic.2 (by rw [Finset.mem_Iic] at hj; omega)⟩) := by
      rintro m rfl; exact partialTraj_succ_eq_map' M π (k + r) w
    have hmeas_glue : Measurable (fun (sa' : S × A) (x : Finset.Iic (k + (r + 1))) ↦
        glueStep' (k + r) w sa' ⟨x.1, Finset.mem_Iic.2 (by have := Finset.mem_Iic.1 x.2; omega)⟩) :=
      measurable_pi_iff.2 fun x ↦
        (measurable_pi_apply ⟨x.1, Finset.mem_Iic.2 (by have := Finset.mem_Iic.1 x.2; omega)⟩).comp
          (measurable_glueStep' (k + r) w)
    rw [hpt_gen (k + (r + 1)) (Nat.add_assoc k r 1).symm,
      Measure.map_map (hpref_meas (r + 1)) hmeas_glue,
      partialTraj_succ_eq_map', stepPMF_shift M π k r _]
    have hfun : (shiftPref (r + 1) ∘ fun sa' ⟨j, hj⟩ ↦ glueStep' (k + r) w sa'
        ⟨j, Finset.mem_Iic.2 (by rw [Finset.mem_Iic] at hj; omega)⟩) =
        glueStep' r (shiftPref r w) := by
      funext sa' ⟨i, hi⟩
      simp only [Function.comp_apply, shiftPref, glueStep', IicProdIoc,
        MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · have hi_eq : i = r + 1 := by rw [Finset.mem_Iic] at hi; omega
        subst hi_eq; rfl
    rw [hfun]
  have hlim := ProbabilityTheory.Kernel.isProjectiveLimit_trajFun (X := fun _ ↦ S × A)
    (κ := stepKernel (shiftNVMDP M k) (shiftPolicy π k)) t (fun _ : Finset.Iic t ↦ (s, a))
  have hfam := ProbabilityTheory.Kernel.isProjectiveMeasureFamily_partialTraj
    (X := fun _ ↦ S × A) (stepKernel (shiftNVMDP M k) (shiftPolicy π k))
    (fun _ : Finset.Iic t ↦ (s, a))
  have hfin : ∀ i : Finset ℕ, IsFiniteMeasure (MeasureTheory.inducedFamily (X := fun _ ↦ S × A)
      (fun n ↦ ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
        (stepKernel (shiftNVMDP M k) (shiftPolicy π k)) t n
        (fun _ : Finset.Iic t ↦ (s, a))) i) :=
    fun i ↦ by rw [MeasureTheory.inducedFamily]; exact Measure.isFiniteMeasure_map _ _
  rw [trajMeasureFromStateAction_def, trajMeasureFromStateAction_def]
  change ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
    (stepKernel M π) (k + t) (fun _ ↦ (s, a))).map (fun ω : ℕ → S × A ↦ fun n ↦ ω (k + n))) =
    ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
      (stepKernel (shiftNVMDP M k) (shiftPolicy π k)) t (fun _ ↦ (s, a))
  nth_rw 2 [ProbabilityTheory.Kernel.traj_apply]
  refine (@MeasureTheory.IsProjectiveLimit.unique _ _ _ _ _ _ hfin hlim
    ((MeasureTheory.isProjectiveLimit_nat_iff hfam _).2 fun b ↦ ?_)).symm
  rw [MeasureTheory.inducedFamily_Iic]
  have hcomp_map : ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
      (stepKernel M π) (k + t) (fun _ ↦ (s, a))).map (fun ω : ℕ → S × A ↦ fun n ↦ ω (k + n))).map
      (Preorder.frestrictLe (π := fun _ ↦ S × A) b) =
      ((ProbabilityTheory.Kernel.traj (X := fun _ ↦ S × A)
        (stepKernel M π) (k + t) (fun _ ↦ (s, a))).map
        (Preorder.frestrictLe (π := fun _ ↦ S × A) (k + b))).map (shiftPref b) := by
    rw [Measure.map_map (Preorder.measurable_frestrictLe b) hshift_meas,
      Measure.map_map (hpref_meas b) (Preorder.measurable_frestrictLe (k + b))]; rfl
  rw [hcomp_map, ProbabilityTheory.Kernel.traj_map_frestrictLe_apply]; clear hcomp_map
  rcases le_or_gt b t with hbt | htb
  · rw [ProbabilityTheory.Kernel.partialTraj_le (X := fun _ ↦ S × A) (Nat.add_le_add_left hbt k),
      ProbabilityTheory.Kernel.partialTraj_le (X := fun _ ↦ S × A) hbt,
      ProbabilityTheory.Kernel.deterministic_apply, ProbabilityTheory.Kernel.deterministic_apply]
    classical
    ext E hE
    rw [Measure.map_apply (hpref_meas b) hE, Measure.dirac_apply' _ hE,
      Measure.dirac_apply' _ (hpref_meas b hE), Set.indicator_apply, Set.indicator_apply]; rfl
  · induction b, htb using Nat.le_induction with
    | base => exact hstep_comm t (fun _ ↦ (s, a))
    | succ r hr ih =>
      have htr : t ≤ r := Nat.le_of_succ_le hr
      have hpt_succ : ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel M π) (k + t) (k + (r + 1)) (fun _ ↦ (s, a)) =
          (ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
            (stepKernel M π) (k + r) (k + (r + 1)) ∘ₖ
            ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
              (stepKernel M π) (k + t) (k + r)) (fun _ ↦ (s, a)) :=
        DFunLike.congr_fun (ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ ↦ S × A) (κ := stepKernel M π) (Nat.add_le_add_left htr k)) _
      rw [hpt_succ, ProbabilityTheory.Kernel.partialTraj_succ_eq_comp
          (X := fun _ ↦ S × A) (κ := stepKernel (shiftNVMDP M k) (shiftPolicy π k)) htr,
        ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.comp_apply, ← ih]
      ext E hE
      rw [Measure.map_apply (hpref_meas (r + 1)) hE,
        Measure.bind_apply (hpref_meas (r + 1) hE)
          (ProbabilityTheory.Kernel.measurable _).aemeasurable,
        Measure.bind_apply hE (ProbabilityTheory.Kernel.measurable _).aemeasurable,
        lintegral_map ((ProbabilityTheory.Kernel.partialTraj (X := fun _ ↦ S × A)
          (stepKernel (shiftNVMDP M k) (shiftPolicy π k)) r (r + 1)).measurable_coe hE)
          (hpref_meas r)]
      exact lintegral_congr fun w ↦ by
        rw [← hstep_comm r w, Measure.map_apply (hpref_meas (r + 1)) hE]

end ShiftMeasures

section ActionMeas

/-- Discrete measurable space on the action type inside `ActionMeas`. -/
local instance (priority := low) instMeasurableSpaceA' : MeasurableSpace A := ⊤
local instance (priority := low) instMeasurableSingletonClassA' :
    MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩

private noncomputable def actionTrajKernel' (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    ProbabilityTheory.Kernel A (TrajSpace S A) where
  toFun a := trajMeasureFromStateAction M π t s a
  measurable' := fun _ _ ↦ trivial

private lemma hasCountableMarginals_trajMeasureFromState (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) : HasCountableMarginals (trajMeasureFromState M π t s) := by
  intro n
  choose Ca hCa_cnt hCa_ae using
    fun a ↦ hasCountableMarginals_trajMeasureFromStateAction M π t s a n
  let C : Set (S × A) := ⋃ a ∈ (π t s).support, Ca a
  refine ⟨C, (π t s).support_countable.biUnion fun a _ ↦ hCa_cnt a, ?_⟩
  rw [ae_iff, trajMeasureFromState_def]
  have hE : MeasurableSet {ω : TrajSpace S A | ¬ω n ∈ C} := by
    change MeasurableSet ((fun ω : TrajSpace S A ↦ ω n) ⁻¹' Cᶜ)
    exact (@measurable_pi_apply ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤) n) trivial
  change ((π t s).toMeasure.bind (actionTrajKernel' M π t s)) {ω : TrajSpace S A | ¬ω n ∈ C} = 0
  rw [Measure.bind_apply hE (actionTrajKernel' M π t s).aemeasurable,
    ← (π t s).restrict_toMeasure_support, lintegral_countable _ (π t s).support_countable]
  have hzero : ∀ a : (π t s).support,
      actionTrajKernel' M π t s a.1 {ω : TrajSpace S A | ¬ω n ∈ C} *
        (π t s).toMeasure {a.1} = 0 := fun a ↦ by
    have hsub : {ω : TrajSpace S A | ¬ω n ∈ C} ⊆ {ω : TrajSpace S A | ¬ω n ∈ Ca a.1} :=
      fun ω hω hωa ↦ hω (Set.mem_biUnion a.2 hωa)
    exact mul_eq_zero_of_left (measure_mono_null hsub (ae_iff.1 (hCa_ae a.1))) _
  simp [hzero]

/-- Pushing forward `trajMeasureFromState M π (k + t) s` by the `k`-step trajectory shift yields
`trajMeasureFromState (shiftNVMDP M k) (shiftPolicy π k) t s`. -/
theorem map_trajMeasureFromState_shift (M : NVMDP S A) (π : Policy S A) (k t : ℕ) (s : S) :
    (trajMeasureFromState M π (k + t) s).map (shiftTraj k) =
      trajMeasureFromState (shiftNVMDP M k) (shiftPolicy π k) t s := by
  rw [trajMeasureFromState_def, trajMeasureFromState_def, shiftPolicy_apply]
  change ((π (k + t) s).toMeasure.bind (actionTrajKernel' M π (k + t) s)).map (shiftTraj k) =
    (π (k + t) s).toMeasure.bind (actionTrajKernel' (shiftNVMDP M k) (shiftPolicy π k) t s)
  rw [Measure.map_bind (actionTrajKernel' M π (k + t) s).aemeasurable
    (measurable_shiftTraj k).aemeasurable]
  congr 1; funext a; exact map_trajMeasureFromStateAction_shift M π k t s a

end ActionMeas

private lemma integrable_discountedReturn_of_prob {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ] (hμ : HasCountableMarginals μ)
    (t : ℕ) : Integrable (fun ω : TrajSpace S A ↦ discountedReturn M ω t) μ := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, _, hΓ_le⟩
  obtain ⟨g, hg_meas, hg_ae⟩ := hμ.exists_measurable_ae_discountedReturn M t
  refine Integrable.of_bound (hg_meas.aemeasurable.congr hg_ae).aestronglyMeasurable
    (Γ_B * R_B) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_discountedReturn_le hγ hR.le hr_le
    (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) ω t

/-- Bochner integrability of `discountedReturn M · t` under `trajMeasureFromStateAction`. -/
theorem integrable_discountedReturn_trajMeasureFromStateAction {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    Integrable (fun ω : TrajSpace S A ↦ discountedReturn M ω t)
      (trajMeasureFromStateAction M π t s a) :=
  integrable_discountedReturn_of_prob hγ hr hΓ
    (hasCountableMarginals_trajMeasureFromStateAction M π t s a) t

/-- Bochner integrability of `discountedReturn M · t` under `trajMeasureFromState`. -/
theorem integrable_discountedReturn_trajMeasureFromState {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    Integrable (fun ω : TrajSpace S A ↦ discountedReturn M ω t) (trajMeasureFromState M π t s) :=
  integrable_discountedReturn_of_prob hγ hr hΓ
    (hasCountableMarginals_trajMeasureFromState M π t s) t

/-- Bochner integrability of `discountedReturn` under `trajMeasureFromStateAction` for a regular
NVMDP. -/
theorem IsRegularNVMDP.integrable_discountedReturn_trajMeasureFromStateAction {M : NVMDP S A}
    (hM : IsRegularNVMDP M) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    Integrable (fun ω : TrajSpace S A ↦ discountedReturn M ω t)
      (trajMeasureFromStateAction M π t s a) :=
  Papers.arxiv_2511_17598.integrable_discountedReturn_trajMeasureFromStateAction
    hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π t s a

/-- Bochner integrability of `discountedReturn` under `trajMeasureFromState` for a regular
NVMDP. -/
theorem IsRegularNVMDP.integrable_discountedReturn_trajMeasureFromState {M : NVMDP S A}
    (hM : IsRegularNVMDP M) (π : Policy S A) (t : ℕ) (s : S) :
    Integrable (fun ω : TrajSpace S A ↦ discountedReturn M ω t) (trajMeasureFromState M π t s) :=
  Papers.arxiv_2511_17598.integrable_discountedReturn_trajMeasureFromState
    hM.nonnegDiscount hM.boundedRewards hM.boundedDiscountSum π t s

private lemma abs_integral_le_of_bound {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    {f : TrajSpace S A → ℝ} {C : ℝ} (hf : ∀ ω : TrajSpace S A, |f ω| ≤ C) : |∫ ω, f ω ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]; exact (norm_integral_le_of_norm_le_const (C := C)
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf ω)).trans_eq
    (by simp [probReal_univ])

/-- Uniform action-value bound $|Q^\pi_t(s, a)| \le \Gamma_B R_B$. -/
theorem abs_actionValue_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) : |actionValue M π t s a| ≤ Γ_B * R_B := by
  rw [actionValue_def]
  exact abs_integral_le_of_bound fun ω ↦ abs_discountedReturn_le hγ hR hr hΓ_sum hΓ_le ω t

/-- Uniform state-value bound $|V^\pi_t(s)| \le \Gamma_B R_B$. -/
theorem abs_stateValue_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) (t : ℕ) (s : S) : |stateValue M π t s| ≤ Γ_B * R_B := by
  rw [stateValue_def]
  exact abs_integral_le_of_bound fun ω ↦ abs_discountedReturn_le hγ hR hr hΓ_sum hΓ_le ω t

/-- Uniform advantage bound $|A^\pi_t(s, a)| \le 2 \Gamma_B R_B$. -/
theorem abs_advantage_le {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B Γ_B : ℝ}
    (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) : |advantage M π t s a| ≤ 2 * Γ_B * R_B := by
  rw [advantage_def]; calc |actionValue M π t s a - stateValue M π t s|
    _ ≤ |actionValue M π t s a| + |stateValue M π t s| := abs_sub _ _
    _ ≤ Γ_B * R_B + Γ_B * R_B := add_le_add (abs_actionValue_le hγ hR hr hΓ_sum hΓ_le π t s a)
      (abs_stateValue_le hγ hR hr hΓ_sum hΓ_le π t s)
    _ = 2 * Γ_B * R_B := by ring

/-- Every regular NVMDP admits a uniform value bound $V_B > 0$ across all policies, times,
states, and actions. -/
theorem IsRegularNVMDP.exists_value_bound {M : NVMDP S A} (hM : IsRegularNVMDP M) :
    ∃ V_B : ℝ, 0 < V_B ∧
      (∀ (π : Policy S A) (t : ℕ) (s : S), |stateValue M π t s| ≤ V_B) ∧
      (∀ (π : Policy S A) (t : ℕ) (s : S) (a : A), |actionValue M π t s a| ≤ V_B) ∧
      (∀ (π : Policy S A) (t : ℕ) (s : S) (a : A), |advantage M π t s a| ≤ 2 * V_B) := by
  rcases hM.boundedRewards with ⟨R_B, hR, hr⟩; rcases hM.boundedDiscountSum with ⟨Γ_B, hΓ, hΓ_sum⟩
  refine ⟨Γ_B * R_B, mul_pos hΓ hR,
    fun π t s ↦ abs_stateValue_le hM.nonnegDiscount hR.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) π t s,
    fun π t s a ↦ abs_actionValue_le hM.nonnegDiscount hR.le hr
      (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) π t s a, fun π t s a ↦ ?_⟩
  simpa [mul_assoc] using abs_advantage_le hM.nonnegDiscount hR.le hr
    (fun tr k ↦ (hΓ_sum tr k).1) (fun tr k ↦ (hΓ_sum tr k).2) π t s a

/-- Time-shift invariance of `avgReward`. -/
theorem avgReward_shift (M : NVMDP S A) (k t : ℕ) (s : S) (a : A) :
    avgReward (shiftNVMDP M k) t s a = avgReward M (k + t) s a := rfl

private lemma integral_shiftTraj_of_aemeasurable {μ₁ μ₂ : Measure (TrajSpace S A)}
    {f : TrajSpace S A → ℝ} (hf : AEMeasurable f μ₂) (k : ℕ) (hmap : μ₁.map (shiftTraj k) = μ₂) :
    ∫ ω, f ω ∂μ₂ = ∫ ω, f (shiftTraj k ω) ∂μ₁ := by
  have hpush : AEStronglyMeasurable f (μ₁.map (shiftTraj k)) := by
    rw [hmap]; exact hf.aestronglyMeasurable
  rw [← hmap, integral_map (measurable_shiftTraj k).aemeasurable hpush]

/-- Time-shift invariance of `actionValue`. -/
theorem actionValue_shift (M : NVMDP S A) (π : Policy S A) (k t : ℕ) (s : S) (a : A) :
    actionValue (shiftNVMDP M k) (shiftPolicy π k) t s a = actionValue M π (k + t) s a := by
  obtain ⟨g, hg_meas, hg_ae⟩ := (hasCountableMarginals_trajMeasureFromStateAction
    (shiftNVMDP M k) (shiftPolicy π k) t s a).exists_measurable_ae_discountedReturn
    (shiftNVMDP M k) t
  rw [actionValue_def, actionValue_def,
    integral_shiftTraj_of_aemeasurable (hg_meas.aemeasurable.congr hg_ae) k
      (map_trajMeasureFromStateAction_shift M π k t s a)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ discountedReturn_shift M ω k t)

/-- Time-shift invariance of `stateValue`. -/
theorem stateValue_shift (M : NVMDP S A) (π : Policy S A) (k t : ℕ) (s : S) :
    stateValue (shiftNVMDP M k) (shiftPolicy π k) t s = stateValue M π (k + t) s := by
  obtain ⟨g, hg_meas, hg_ae⟩ := (hasCountableMarginals_trajMeasureFromState
    (shiftNVMDP M k) (shiftPolicy π k) t s).exists_measurable_ae_discountedReturn
    (shiftNVMDP M k) t
  rw [stateValue_def, stateValue_def,
    integral_shiftTraj_of_aemeasurable (hg_meas.aemeasurable.congr hg_ae) k
      (map_trajMeasureFromState_shift M π k t s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ discountedReturn_shift M ω k t)

/-- Time-shift invariance of `advantage`. -/
theorem advantage_shift (M : NVMDP S A) (π : Policy S A) (k t : ℕ) (s : S) (a : A) :
    advantage (shiftNVMDP M k) (shiftPolicy π k) t s a = advantage M π (k + t) s a := by
  rw [advantage_def, advantage_def, actionValue_shift, stateValue_shift]

/-! ### One-step Bellman policy evaluation equations -/

/-- State-value as the action-distribution expectation of action-values,
$V^\pi_t(s) = \sum_a \pi_t(a \mid s) Q^\pi_t(s, a)$. -/
theorem stateValue_eq_tsum_actionValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    stateValue M π t s = ∑' a : A, (π t s a).toReal * actionValue M π t s a := by
  rw [stateValue_def, integral_trajMeasureFromState M π t s
    (integrable_discountedReturn_trajMeasureFromState hγ hr hΓ π t s)]; rfl

/-- Finite-action specialization of `stateValue_eq_tsum_actionValue`. -/
theorem stateValue_eq_sum_actionValue [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    stateValue M π t s = ∑ a : A, (π t s a).toReal * actionValue M π t s a := by
  rw [stateValue_eq_tsum_actionValue hγ hr hΓ π t s, tsum_fintype]

/-- Expected advantage under the policy action distribution vanishes:
$\sum_a \pi_t(a \mid s) A^\pi_t(s, a) = 0$. -/
theorem tsum_action_mul_advantage_eq_zero {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    ∑' a : A, (π t s a).toReal * advantage M π t s a = 0 := by
  rcases hr with ⟨R_B, hR, hr_le⟩; rcases hΓ with ⟨Γ_B, hΓ0, hΓ_le⟩
  have hsumQ := pmf_summable_toReal_mul' (π t s) (abs_actionValue_le hγ hR.le hr_le
    (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π t s)
  have hsumV : Summable (fun a : A ↦ (π t s a).toReal * stateValue M π t s) :=
    (pmf_summable_toReal' (π t s)).mul_right _
  have hrewrite : (fun a : A ↦ (π t s a).toReal * advantage M π t s a) =
      fun a ↦ (π t s a).toReal * actionValue M π t s a - (π t s a).toReal * stateValue M π t s :=
    funext fun a ↦ by simp [mul_sub]
  rw [hrewrite, hsumQ.tsum_sub hsumV, tsum_mul_right, pmf_tsum_toReal_eq_one' (π t s), one_mul,
    stateValue_eq_tsum_actionValue hγ ⟨R_B, hR, hr_le⟩ ⟨Γ_B, hΓ0, hΓ_le⟩ π t s, sub_self]

/-- Finite-action specialization of `tsum_action_mul_advantage_eq_zero`. -/
theorem sum_action_mul_advantage_eq_zero [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    ∑ a : A, (π t s a).toReal * advantage M π t s a = 0 := by
  have h0 := tsum_action_mul_advantage_eq_zero hγ hr hΓ π t s; rwa [tsum_fintype] at h0

/-- One-step Bellman expansion of action-values,
$Q^\pi_t(s, a) = \sum_{s'} p_t(s' \mid s, a)(r_t(s, a, s') +
\gamma_{t+1}(s, a, s') V^\pi_{t+1}(s'))$. -/
theorem actionValue_eq_tsum_transition {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a = ∑' s' : S, (M.transition t s a s').toReal *
      (M.reward t s a s' + M.discount t s a s' * stateValue M π (t + 1) s') := by
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u v y ↦
    M.reward t u.1 u.2 v.1 + M.discount t u.1 u.2 v.1 * discountedReturn M y (t + 1)
  have hsucc : ∀ ω : TrajSpace S A, discountedReturn M ω t = Φ (ω t) (ω (t + 1)) ω :=
    fun ω ↦ discountedReturn_succ (summable_discountedReturn hγ hr hΓ ω t)
  have hdep : ∀ s' a' y₁ y₂,
      (∀ k ≥ t + 1, y₁ k = y₂ k) → Φ (s, a) (s', a') y₁ = Φ (s, a) (s', a') y₂ :=
    fun _ _ _ _ hy ↦ by dsimp only [Φ]; rw [discountedReturn_congr M hy]
  have hint_Φ : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) :=
    (integrable_discountedReturn_trajMeasureFromStateAction hγ hr hΓ π t s a).congr
      (Filter.Eventually.of_forall hsucc)
  rw [actionValue_def, integral_congr_ae (Filter.Eventually.of_forall hsucc),
    integral_trajMeasureFromStateAction_oneStep M π t s a Φ hdep hint_Φ]
  refine tsum_congr fun s' ↦ ?_
  have hint_next (a' : A) :=
    integrable_discountedReturn_trajMeasureFromStateAction hγ hr hΓ π (t + 1) s' a'
  have hinner (a' : A) :
      ∫ y, Φ (s, a) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a') =
        M.reward t s a s' + M.discount t s a s' * actionValue M π (t + 1) s' a' := by
    dsimp only [Φ]; rw [integral_add (integrable_const _) ((hint_next a').const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, actionValue_def]
  simp_rw [hinner]; have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hsum_r : Summable (fun a' : A ↦ (π (t + 1) s' a').toReal * M.reward t s a s') :=
    (pmf_summable_toReal' (π (t + 1) s')).mul_right _
  have hsum_Q : Summable (fun a' : A ↦
      (π (t + 1) s' a').toReal * (M.discount t s a s' * actionValue M π (t + 1) s' a')) := by
    have h1 := pmf_summable_toReal_mul' (π (t + 1) s') (abs_actionValue_le hγ hR.le hr_le
      (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) π (t + 1) s')
    simpa only [mul_left_comm] using h1.mul_left (M.discount t s a s')
  have hrew : (fun a' : A ↦ (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
      (M.reward t s a s' + M.discount t s a s' * actionValue M π (t + 1) s' a')) =
      fun a' ↦ (M.transition t s a s').toReal * ((π (t + 1) s' a').toReal * M.reward t s a s' +
        (π (t + 1) s' a').toReal * (M.discount t s a s' * actionValue M π (t + 1) s' a')) :=
    funext fun a' ↦ by ring
  rw [hrew, tsum_mul_left, hsum_r.tsum_add hsum_Q, tsum_mul_right,
    pmf_tsum_toReal_eq_one' (π (t + 1) s'), one_mul]
  have h1 : (fun a' : A ↦
      (π (t + 1) s' a').toReal * (M.discount t s a s' * actionValue M π (t + 1) s' a')) =
      fun a' ↦ M.discount t s a s' * ((π (t + 1) s' a').toReal * actionValue M π (t + 1) s' a') :=
    funext fun a' ↦ by ring
  rw [h1, tsum_mul_left, stateValue_eq_tsum_actionValue hγ hr hΓ π (t + 1) s']

/-- Finite-state specialization of `actionValue_eq_tsum_transition`. -/
theorem actionValue_eq_sum_transition [Fintype S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a = ∑ s' : S, (M.transition t s a s').toReal *
      (M.reward t s a s' + M.discount t s a s' * stateValue M π (t + 1) s') := by
  rw [actionValue_eq_tsum_transition hγ hr hΓ π t s a, tsum_fintype]

private lemma discount_le_of_boundedDiscountSum {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (t : ℕ) (s : S) (a : A) (s' : S) : M.discount t s a s' ≤ Classical.choose hΓ := by
  have hΓ_spec := Classical.choose_spec hΓ
  let traj : ℕ → S × A := fun n ↦ if n ≤ t then (s, a) else (s', a)
  have h1 := (hΓ_spec.2 traj t).1.sum_le_tsum (Finset.range 2)
    (fun i _ ↦ discountProd_nonneg hγ traj t (t + i))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have h0 : discountProd M traj t (t + 0) = 1 := by simp
  have h1' : discountProd M traj t (t + 1) = M.discount t s a s' := by
    rw [discountProd_succ_left]; simp [traj]
  rw [h0, h1'] at h1; linarith [h1.trans (hΓ_spec.2 traj t).2]

/-- Action-value recursion separated into expected immediate reward and discounted next
state-value,
$Q^\pi_t(s, a) = \bar{r}_t(s, a) + \sum_{s'} p_t(s' \mid s, a) \gamma_{t+1}(s, a, s')
V^\pi_{t+1}(s')$. -/
theorem actionValue_eq_avgReward_add {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a = avgReward M t s a +
      ∑' s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
        stateValue M π (t + 1) s' := by
  rw [actionValue_eq_tsum_transition hγ hr hΓ π t s a]
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hsum_v : Summable (fun s' : S ↦
      (M.transition t s a s').toReal * M.discount t s a s' * stateValue M π (t + 1) s') := by
    simp_rw [mul_assoc]; refine pmf_summable_toReal_mul' (M.transition t s a)
      (C := Classical.choose hΓ * (Γ_B * R_B)) fun s' ↦ ?_
    rw [abs_mul, abs_of_nonneg (hγ t s a s')]
    exact mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ t s a s')
      (abs_stateValue_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le tr k).1)
        (fun tr k ↦ (hΓ_le tr k).2) π (t + 1) s')
      (abs_nonneg _) (Classical.choose_spec hΓ).1.le
  simp_rw [mul_add, mul_assoc]
  rw [(summable_avgReward hr_le t s a).tsum_add (hsum_v.congr fun _ ↦ mul_assoc _ _ _),
    avgReward_def]

/-- Finite-state specialization of `actionValue_eq_avgReward_add`. -/
theorem actionValue_eq_avgReward_add_sum [Fintype S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a = avgReward M t s a +
      ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
        stateValue M π (t + 1) s' := by
  rw [actionValue_eq_avgReward_add hγ hr hΓ π t s a, tsum_fintype]

/-! ### Average-reward value representations (Lemma 2.2) and finite-horizon rollouts -/

private lemma discountProd_le_of_boundedDiscountSum {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (traj : ℕ → S × A) (t i : ℕ) :
    discountProd M traj t (t + i) ≤ Classical.choose hΓ := by
  have hΓ_spec := Classical.choose_spec hΓ
  exact ((hΓ_spec.2 traj t).1.le_tsum i
    (fun k _ ↦ discountProd_nonneg hγ traj t (t + k))).trans (hΓ_spec.2 traj t).2

private lemma abs_discountProd_mul_le {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (ω : TrajSpace S A) (t i : ℕ) {x C : ℝ} (hx : |x| ≤ C) :
    |discountProd M ω t (t + i) * x| ≤ Classical.choose hΓ * C := by
  rw [abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
  exact mul_le_mul (discountProd_le_of_boundedDiscountSum hγ hΓ ω t i) hx
    (abs_nonneg _) (Classical.choose_spec hΓ).1.le

private lemma HasCountableMarginals.aemeasurable_two {μ : Measure (TrajSpace S A)}
    (hμ : HasCountableMarginals μ) (f : (S × A) → (S × A) → ℝ) (i j : ℕ) :
    AEMeasurable (fun ω : TrajSpace S A ↦ f (ω i) (ω j)) μ :=
  (hμ.exists_measurable_ae_two f i j).choose_spec.1.aemeasurable.congr
    (hμ.exists_measurable_ae_two f i j).choose_spec.2

private lemma HasCountableMarginals.aemeasurable_discountProd {μ : Measure (TrajSpace S A)}
    (hμ : HasCountableMarginals μ) (M : NVMDP S A) (t i : ℕ) :
    AEMeasurable (fun ω : TrajSpace S A ↦ discountProd M ω t i) μ :=
  (hμ.exists_measurable_ae_discountProd M t i).choose_spec.1.aemeasurable.congr
    (hμ.exists_measurable_ae_discountProd M t i).choose_spec.2

private lemma integrable_of_discountProd_mul_bound {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ] (hμ : HasCountableMarginals μ)
    {g : TrajSpace S A → ℝ} (hg_ae : AEMeasurable g μ)
    {C : ℝ} (hg_bound : ∀ ω : TrajSpace S A, |g ω| ≤ C) (t i : ℕ) :
    Integrable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) * g ω) μ :=
  Integrable.of_bound ((hμ.aemeasurable_discountProd M t (t + i)).mul hg_ae).aestronglyMeasurable
    (Classical.choose hΓ * C) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_discountProd_mul_le hγ hΓ ω t i (hg_bound ω))

private lemma abs_tsum_discountProd_mul_le {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) {Γ_B C : ℝ} (hC : 0 ≤ C)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {f : ℕ → TrajSpace S A → ℝ} (hf : ∀ i (ω : TrajSpace S A), |f i ω| ≤ C)
    (ω : TrajSpace S A) (t : ℕ) :
    |∑' i : ℕ, discountProd M ω t (t + i) * f i ω| ≤ Γ_B * C := by
  have hb : ∀ i, ‖discountProd M ω t (t + i) * f i ω‖ ≤ discountProd M ω t (t + i) * C := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
    exact mul_le_mul_of_nonneg_left (hf i ω) (discountProd_nonneg hγ ω t (t + i))
  calc |∑' i : ℕ, discountProd M ω t (t + i) * f i ω|
    _ ≤ ∑' i : ℕ, discountProd M ω t (t + i) * C := by
      simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded ((hΓ_sum ω t).mul_right C).hasSum hb
    _ = (∑' i : ℕ, discountProd M ω t (t + i)) * C := tsum_mul_right
    _ ≤ Γ_B * C := mul_le_mul_of_nonneg_right (hΓ_le ω t) hC

private lemma tsum_lintegral_discountProd_mul_ne_top {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ] (hμ : HasCountableMarginals μ)
    {f : ℕ → TrajSpace S A → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ i (ω : TrajSpace S A), |f i ω| ≤ C) (t : ℕ) :
    (∑' i : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + i) * f i ω‖ₑ ∂μ) ≠ ⊤ := by
  let Γ_B := Classical.choose hΓ; have hΓ_spec := Classical.choose_spec hΓ
  let g : ℕ → TrajSpace S A → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (discountProd M ω t (t + i) * C)
  have hsum_le : (∑' i : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + i) * f i ω‖ₑ ∂μ) ≤
      ∑' i : ℕ, ∫⁻ ω, g i ω ∂μ :=
    tsum_le_tsum fun i ↦ lintegral_mono fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hf_bound i ω) (discountProd_nonneg hγ ω t (t + i)))
  have hg_ae (i : ℕ) : AEMeasurable (g i) μ := by
    obtain ⟨gp, hgp_meas, hgp_ae⟩ := hμ.exists_measurable_ae_discountProd M t (t + i)
    refine ((hgp_meas.mul (measurable_const (a := C))).ennreal_ofReal).aemeasurable.congr ?_
    filter_upwards [hgp_ae] with ω hω; simp [g, hω]
  rw [(lintegral_tsum hg_ae).symm] at hsum_le
  have hpt : ∀ ω : TrajSpace S A, (∑' i : ℕ, g i ω) ≤ ENNReal.ofReal (Γ_B * C) := fun ω ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (discountProd_nonneg hγ ω t (t + i)) hC)
      ((hΓ_spec.2 ω t).1.mul_right C), tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΓ_spec.2 ω t).2 hC)
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Γ_B * C))
    (hsum_le.trans ((lintegral_mono hpt).trans (by simp)))

private lemma integral_oneStep_discount_mul {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) {g : TrajSpace S A → ℝ}
    (hg_dep : ∀ y₁ y₂, (∀ k ≥ t + 1, y₁ k = y₂ k) → g y₁ = g y₂)
    (hg_ae : AEMeasurable g (trajMeasureFromStateAction M π t s a))
    {C : ℝ} (hg_bnd : ∀ y : TrajSpace S A, |g y| ≤ C) :
    ∫ ω, M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * g ω
      ∂(trajMeasureFromStateAction M π t s a) =
      ∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
        (M.discount t s a s' * ∫ y, g y ∂(trajMeasureFromStateAction M π (t + 1) s' a')) := by
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u v y ↦ M.discount t u.1 u.2 v.1 * g y
  have h1 : (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω) =
      fun ω ↦ discountProd M ω t (t + 1) * g ω :=
    funext fun ω ↦ by simp only [Φ]; rw [discountProd_succ_left M (↑ω) t]
  have hint : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) := by
    rw [h1]; exact integrable_of_discountProd_mul_bound hγ hΓ
      (hasCountableMarginals_trajMeasureFromStateAction M π t s a) hg_ae hg_bnd t 1
  rw [integral_trajMeasureFromStateAction_oneStep M π t s a Φ
    (fun _ _ y₁ y₂ hy ↦ by dsimp only [Φ]; rw [hg_dep y₁ y₂ hy]) hint]
  refine tsum_congr fun s' ↦ tsum_congr fun a' ↦ ?_; dsimp only [Φ]; rw [integral_const_mul]

private lemma integral_oneStep_const_trajMeasureFromStateAction (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) {f : S × A → ℝ} {C : ℝ} (hf : ∀ u, |f u| ≤ C) :
    ∫ ω, f (ω t) ∂(trajMeasureFromStateAction M π t s a) = f (s, a) := by
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u _ _ ↦ f u
  have hint : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) :=
    Integrable.of_bound (measurable_traj_one f t).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t))
  rw [integral_trajMeasureFromStateAction_oneStep M π t s a Φ (fun _ _ _ _ _ ↦ rfl) hint]
  simp only [Φ, integral_const, probReal_univ, one_smul]
  have hinner (s' : S) : (∑' a' : A, (M.transition t s a s').toReal *
      (π (t + 1) s' a').toReal * f (s, a)) = (M.transition t s a s').toReal * f (s, a) := by
    simp_rw [mul_right_comm _ ((π (t + 1) s') _).toReal _]
    rw [tsum_mul_left, pmf_tsum_toReal_eq_one' (π (t + 1) s'), mul_one]
  simp_rw [hinner]; rw [tsum_mul_right, pmf_tsum_toReal_eq_one' (M.transition t s a), one_mul]

private lemma integral_term_reward_eq_avgReward_trajMeasureFromStateAction {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (i : ℕ) :
    ∀ (t : ℕ) (s : S) (a : A),
      ∫ ω, discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1
        ∂(trajMeasureFromStateAction M π t s a) =
      ∫ ω, discountProd M ω t (t + i) * avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2
        ∂(trajMeasureFromStateAction M π t s a) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr
  induction i with
  | zero =>
    intro t s a
    let Φ₁ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u v _ ↦ M.reward t u.1 u.2 v.1
    have h1 : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0) *
        M.reward (t + 0) (ω (t + 0)).1 (ω (t + 0)).2 (ω (t + 0 + 1)).1) =
        fun ω ↦ Φ₁ (ω t) (ω (t + 1)) ω :=
      funext fun ω ↦ by simp only [Φ₁, Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul]
    have h2 : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0) *
        avgReward M (t + 0) (ω (t + 0)).1 (ω (t + 0)).2) =
        fun ω ↦ avgReward M t (ω t).1 (ω t).2 :=
      funext fun ω ↦ by simp only [Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul]
    have hcm := hasCountableMarginals_trajMeasureFromStateAction M π t s a
    have hint1 : Integrable (fun ω : TrajSpace S A ↦ Φ₁ (ω t) (ω (t + 1)) ω)
        (trajMeasureFromStateAction M π t s a) := by
      rw [← h1]; exact integrable_of_discountProd_mul_bound hγ hΓ hcm
        (hcm.aemeasurable_two (fun u v ↦ M.reward (t + 0) u.1 u.2 v.1) (t + 0) (t + 0 + 1))
        (fun _ ↦ hr_le _ _ _ _) t 0
    rw [h1, h2,
      integral_trajMeasureFromStateAction_oneStep M π t s a Φ₁ (fun _ _ _ _ _ ↦ rfl) hint1,
      integral_oneStep_const_trajMeasureFromStateAction M π t s a
        (f := fun u ↦ avgReward M t u.1 u.2) (fun u ↦ abs_avgReward_le hr_le t u.1 u.2),
      avgReward_def]
    refine tsum_congr fun s' ↦ ?_
    simp_rw [Φ₁, integral_const, probReal_univ, one_smul,
      mul_right_comm _ ((π (t + 1) s') _).toReal _]
    rw [tsum_mul_left, pmf_tsum_toReal_eq_one' (π (t + 1) s'), mul_one]
  | succ i ih =>
    intro t s a
    have heq : t + (i + 1) = t + 1 + i := by omega
    have hcm := hasCountableMarginals_trajMeasureFromStateAction M π t s a
    let g₁ : TrajSpace S A → ℝ := fun y ↦ discountProd M y (t + 1) (t + 1 + i) *
      M.reward (t + 1 + i) (y (t + 1 + i)).1 (y (t + 1 + i)).2 (y (t + 1 + i + 1)).1
    let g₂ : TrajSpace S A → ℝ := fun y ↦ discountProd M y (t + 1) (t + 1 + i) *
      avgReward M (t + 1 + i) (y (t + 1 + i)).1 (y (t + 1 + i)).2
    have hlhs_eq : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + (i + 1)) *
        M.reward (t + (i + 1)) (ω (t + (i + 1))).1 (ω (t + (i + 1))).2
          (ω (t + (i + 1) + 1)).1) =
        fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * g₁ ω :=
      funext fun ω ↦ by
        dsimp only [g₁]; rw [heq, discountProd_succ_split M (↑ω) (by omega), mul_assoc]
    have hrhs_eq : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + (i + 1)) *
        avgReward M (t + (i + 1)) (ω (t + (i + 1))).1 (ω (t + (i + 1))).2) =
        fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * g₂ ω :=
      funext fun ω ↦ by
        dsimp only [g₂]; rw [heq, discountProd_succ_split M (↑ω) (by omega), mul_assoc]
    rw [hlhs_eq, hrhs_eq,
      integral_oneStep_discount_mul hγ hΓ π t s a (g := g₁)
        (fun _ _ hy ↦ by dsimp only [g₁]; rw [discountProd_congr M (fun j hj _ ↦ hy j hj),
          hy (t + 1 + i) (by omega), hy (t + 1 + i + 1) (by omega)])
        ((hcm.aemeasurable_discountProd M (t + 1) (t + 1 + i)).mul
          (hcm.aemeasurable_two (fun u v ↦ M.reward (t + 1 + i) u.1 u.2 v.1)
            (t + 1 + i) (t + 1 + i + 1)))
        (fun y ↦ abs_discountProd_mul_le hγ hΓ y (t + 1) i (hr_le _ _ _ _)),
      integral_oneStep_discount_mul hγ hΓ π t s a (g := g₂)
        (fun _ _ hy ↦ by dsimp only [g₂]; rw [discountProd_congr M (fun j hj _ ↦ hy j hj),
          hy (t + 1 + i) (by omega)])
        ((hcm.aemeasurable_discountProd M (t + 1) (t + 1 + i)).mul
          (measurable_traj_one (fun u ↦ avgReward M (t + 1 + i) u.1 u.2)
            (t + 1 + i)).aemeasurable)
        (fun y ↦ abs_discountProd_mul_le hγ hΓ y (t + 1) i (abs_avgReward_le hr_le _ _ _))]
    exact tsum_congr fun s' ↦ tsum_congr fun a' ↦ congrArg _ (congrArg _ (ih (t + 1) s' a'))

/-- Trajectory expectation identity for action-values in terms of expected immediate rewards:
$Q^\pi_t(s, a) = \mathbb{E}^\pi[\sum_{i=t}^\infty \Gamma^\tau_{t, i} \bar{r}_i(s_i, a_i) \mid
s_t = s, a_t = a]$. -/
theorem actionValue_eq_integral_avgReward {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    actionValue M π t s a = ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
      avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2)
      ∂(trajMeasureFromStateAction M π t s a) := by
  have ⟨R_B, hR, hr_le⟩ := hr
  have hcm := hasCountableMarginals_trajMeasureFromStateAction M π t s a
  have hret : (fun ω : TrajSpace S A ↦ discountedReturn M ω t) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1 :=
    funext fun ω ↦ discountedReturn_def M (↑ω) t
  rw [actionValue_def, hret,
    integral_tsum (fun i ↦ (integrable_of_discountProd_mul_bound hγ hΓ hcm
      (hcm.aemeasurable_two (fun u v ↦ M.reward (t + i) u.1 u.2 v.1) (t + i) (t + i + 1))
      (fun _ ↦ hr_le _ _ _ _) t i).1)
      (tsum_lintegral_discountProd_mul_ne_top hγ hΓ hcm hR.le (fun _ _ ↦ hr_le _ _ _ _) t),
    integral_tsum (fun i ↦ (integrable_of_discountProd_mul_bound hγ hΓ hcm
      (measurable_traj_one (fun u ↦ avgReward M (t + i) u.1 u.2) (t + i)).aemeasurable
      (fun _ ↦ abs_avgReward_le hr_le _ _ _) t i).1)
      (tsum_lintegral_discountProd_mul_ne_top hγ hΓ hcm hR.le
        (fun _ _ ↦ abs_avgReward_le hr_le _ _ _) t)]
  exact tsum_congr fun i ↦
    integral_term_reward_eq_avgReward_trajMeasureFromStateAction hγ hr hΓ π i t s a

/-- Trajectory expectation identity for state-values in terms of expected immediate rewards:
$V^\pi_t(s) = \mathbb{E}^\pi[\sum_{i=t}^\infty \Gamma^\tau_{t, i} \bar{r}_i(s_i, a_i) \mid
s_t = s]$. -/
theorem stateValue_eq_integral_avgReward {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    stateValue M π t s = ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
      avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2) ∂(trajMeasureFromState M π t s) := by
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hcm := hasCountableMarginals_trajMeasureFromState M π t s
  have hterm (i : ℕ) : ∃ g : TrajSpace S A → ℝ, Measurable g ∧
      g =ᵐ[trajMeasureFromState M π t s] fun ω ↦ discountProd M ω t (t + i) *
        avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2 := by
    obtain ⟨gp, hgp_m, hgp_ae⟩ := hcm.exists_measurable_ae_discountProd M t (t + i)
    refine ⟨fun ω ↦ gp ω * avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2,
      hgp_m.mul (measurable_traj_one (fun u ↦ avgReward M (t + i) u.1 u.2) (t + i)), ?_⟩
    filter_upwards [hgp_ae] with ω hω; simp [hω]
  choose gt hgt_m hgt_ae using hterm
  have hae_total : AEMeasurable (fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
      avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2) (trajMeasureFromState M π t s) := by
    refine (Measurable.tsum (f := gt) (L := SummationFilter.unconditional ℕ)
      hgt_m).aemeasurable.congr ?_
    filter_upwards [ae_all_iff.2 hgt_ae] with ω hω; congr 1; funext i; exact hω i
  have hint_total : Integrable (fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
      avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2) (trajMeasureFromState M π t s) :=
    Integrable.of_bound hae_total.aestronglyMeasurable (Γ_B * R_B)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_tsum_discountProd_mul_le hγ hR.le
          (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2)
          (fun i _ ↦ abs_avgReward_le hr_le (t + i) _ _) ω t)
  rw [stateValue_eq_tsum_actionValue hγ hr hΓ π t s,
    integral_trajMeasureFromState M π t s hint_total]
  exact tsum_congr fun a ↦ congrArg _ (actionValue_eq_integral_avgReward hγ hr hΓ π t s a)

private lemma integral_finset_sum_of_integrable {ι : Type*} (s : Finset ι)
    {μ : Measure (TrajSpace S A)} {f : ι → TrajSpace S A → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int,
      (integral_add ha_int hs_int).trans (by rw [hs_eq, Finset.sum_insert ha])⟩

private lemma integral_discountedReturn_eq_sum_range_add_of_prob {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    (hμ : HasCountableMarginals μ) (t m : ℕ) :
    ∫ ω, discountedReturn M ω t ∂μ =
      (∑ i ∈ Finset.range m, ∫ ω, discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1 ∂μ) +
      ∫ ω, discountProd M ω t (t + m) * discountedReturn M ω (t + m) ∂μ := by
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  obtain ⟨gret, hgret_m, hgret_ae⟩ := hμ.exists_measurable_ae_discountedReturn M (t + m)
  have hint_term (i : ℕ) : Integrable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) *
      M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1) μ :=
    integrable_of_discountProd_mul_bound hγ hΓ hμ
      (hμ.aemeasurable_two (fun u v ↦ M.reward (t + i) u.1 u.2 v.1) (t + i) (t + i + 1))
      (fun _ ↦ hr_le _ _ _ _) t i
  have hint_rem : Integrable
      (fun ω : TrajSpace S A ↦ discountProd M ω t (t + m) * discountedReturn M ω (t + m)) μ :=
    integrable_of_discountProd_mul_bound hγ hΓ hμ (hgret_m.aemeasurable.congr hgret_ae)
      (fun ω ↦ abs_discountedReturn_le hγ hR.le hr_le
        (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) ω (t + m)) t m
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integral_finset_sum_of_integrable (Finset.range m) fun i _ ↦ hint_term i
  let f1 : TrajSpace S A → ℝ := fun ω ↦ ∑ i ∈ Finset.range m,
    discountProd M ω t (t + i) * M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1
  let f2 : TrajSpace S A → ℝ := fun ω ↦
    discountProd M ω t (t + m) * discountedReturn M ω (t + m)
  have hsplit : (fun ω : TrajSpace S A ↦ discountedReturn M ω t) = fun ω ↦ f1 ω + f2 ω :=
    funext fun ω ↦
      discountedReturn_eq_sum_range_add (fun k _ ↦ summable_discountedReturn hγ hr hΓ (↑ω) k) m
  rw [hsplit, integral_add hsum_int hint_rem, hsum_eq]

/-- Finite-horizon $m$-step rollout identity for `actionValue` in terms of trajectory rewards
and the discounted return at time `t + m`. -/
theorem actionValue_eq_sum_range_add {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t m : ℕ) (s : S) (a : A) :
    actionValue M π t s a =
      (∑ i ∈ Finset.range m, ∫ ω, discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1
        ∂(trajMeasureFromStateAction M π t s a)) +
      ∫ ω, discountProd M ω t (t + m) * discountedReturn M ω (t + m)
        ∂(trajMeasureFromStateAction M π t s a) :=
  integral_discountedReturn_eq_sum_range_add_of_prob hγ hr hΓ
    (hasCountableMarginals_trajMeasureFromStateAction M π t s a) t m

/-- Finite-horizon $m$-step rollout identity for `stateValue` in terms of trajectory rewards
and the discounted return at time `t + m`. -/
theorem stateValue_eq_sum_range_add {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t m : ℕ) (s : S) :
    stateValue M π t s =
      (∑ i ∈ Finset.range m, ∫ ω, discountProd M ω t (t + i) *
        M.reward (t + i) (ω (t + i)).1 (ω (t + i)).2 (ω (t + i + 1)).1
        ∂(trajMeasureFromState M π t s)) +
      ∫ ω, discountProd M ω t (t + m) * discountedReturn M ω (t + m)
        ∂(trajMeasureFromState M π t s) :=
  integral_discountedReturn_eq_sum_range_add_of_prob hγ hr hΓ
    (hasCountableMarginals_trajMeasureFromState M π t s) t m

private lemma tsum_stepPMF_add (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A)
    {g₁ g₂ : S × A → ℝ} {C₁ C₂ : ℝ} (hg₁ : ∀ p, |g₁ p| ≤ C₁) (hg₂ : ∀ p, |g₂ p| ≤ C₂) :
    (∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
      g₁ (s', a')) +
    (∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
      g₂ (s', a')) =
    ∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
      (g₁ (s', a') + g₂ (s', a')) := by
  have hsum (g : S × A → ℝ) {C : ℝ} (hg : ∀ p, |g p| ≤ C) : Summable (fun p : S × A ↦
      (M.transition t s a p.1).toReal * (π (t + 1) p.1 p.2).toReal * g p) := by
    simpa only [stepPMF_apply, ENNReal.toReal_mul] using
      pmf_summable_toReal_mul' (stepPMF M π t (s, a)) hg
  have hsum1 := hsum g₁ hg₁; have hsum2 := hsum g₂ hg₂
  have hinj (s' : S) : Function.Injective (fun a' : A ↦ (s', a')) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsum12 := (hsum1.add hsum2).congr fun p ↦ (mul_add _ _ _).symm
  rw [← hsum1.tsum_prod' (fun s' ↦ hsum1.comp_injective (hinj s')),
    ← hsum2.tsum_prod' (fun s' ↦ hsum2.comp_injective (hinj s')), ← hsum1.tsum_add hsum2]
  simp_rw [← mul_add]
  exact hsum12.tsum_prod' fun s' ↦ hsum12.comp_injective (hinj s')

private lemma integral_oneStep_discount_stateValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (m : ℕ) (x : S) (u : A) :
    ∫ ω, M.discount m (ω m).1 (ω m).2 (ω (m + 1)).1 *
      stateValue M π (m + 1) (ω (m + 1)).1
      ∂(trajMeasureFromStateAction M π m x u) =
      ∑' s' : S, (M.transition m x u s').toReal * M.discount m x u s' *
        stateValue M π (m + 1) s' := by
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hsv_bnd := abs_stateValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  rw [integral_oneStep_discount_mul hγ hΓ π m x u
    (g := fun y ↦ stateValue M π (m + 1) (y (m + 1)).1)
    (fun _ _ hy ↦ congrArg (stateValue M π (m + 1)) (congrArg Prod.fst (hy (m + 1) le_rfl)))
    (measurable_traj_one (fun v ↦ stateValue M π (m + 1) v.1) (m + 1)).aemeasurable
    (fun _ ↦ hsv_bnd _ _)]
  refine tsum_congr fun s' ↦ ?_
  simp_rw [integral_oneStep_const_trajMeasureFromStateAction M π (m + 1) s' _
    (f := fun v ↦ stateValue M π (m + 1) v.1) (fun v ↦ hsv_bnd _ v.1)]
  rw [tsum_mul_right, tsum_mul_left, pmf_tsum_toReal_eq_one' (π (m + 1) s'), mul_one, mul_assoc]

private lemma integral_stateValue_eq_avgReward_add_stateValue_succ {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (k : ℕ) :
    ∀ (t : ℕ) (s : S) (a : A),
      ∫ ω, discountProd M ω t (t + k + 1) *
        stateValue M π (t + k + 1) (ω (t + k + 1)).1
        ∂(trajMeasureFromStateAction M π t s a) =
      ∫ ω, discountProd M ω t (t + k + 1) *
        avgReward M (t + k + 1) (ω (t + k + 1)).1 (ω (t + k + 1)).2
        ∂(trajMeasureFromStateAction M π t s a) +
      ∫ ω, discountProd M ω t (t + k + 2) *
        stateValue M π (t + k + 2) (ω (t + k + 2)).1
        ∂(trajMeasureFromStateAction M π t s a) := by
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  let Γ_C := Classical.choose hΓ; have hΓ_C0 : 0 ≤ Γ_C := (Classical.choose_spec hΓ).1.le
  have hsv_bnd := abs_stateValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  induction k with
  | zero =>
    intro t s a
    have hcm := hasCountableMarginals_trajMeasureFromStateAction M π t s a
    have hlhs : ∫ ω, discountProd M ω t (t + 0 + 1) * stateValue M π (t + 0 + 1) (ω (t + 0 + 1)).1
        ∂(trajMeasureFromStateAction M π t s a) =
        ∑' s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          stateValue M π (t + 1) s' := by
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0 + 1) *
          stateValue M π (t + 0 + 1) (ω (t + 0 + 1)).1) =
          fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * stateValue M π (t + 1) (ω (t + 1)).1
        from funext fun ω ↦ by rw [Nat.add_zero, discountProd_succ_left M (↑ω) t]]
      exact integral_oneStep_discount_stateValue hγ hr hΓ π t s a
    have hrhs1 : ∫ ω, discountProd M ω t (t + 0 + 1) *
        avgReward M (t + 0 + 1) (ω (t + 0 + 1)).1 (ω (t + 0 + 1)).2
        ∂(trajMeasureFromStateAction M π t s a) =
        ∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          (M.discount t s a s' * avgReward M (t + 1) s' a') := by
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0 + 1) *
          avgReward M (t + 0 + 1) (ω (t + 0 + 1)).1 (ω (t + 0 + 1)).2) =
          fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 *
            avgReward M (t + 1) (ω (t + 1)).1 (ω (t + 1)).2 from
        funext fun ω ↦ by rw [Nat.add_zero, discountProd_succ_left M (↑ω) t],
        integral_oneStep_discount_mul hγ hΓ π t s a
          (g := fun y ↦ avgReward M (t + 1) (y (t + 1)).1 (y (t + 1)).2)
          (fun _ _ hy ↦ congrArg (fun p : S × A ↦ avgReward M (t + 1) p.1 p.2) (hy (t + 1) le_rfl))
          (measurable_traj_one (fun u ↦ avgReward M (t + 1) u.1 u.2) (t + 1)).aemeasurable
          (fun _ ↦ abs_avgReward_le hr_le _ _ _)]
      simp_rw [integral_oneStep_const_trajMeasureFromStateAction M π (t + 1) _ _
        (f := fun u ↦ avgReward M (t + 1) u.1 u.2) (fun u ↦ abs_avgReward_le hr_le _ u.1 u.2)]
    have hrhs2 : ∫ ω, discountProd M ω t (t + 0 + 2) * stateValue M π (t + 0 + 2) (ω (t + 0 + 2)).1
        ∂(trajMeasureFromStateAction M π t s a) =
        ∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          (M.discount t s a s' * (∑' s'' : S, (M.transition (t + 1) s' a' s'').toReal *
            M.discount (t + 1) s' a' s'' * stateValue M π (t + 2) s'')) := by
      let g₂ : TrajSpace S A → ℝ := fun y ↦ M.discount (t + 1) (y (t + 1)).1 (y (t + 1)).2
        (y (t + 2)).1 * stateValue M π (t + 2) (y (t + 2)).1
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0 + 2) *
          stateValue M π (t + 0 + 2) (ω (t + 0 + 2)).1) =
          fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * g₂ ω from funext fun ω ↦ by
            dsimp only [g₂]; rw [discountProd_succ_split M (↑ω) (by omega),
              discountProd_succ_left M (↑ω) (t + 1), mul_assoc],
        integral_oneStep_discount_mul hγ hΓ π t s a (g := g₂)
          (fun _ _ hy ↦ by dsimp only [g₂]; rw [hy (t + 1) le_rfl, hy (t + 2) (by omega)])
          ((hcm.aemeasurable_two (fun u v ↦ M.discount (t + 1) u.1 u.2 v.1) (t + 1) (t + 2)).mul
            (measurable_traj_one (fun u ↦ stateValue M π (t + 2) u.1) (t + 2)).aemeasurable)
          (fun y ↦ by
            dsimp only [g₂]; rw [abs_mul, abs_of_nonneg (hγ (t + 1) _ _ _)]
            exact mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ (t + 1) _ _ _)
              (hsv_bnd (t + 2) _) (abs_nonneg _) hΓ_C0)]
      refine tsum_congr fun s' ↦ tsum_congr fun a' ↦ ?_; congr 2; dsimp only [g₂]
      exact integral_oneStep_discount_stateValue hγ hr hΓ π (t + 1) s' a'
    rw [hlhs, hrhs1, hrhs2]
    have hb1 (p : S × A) : |M.discount t s a p.1 * avgReward M (t + 1) p.1 p.2| ≤ Γ_C * R_B := by
      rw [abs_mul, abs_of_nonneg (hγ t s a p.1)]
      exact mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ t s a p.1)
        (abs_avgReward_le hr_le (t + 1) p.1 p.2) (abs_nonneg _) hΓ_C0
    have hb2 (p : S × A) : |M.discount t s a p.1 * (∑' s'' : S,
        (M.transition (t + 1) p.1 p.2 s'').toReal * M.discount (t + 1) p.1 p.2 s'' *
          stateValue M π (t + 2) s'')| ≤ Γ_C * (Γ_C * (Γ_B * R_B)) := by
      rw [abs_mul, abs_of_nonneg (hγ t s a p.1)]
      refine mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ t s a p.1) ?_ (abs_nonneg _) hΓ_C0
      simp_rw [mul_assoc]
      refine pmf_abs_tsum_toReal_mul_le' (M.transition (t + 1) p.1 p.2)
        (f := fun s'' ↦ M.discount (t + 1) p.1 p.2 s'' * stateValue M π (t + 2) s'') fun s'' ↦ ?_
      rw [abs_mul, abs_of_nonneg (hγ (t + 1) p.1 p.2 s'')]
      exact mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ (t + 1) p.1 p.2 s'')
        (hsv_bnd (t + 2) s'') (abs_nonneg _) hΓ_C0
    rw [tsum_stepPMF_add M π t s a hb1 hb2]; refine tsum_congr fun s' ↦ ?_
    rw [show (fun a' : A ↦ (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
        (M.discount t s a s' * avgReward M (t + 1) s' a' +
          M.discount t s a s' * (∑' s'' : S, (M.transition (t + 1) s' a' s'').toReal *
            M.discount (t + 1) s' a' s'' * stateValue M π (t + 2) s''))) =
        fun a' ↦ ((M.transition t s a s').toReal * M.discount t s a s') *
          ((π (t + 1) s' a').toReal * actionValue M π (t + 1) s' a') from
      funext fun a' ↦ by rw [actionValue_eq_avgReward_add hγ hr hΓ π (t + 1) s' a']; ring,
      tsum_mul_left, stateValue_eq_tsum_actionValue hγ hr hΓ π (t + 1) s']
  | succ k ih =>
    intro t s a
    have hcm := hasCountableMarginals_trajMeasureFromStateAction M π t s a
    have heq1 : t + (k + 1) + 1 = t + 1 + (k + 1) := by omega
    have heq2 : t + (k + 1) + 2 = t + 1 + (k + 2) := by omega
    simp only [heq1, heq2]
    have hstep_mul (d : ℕ) (f : S × A → ℝ) (B : ℝ) (hB : ∀ u, |f u| ≤ B) :
        ∫ ω, discountProd M ω t (t + 1 + (k + d)) * f (ω (t + 1 + (k + d)))
          ∂(trajMeasureFromStateAction M π t s a) =
        ∑' s' : S, ∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          (M.discount t s a s' * ∫ y, discountProd M y (t + 1) (t + 1 + (k + d)) *
            f (y (t + 1 + (k + d))) ∂(trajMeasureFromStateAction M π (t + 1) s' a')) := by
      let g : TrajSpace S A → ℝ := fun y ↦
        discountProd M y (t + 1) (t + 1 + (k + d)) * f (y (t + 1 + (k + d)))
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 1 + (k + d)) *
            f (ω (t + 1 + (k + d)))) =
          fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 * g ω from funext fun ω ↦ by
            dsimp only [g]; rw [discountProd_succ_split M (↑ω) (by omega), mul_assoc]]
      exact integral_oneStep_discount_mul hγ hΓ π t s a (g := g)
        (fun _ _ hy ↦ by dsimp only [g]; rw [discountProd_congr M (fun j hj _ ↦ hy j hj),
          hy (t + 1 + (k + d)) (by omega)])
        ((hcm.aemeasurable_discountProd M (t + 1) (t + 1 + (k + d))).mul
          (measurable_traj_one f (t + 1 + (k + d))).aemeasurable)
        (fun y ↦ abs_discountProd_mul_le hγ hΓ y (t + 1) (k + d) (hB _))
    have hb_step (d : ℕ) (f : S × A → ℝ) (B : ℝ) (hB : ∀ u, |f u| ≤ B) (p : S × A) :
        |M.discount t s a p.1 * ∫ y, discountProd M y (t + 1) (t + 1 + (k + d)) *
          f (y (t + 1 + (k + d))) ∂(trajMeasureFromStateAction M π (t + 1) p.1 p.2)| ≤
          Γ_C * (Γ_C * B) := by
      rw [abs_mul, abs_of_nonneg (hγ t s a p.1)]
      exact mul_le_mul (discount_le_of_boundedDiscountSum hγ hΓ t s a p.1)
        (abs_integral_le_of_bound fun y ↦ abs_discountProd_mul_le hγ hΓ y (t + 1) (k + d) (hB _))
        (abs_nonneg _) hΓ_C0
    rw [hstep_mul 1 (fun u ↦ stateValue M π (t + 1 + (k + 1)) u.1) (Γ_B * R_B)
        (fun u ↦ hsv_bnd _ u.1),
      hstep_mul 1 (fun u ↦ avgReward M (t + 1 + (k + 1)) u.1 u.2) R_B
        (fun u ↦ abs_avgReward_le hr_le _ u.1 u.2),
      hstep_mul 2 (fun u ↦ stateValue M π (t + 1 + (k + 2)) u.1) (Γ_B * R_B)
        (fun u ↦ hsv_bnd _ u.1),
      tsum_stepPMF_add M π t s a
        (hb_step 1 (fun u ↦ avgReward M (t + 1 + (k + 1)) u.1 u.2) R_B
          (fun u ↦ abs_avgReward_le hr_le _ u.1 u.2))
        (hb_step 2 (fun u ↦ stateValue M π (t + 1 + (k + 2)) u.1) (Γ_B * R_B)
          (fun u ↦ hsv_bnd _ u.1))]
    refine tsum_congr fun s' ↦ tsum_congr fun a' ↦ ?_
    simp only [← Nat.add_assoc] at ih ⊢; rw [← mul_add, ← ih (t + 1) s' a']

/-- Finite-horizon $m$-step rollout identity ($m \ge 1$) for `actionValue` in terms of expected
immediate rewards and the state-value function at time `t + m`. -/
theorem actionValue_eq_sum_range_add_stateValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) {m : ℕ} (hm : 1 ≤ m) (s : S) (a : A) :
    actionValue M π t s a =
      (∑ i ∈ Finset.range m, ∫ ω, discountProd M ω t (t + i) *
        avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2
        ∂(trajMeasureFromStateAction M π t s a)) +
      ∫ ω, discountProd M ω t (t + m) * stateValue M π (t + m) (ω (t + m)).1
        ∂(trajMeasureFromStateAction M π t s a) := by
  let fAR (i : ℕ) (ω : TrajSpace S A) : ℝ :=
    discountProd M ω t (t + i) * avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2
  let fSV (n : ℕ) (ω : TrajSpace S A) : ℝ :=
    discountProd M ω t (t + n) * stateValue M π (t + n) (ω (t + n)).1
  change actionValue M π t s a = (∑ i ∈ Finset.range m,
    ∫ ω, fAR i ω ∂(trajMeasureFromStateAction M π t s a)) +
    ∫ ω, fSV m ω ∂(trajMeasureFromStateAction M π t s a)
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    have ⟨R_B, hR, hr_le⟩ := hr
    have h0 : ∫ ω, fAR 0 ω ∂(trajMeasureFromStateAction M π t s a) = avgReward M t s a := by
      rw [show fAR 0 = fun ω ↦ avgReward M t (ω t).1 (ω t).2 from funext fun ω ↦ by
        simp only [fAR, Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul]]
      exact integral_oneStep_const_trajMeasureFromStateAction M π t s a
        (f := fun u ↦ avgReward M t u.1 u.2) (fun u ↦ abs_avgReward_le hr_le t u.1 u.2)
    have h1 : ∫ ω, fSV 1 ω ∂(trajMeasureFromStateAction M π t s a) =
        ∑' s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          stateValue M π (t + 1) s' := by
      rw [show fSV 1 = fun ω ↦ M.discount t (ω t).1 (ω t).2 (ω (t + 1)).1 *
          stateValue M π (t + 1) (ω (t + 1)).1 from funext fun ω ↦ by
            simp only [fSV]; rw [discountProd_succ_left M (↑ω) t]]
      exact integral_oneStep_discount_stateValue hγ hr hΓ π t s a
    rw [h0, h1, actionValue_eq_avgReward_add hγ hr hΓ π t s a]
  | succ k hk ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    nth_rw 1 [ih]; rw [Finset.sum_range_succ (n := r.succ), add_assoc]; congr 1
    have hstep := integral_stateValue_eq_avgReward_add_stateValue_succ hγ hr hΓ π r t s a
    have heq1 : t + r.succ = t + r + 1 := by omega
    have heq2 : t + (r.succ + 1) = t + r + 2 := by omega
    have hrew1 : ∫ ω, fSV r.succ ω ∂(trajMeasureFromStateAction M π t s a) =
        ∫ ω, discountProd M ω t (t + r + 1) * stateValue M π (t + r + 1) (ω (t + r + 1)).1
          ∂(trajMeasureFromStateAction M π t s a) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [fSV]; rw [heq1])
    have hrew2 : ∫ ω, discountProd M ω t (t + r + 2) *
        stateValue M π (t + r + 2) (ω (t + r + 2)).1 ∂(trajMeasureFromStateAction M π t s a) =
        ∫ ω, fSV (r.succ + 1) ω ∂(trajMeasureFromStateAction M π t s a) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [fSV]; rw [heq2])
    exact hrew1.trans (hstep.trans (congrArg (HAdd.hAdd _) hrew2))

/-- Finite-horizon $m$-step rollout identity for `stateValue` in terms of expected immediate
rewards and the state-value function at time `t + m`. -/
theorem stateValue_eq_sum_range_add_stateValue {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t m : ℕ) (s : S) :
    stateValue M π t s =
      (∑ i ∈ Finset.range m, ∫ ω, discountProd M ω t (t + i) *
        avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2 ∂(trajMeasureFromState M π t s)) +
      ∫ ω, discountProd M ω t (t + m) * stateValue M π (t + m) (ω (t + m)).1
        ∂(trajMeasureFromState M π t s) := by
  have ⟨R_B, hR, hr_le⟩ := hr; have ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hsv_bnd := abs_stateValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have hcm := hasCountableMarginals_trajMeasureFromState M π t s
  let fAR (i : ℕ) (ω : TrajSpace S A) : ℝ :=
    discountProd M ω t (t + i) * avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2
  let fSV (n : ℕ) (ω : TrajSpace S A) : ℝ :=
    discountProd M ω t (t + n) * stateValue M π (t + n) (ω (t + n)).1
  have hint_ar (i : ℕ) : Integrable (fAR i) (trajMeasureFromState M π t s) :=
    integrable_of_discountProd_mul_bound hγ hΓ hcm
      (measurable_traj_one (fun u ↦ avgReward M (t + i) u.1 u.2) (t + i)).aemeasurable
      (fun _ ↦ abs_avgReward_le hr_le _ _ _) t i
  have hint_sv : Integrable (fSV m) (trajMeasureFromState M π t s) :=
    integrable_of_discountProd_mul_bound hγ hΓ hcm
      (measurable_traj_one (fun u ↦ stateValue M π (t + m) u.1) (t + m)).aemeasurable
      (fun _ ↦ hsv_bnd _ _) t m
  change stateValue M π t s =
    (∑ i ∈ Finset.range m, ∫ ω, fAR i ω ∂(trajMeasureFromState M π t s)) +
    ∫ ω, fSV m ω ∂(trajMeasureFromState M π t s)
  cases m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add]
    have hrew0 : fSV 0 = fun ω ↦ stateValue M π t (ω t).1 := funext fun ω ↦ by
      simp only [fSV, Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul]
    rw [hrew0, integral_trajMeasureFromState M π t s
      (hint_sv.congr (Filter.Eventually.of_forall fun ω ↦ congrFun hrew0 ω))]
    simp_rw [integral_oneStep_const_trajMeasureFromStateAction M π t s _
      (f := fun u ↦ stateValue M π t u.1) (fun u ↦ hsv_bnd t u.1)]
    rw [tsum_mul_right, pmf_tsum_toReal_eq_one' (π t s), one_mul]
  | succ k =>
    rw [stateValue_eq_tsum_actionValue hγ hr hΓ π t s]
    simp_rw [actionValue_eq_sum_range_add_stateValue hγ hr hΓ π t (Nat.succ_pos k) s, mul_add]
    have hsum_term (i : ℕ) : Summable (fun a : A ↦
        (π t s a).toReal * ∫ ω, fAR i ω ∂(trajMeasureFromStateAction M π t s a)) :=
      pmf_summable_toReal_mul' (π t s) fun a ↦ abs_integral_le_of_bound fun ω ↦
        abs_discountProd_mul_le hγ hΓ ω t i (abs_avgReward_le hr_le _ _ _)
    have hsum1 : Summable (fun a : A ↦ (π t s a).toReal *
        ∑ i ∈ Finset.range (k + 1), ∫ ω, fAR i ω ∂(trajMeasureFromStateAction M π t s a)) := by
      simpa only [Finset.mul_sum] using summable_sum fun i _ ↦ hsum_term i
    have hsum2 : Summable (fun a : A ↦ (π t s a).toReal *
        ∫ ω, fSV (k + 1) ω ∂(trajMeasureFromStateAction M π t s a)) :=
      pmf_summable_toReal_mul' (π t s) fun a ↦ abs_integral_le_of_bound fun ω ↦
        abs_discountProd_mul_le hγ hΓ ω t (k + 1) (hsv_bnd _ _)
    rw [hsum1.tsum_add hsum2, ← integral_trajMeasureFromState M π t s hint_sv]
    congr 1; simp_rw [Finset.mul_sum]; rw [Summable.tsum_finsetSum (fun i _ ↦ hsum_term i)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_trajMeasureFromState M π t s (hint_ar i)).symm

end ValueDefs

end Papers.arxiv_2511_17598
