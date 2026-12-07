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

public import Papers.arxiv_2511_17598.PerformanceDiff
public import Papers.arxiv_2511_17598.PolicyGradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Policy Advantage, Importance Sampling, and TRPO Policy Improvement Bounds

This module formalizes Section 4.2 (`policyAdvantage`, Lemma 4.3, Assumption 4.1, and
Theorem 4.4) from Section 4 and Appendix `\label{sec:apndx-proofs}`
of Zhizuo Chen and Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision
Processes for Reinforcement Learning* (`arXiv:2511.17598v2`), in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Policy advantage, derivative at `θ₀`, and Lemma 4.3**: `policyAdvantage`,
   `policyAdvantage_self`, `policyAdvantageVec`, `policyAdvantageVec_eq_tsum`,
   `hasDerivAt_policyAdvantage_self`, `deriv_policyAdvantage_self_eq_deriv_stateValue`,
   importance-sampling Lemma 4.3 (`policyAdvantage_eq_tsum_integral_importance`,
   `policyAdvantage_eq_integral_importance`) under support inclusion alone, and
   `exists_counterexample_policyAdvantage_importance` showing support inclusion is sharp even with
   `HasTRPODiscountBound` and strictly positive denominator a.s. under `π`.
2. **TRPO policy improvement bound (Assumption 4.1 and Theorem 4.4)**: `HasTRPODiscountBound`,
   `pmfTVDist`, `policyMaxTVDist`, maximal coupling (`maximalCouplingPMF`,
   `one_sub_one_sub_pow_le`, `abs_performanceDifference_sub_policyAdvantage_le_coupling`), matrix
   telescoping (`norm_policyMat_sub_mulVec_le`, `norm_policyMat_mulVec_advantageVec_le`,
   `norm_stateStepMat_sub_mulVec_le`, `norm_stateStepProd_sub_mulVec_le`,
   `abs_performanceDifference_sub_policyAdvantage_le_matrix`), main bound
   `abs_performanceDifference_sub_policyAdvantage_le`, existential wrapper
   `exists_abs_performanceDifference_sub_policyAdvantage_le`, and monotonic surrogate improvement
   (`expected_stateValue_ge_of_surrogate`, `expected_stateValue_mono_of_surrogate_nonneg`,
   `expected_stateValue_mono_of_argmax_surrogate`, `monotone_expected_stateValue_of_trpo_iter`).

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`, Section 4.2 & Appendix):
  * `\label{D-oper-def}`, `\label{D-oper-nvmdp-mat}`: `policyAdvantage`, `policyAdvantage_self`,
    `policyAdvantageVec`, `policyAdvantageVec_eq_tsum`.
  * `\label{D-oper-pol-grad}`: `hasDerivAt_policyAdvantage_self`,
    `deriv_policyAdvantage_self_eq_deriv_stateValue`.
  * `\label{thm:D-oper-trans}`: `policyAdvantage_eq_tsum_integral_importance`,
    `policyAdvantage_eq_integral_importance` (with sharp support-inclusion counterexample
    `exists_counterexample_policyAdvantage_importance`).
  * `\label{asm:trpo-Gamma-bd}`: `HasTRPODiscountBound`.
  * `\label{tvdist-upb}`: `pmfTVDist`, `policyMaxTVDist`.
  * `\label{thm:prfm-diff-absbnd}`, `\label{prfm-diff-lwb-startdistr}`:
    `abs_performanceDifference_sub_policyAdvantage_le_coupling`,
    `abs_performanceDifference_sub_policyAdvantage_le_matrix`,
    `abs_performanceDifference_sub_policyAdvantage_le`,
    `exists_abs_performanceDifference_sub_policyAdvantage_le`,
    `expected_stateValue_ge_of_surrogate`, `expected_stateValue_mono_of_surrogate_nonneg`,
    `expected_stateValue_mono_of_argmax_surrogate`, `monotone_expected_stateValue_of_trpo_iter`.

## Formalization notes

See `Papers/arxiv_2511_17598/README.md` (`## Formalization Notes`): Lemma 4.3 requires the
support-inclusion condition `0 < (π' i s' a').toReal → 0 < (π i s' a').toReal`, witnessed by
`exists_counterexample_policyAdvantage_importance` where the denominator `(π i (ω i).1 (ω i).2)`
is strictly positive (`= 1`) almost surely under `trajMeasureFromState M π 0 false`.
-/

public section

namespace Papers.arxiv_2511_17598

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

/-! ### Policy Advantage, Directional Derivative, and Lemma 4.3 -/

section PolicyAdvantage

variable {S A : Type*}

/-- Policy advantage function:
$D^{\pi, \pi'}_t(s) = \sum_{i=t}^\infty
\mathbb{E}^{a_t, s_{t+1}, \dots, s_i \sim \pi, a_i \sim \pi'}
[\Gamma^\tau_{t, i} A^\pi_i(s_i, a_i) \mid s_t = s]$. -/
noncomputable def policyAdvantage [Fintype A] (M : NVMDP S A) (π π' : Policy S A)
    (t : ℕ) (s : S) : ℝ :=
  ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
    (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
      advantage M π (t + i) (ω (t + i)).1 a')
    ∂(trajMeasureFromState M π t s)

/-- Definitional unfolding of `policyAdvantage`. -/
theorem policyAdvantage_def [Fintype A] (M : NVMDP S A) (π π' : Policy S A) (t : ℕ) (s : S) :
    policyAdvantage M π π' t s =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
          advantage M π (t + i) (ω (t + i)).1 a')
        ∂(trajMeasureFromState M π t s) := by rfl

/-- Policy advantage of a policy with respect to itself vanishes: $D^{\pi, \pi}_t(s) = 0$. -/
theorem policyAdvantage_self [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) :
    policyAdvantage M π π t s = 0 := by
  rw [policyAdvantage_def]
  have h0 (i : ℕ) : (∫ ω, discountProd M ω t (t + i) *
      (∑ a' : A, (π (t + i) (ω (t + i)).1 a').toReal *
        advantage M π (t + i) (ω (t + i)).1 a')
      ∂(trajMeasureFromState M π t s)) = 0 := by
    rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) *
        (∑ a' : A, (π (t + i) (ω (t + i)).1 a').toReal *
          advantage M π (t + i) (ω (t + i)).1 a')) = fun _ ↦ 0 from
      funext fun _ ↦ by rw [sum_action_mul_advantage_eq_zero hγ hr hΓ, mul_zero], integral_zero]
  simp_rw [h0]; exact tsum_zero

/-- **Lemma 4.3 (`\label{thm:D-oper-trans}`, Term-by-Term Importance Sampling Form)**:
whenever `0 < (π' i s' a').toReal` implies `0 < (π i s' a').toReal` for all `i ≥ t`, each
summand of `policyAdvantage` equals the importance-sampled expectation under `π`, without
requiring a uniform likelihood-ratio bound or finite state space. -/
theorem policyAdvantage_eq_tsum_integral_importance [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t : ℕ)
    (hac : ∀ i ≥ t, ∀ s' a', 0 < (π' i s' a').toReal → 0 < (π i s' a').toReal)
    (s : S) :
    policyAdvantage M π π' t s =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        ((π' (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal /
          (π (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal)
        ∂(trajMeasureFromState M π t s) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le_pair tr n).1) (fun tr n ↦ (hΓ_le_pair tr n).2) π
  let g : ℕ → S × A → ℝ := fun k u ↦
    advantage M π k u.1 u.2 * ((π' k u.1 u.2).toReal / (π k u.1 u.2).toReal)
  have hg_w (k : ℕ) (x : S) :
      ∑ a' : A, (π (t + k) x a').toReal * |g (t + k) (x, a')| ≤ 2 * Γ_B * R_B := by
    calc ∑ a' : A, (π (t + k) x a').toReal * |g (t + k) (x, a')|
      _ ≤ ∑ a' : A, (π' (t + k) x a').toReal * (2 * Γ_B * R_B) :=
        Finset.sum_le_sum fun a' _ ↦ by
          dsimp only [g]
          rw [abs_mul, abs_div, abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg ENNReal.toReal_nonneg]
          by_cases hp0 : (π (t + k) x a').toReal = 0
          · have hp'0 : (π' (t + k) x a').toReal = 0 := by
              by_contra hne
              exact absurd (hac (t + k) (Nat.le_add_right t k) x a'
                (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))) (by simp [hp0])
            simp [hp0, hp'0]
          · rw [mul_left_comm, mul_div_cancel₀ _ hp0, mul_comm]
            exact mul_le_mul_of_nonneg_left (hadv_bnd (t + k) x a') ENNReal.toReal_nonneg
      _ = 2 * Γ_B * R_B := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul]
  have hpoint (k : ℕ) (x : S) :
      ∑ a' : A, (π (t + k) x a').toReal * g (t + k) (x, a') =
      ∑ a' : A, (π' (t + k) x a').toReal * advantage M π (t + k) x a' := by
    refine Finset.sum_congr rfl fun a' _ ↦ ?_; dsimp only [g]
    by_cases hp0 : (π (t + k) x a').toReal = 0
    · have hp'0 : (π' (t + k) x a').toReal = 0 := by
        by_contra hne
        exact absurd (hac (t + k) (Nat.le_add_right t k) x a'
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))) (by simp [hp0])
      simp [hp0, hp'0]
    · rw [mul_left_comm, mul_div_cancel₀ _ hp0, mul_comm]
  rw [policyAdvantage_def]
  refine tsum_congr fun k ↦ ?_
  have hstep := integral_discountProd_mul_eq_integral_action_sum_of_weighted_bound
    hγ hΓ' π t k s g (by positivity) hg_w
  simp_rw [hpoint] at hstep
  rw [← hstep]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)

/-- **Lemma 4.3**:
whenever `0 < (π' i s' a').toReal` implies `0 < (π i s' a').toReal` for all `i ≥ t`,
$D^{\pi, \pi'}_t(s) = \mathbb{E}^\pi[\sum_{i=t}^\infty \Gamma^\tau_{t, i} A^\pi_i(s_i, a_i)
\frac{\pi'_i(a_i \mid s_i)}{\pi_i(a_i \mid s_i)} \mid s_t = s]$, without requiring a uniform
likelihood-ratio bound or finite state space. -/
theorem policyAdvantage_eq_integral_importance [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t : ℕ)
    (hac : ∀ i ≥ t, ∀ s' a', 0 < (π' i s' a').toReal → 0 < (π i s' a').toReal)
    (s : S) :
    policyAdvantage M π π' t s =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        ((π' (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal /
          (π (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal))
        ∂(trajMeasureFromState M π t s) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le_pair tr n).1) (fun tr n ↦ (hΓ_le_pair tr n).2) π
  let g : ℕ → S × A → ℝ := fun k u ↦
    advantage M π k u.1 u.2 * ((π' k u.1 u.2).toReal / (π k u.1 u.2).toReal)
  have hg_w (k : ℕ) (x : S) :
      ∑ a' : A, (π (t + k) x a').toReal * |g (t + k) (x, a')| ≤ 2 * Γ_B * R_B := by
    calc ∑ a' : A, (π (t + k) x a').toReal * |g (t + k) (x, a')|
      _ ≤ ∑ a' : A, (π' (t + k) x a').toReal * (2 * Γ_B * R_B) :=
        Finset.sum_le_sum fun a' _ ↦ by
          dsimp only [g]
          rw [abs_mul, abs_div, abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg ENNReal.toReal_nonneg]
          by_cases hp0 : (π (t + k) x a').toReal = 0
          · have hp'0 : (π' (t + k) x a').toReal = 0 := by
              by_contra hne
              exact absurd (hac (t + k) (Nat.le_add_right t k) x a'
                (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))) (by simp [hp0])
            simp [hp0, hp'0]
          · rw [mul_left_comm, mul_div_cancel₀ _ hp0, mul_comm]
            exact mul_le_mul_of_nonneg_left (hadv_bnd (t + k) x a') ENNReal.toReal_nonneg
      _ = 2 * Γ_B * R_B := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul]
  have hint :
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) * g (t + i) (ω (t + i)))
        ∂(trajMeasureFromState M π t s) =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) * g (t + i) (ω (t + i))
        ∂(trajMeasureFromState M π t s) :=
    integral_tsum_traj_discountProd_of_weighted_bound hγ hΓ' π t s g (by positivity) hg_w
  rw [policyAdvantage_eq_tsum_integral_importance hγ ⟨R_B, hR, hr_le⟩ hΓ' π π' t hac s]
  rw [show (fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
      advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2 *
      ((π' (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal /
        (π (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal)) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) * g (t + i) (ω (t + i)) from
    funext fun ω ↦ tsum_congr fun i ↦ by dsimp only [g]; ring, hint]
  exact tsum_congr fun i ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)

/-- Policy advantage vector $\bm{D}^{\pi, \pi'}_t \in \mathbb{R}^{|S|}$. -/
noncomputable def policyAdvantageVec [Fintype A] (M : NVMDP S A) (π π' : Policy S A)
    (t : ℕ) : S → ℝ :=
  fun s ↦ policyAdvantage M π π' t s

/-- Definitional unfolding of `policyAdvantageVec`. -/
theorem policyAdvantageVec_def [Fintype A] (M : NVMDP S A) (π π' : Policy S A) (t : ℕ) :
    policyAdvantageVec M π π' t = fun s ↦ policyAdvantage M π π' t s := by rfl

/-- Pointwise evaluation of `policyAdvantageVec`. -/
@[simp, grind =]
theorem policyAdvantageVec_apply [Fintype A] (M : NVMDP S A) (π π' : Policy S A)
    (t : ℕ) (s : S) :
    policyAdvantageVec M π π' t s = policyAdvantage M π π' t s := by rfl

/-- Matrix series representation of policy advantage. -/
theorem policyAdvantageVec_eq_tsum [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t : ℕ) :
    policyAdvantageVec M π π' t =
      ∑' i : ℕ, (stateStepProd M π t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i))) := by
  have hterm (i : ℕ) (x : S) :
      (∫ ω, discountProd M ω t (t + i) *
        (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
          advantage M π (t + i) (ω (t + i)).1 a')
        ∂(trajMeasureFromState M π t x)) =
      ((stateStepProd M π t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) x := by
    let f_i : S × A → ℝ := fun u ↦
      ∑ a' : A, (π' (t + i) u.1 a').toReal * advantage M π (t + i) u.1 a'
    change (∫ ω, discountProd M ω t (t + i) * f_i (ω (t + i))
      ∂(trajMeasureFromState M π t x)) = _
    rw [integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ π f_i i t x]
    refine congrArg (fun v ↦ ((stateStepProd M π t (t + i)).mulVec v) x) (funext fun y ↦ ?_)
    simp only [policyMat_mulVec_apply, f_i, ← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul,
      advantageVec_apply]
  have hsummable : Summable (fun i : ℕ ↦
      (stateStepProd M π t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) := by
    rw [Pi.summable]; intro x; simp_rw [← hterm]
    obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
    have hadv_bnd := abs_advantage_le hγ hR.le hr_le
      (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
    exact summable_traj_discountProd hγ ⟨Γ_B, hΓ0, hΓ_le⟩ π t x _ (by positivity) fun i u ↦
      pmf_abs_sum_mul_le' (π' (t + i) u.1) fun a' ↦ hadv_bnd (t + i) u.1 a'
  ext s; rw [policyAdvantageVec_apply, policyAdvantage_def]; simp_rw [hterm]
  exact (tsum_vec_apply _ hsummable s).symm

/-- Directional derivative of policy advantage with respect to the second policy argument at
$\theta = \theta_0$:
$\frac{d}{d\theta} D^{\pi(\theta_0), \pi(\theta)}_t(s)\big|_{\theta = \theta_0} =
\frac{d}{d\theta} V^{\pi(\theta)}_t(s)\big|_{\theta = \theta_0}$, proved directly under
`HasNonnegDiscount`, `HasBoundedRewards`, and `HasBoundedDiscountSum` via the mean value theorem
and dominated convergence without higher-order discount-moment or connectedness assumptions. -/
theorem hasDerivAt_policyAdvantage_self [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    HasDerivAt (fun θ ↦ policyAdvantage M (π θ₀) (π θ) t s)
      (∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hr' : HasBoundedRewards M := ⟨R_B, hR, hr_le⟩
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le_pair tr n).1) (fun tr n ↦ (hΓ_le_pair tr n).2) (π θ₀)
  let μ := trajMeasureFromState M (π θ₀) t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M (π θ₀) t s
  let L : ℝ := ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
    (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a) ∂μ
  let C0 : ℝ := (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  let M_const : ℝ := 2 * C0
  have hM_const : 0 ≤ M_const := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open θ₀ hθ₀
  let gR : ℕ → ℝ → S × A → ℝ := fun i θ u ↦
    ‖θ - θ₀‖⁻¹ * ∑ a : A, (((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) -
      (θ - θ₀) * dπ θ₀ (t + i) u.1 a) * advantage M (π θ₀) (t + i) u.1 a
  let R : ℕ → ℝ → TrajSpace S A → ℝ := fun i θ ω ↦
    discountProd M ω t (t + i) * gR i θ (ω (t + i))
  have hπ_lip {θ : ℝ} (hθ_b : θ ∈ Metric.ball θ₀ δ) (k : ℕ) (x : S) (a : A) :
      |(π θ k x a).toReal - (π θ₀ k x a).toReal| ≤ D_B * ‖θ - θ₀‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_ball θ₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hπ z (hball hz) k x a).hasDerivWithinAt)
        (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hd z (hball hz) k x a)
        (Metric.mem_ball_self hδ) hθ_b
  have hR_sum_le {θ : ℝ} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (u : S × A) :
      |∑ a : A, (((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) -
        (θ - θ₀) * dπ θ₀ (t + i) u.1 a) * advantage M (π θ₀) (t + i) u.1 a| ≤
      M_const * ‖θ - θ₀‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : A, |(((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) -
          (θ - θ₀) * dπ θ₀ (t + i) u.1 a) * advantage M (π θ₀) (t + i) u.1 a|
      _ ≤ ∑ _a : A, (2 * D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]
        refine mul_le_mul ((abs_sub _ _).trans ?_) (hadv_bnd (t + i) u.1 a) (abs_nonneg _)
          (by positivity)
        have h2 : |(θ - θ₀) * dπ θ₀ (t + i) u.1 a| ≤ D_B * ‖θ - θ₀‖ := by
          rw [abs_mul, mul_comm, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hd θ₀ hθ₀ (t + i) u.1 a) (abs_nonneg _)
        exact (add_le_add (hπ_lip hθ_b (t + i) u.1 a) h2).trans_eq (by ring)
      _ = M_const * ‖θ - θ₀‖ := by simp [M_const, C0]; ring
  have hgR_le {θ : ℝ} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (u : S × A) :
      |gR i θ u| ≤ M_const := by
    dsimp only [gR]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    by_cases hθ0 : θ = θ₀
    · simp [hθ0, hM_const]
    · have hnpos : ‖θ - θ₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hθ0)
      calc ‖θ - θ₀‖⁻¹ * |∑ a : A, _|
        _ ≤ ‖θ - θ₀‖⁻¹ * (M_const * ‖θ - θ₀‖) :=
          mul_le_mul_of_nonneg_left (hR_sum_le hθ_b i u) (inv_nonneg.2 (norm_nonneg _))
        _ = M_const := by rw [mul_left_comm, inv_mul_cancel₀ hnpos, mul_one]
  have hR_norm_le {θ : ℝ} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (ω : TrajSpace S A) :
      |R i θ ω| ≤ discountProd M ω t (t + i) * M_const := by
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
    exact mul_le_mul_of_nonneg_left (hgR_le hθ_b i (ω (t + i)))
      (discountProd_nonneg hγ ω t (t + i))
  have hR_int {θ : ℝ} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) : Integrable (R i θ) μ :=
    integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (gR i θ) (hgR_le hθ_b i)
  have hterm_tendsto (i : ℕ) : Tendsto (fun θ ↦ ∫ ω, R i θ ω ∂μ) (𝓝[≠] θ₀) (𝓝 0) := by
    have hmeas (θ : ℝ) : AEStronglyMeasurable (R i θ) μ :=
      (aemeasurable_discountProd_mul' hcm (gR i θ) i).aestronglyMeasurable
    have h_ev_ball : ∀ᶠ θ in 𝓝[≠] θ₀, θ ∈ Metric.ball θ₀ δ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ₀ hδ)
    have h_bound : ∀ᶠ θ in 𝓝[≠] θ₀, ∀ᵐ ω ∂μ, ‖R i θ ω‖ ≤ Γ_B * M_const := by
      filter_upwards [h_ev_ball] with θ hθ_b
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact (hR_norm_le hθ_b i ω).trans (mul_le_mul_of_nonneg_right
        (((hΓ_le_pair ω t).1.le_tsum i fun k _ ↦
          discountProd_nonneg hγ ω t (t + k)).trans (hΓ_le_pair ω t).2) hM_const)
    have h_lim : ∀ᵐ ω ∂μ, Tendsto (fun θ ↦ R i θ ω) (𝓝[≠] θ₀) (𝓝 0) := by
      filter_upwards with ω
      have hrew (θ : ℝ) : R i θ ω = discountProd M ω t (t + i) * ∑ a : A,
          (‖θ - θ₀‖⁻¹ * (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) -
            (θ - θ₀) * dπ θ₀ (t + i) (ω (t + i)).1 a)) *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a := by
        dsimp only [R, gR]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      simp_rw [hrew]
      have hterm_a (a : A) : Tendsto (fun θ ↦
          (‖θ - θ₀‖⁻¹ * (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) -
            (θ - θ₀) * dπ θ₀ (t + i) (ω (t + i)).1 a)) *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a) (𝓝[≠] θ₀) (𝓝 0) := by
        have hf_t := (hasFDerivAt_iff_tendsto.1
          (hπ θ₀ hθ₀ (t + i) (ω (t + i)).1 a).hasFDerivAt).mono_left
          (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
        have hq : Tendsto (fun θ ↦ ‖θ - θ₀‖⁻¹ * (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) -
            (θ - θ₀) * dπ θ₀ (t + i) (ω (t + i)).1 a)) (𝓝[≠] θ₀) (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
          simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            smul_eq_mul] using hf_t
        simpa using hq.mul_const (advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
      simpa using (tendsto_finsetSum Finset.univ fun a _ ↦ hterm_a a).const_mul
        (discountProd M ω t (t + i))
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Γ_B * M_const)
      (Filter.Eventually.of_forall hmeas) h_bound (integrable_const _) h_lim
  let maj : ℕ → ℝ := fun i ↦ ∫ ω, discountProd M ω t (t + i) * M_const ∂μ
  have hmaj_sum : Summable maj :=
    summable_traj_discountProd hγ hΓ' (π θ₀) t s (fun _ _ ↦ M_const) hM_const
      fun _ _ ↦ (abs_of_nonneg hM_const).le
  have htsum_tendsto :
      Tendsto (fun θ ↦ ∑' i : ℕ, |∫ ω, R i θ ω ∂μ|) (𝓝[≠] θ₀) (𝓝 0) := by
    have h0 : (∑' _i : ℕ, (0 : ℝ)) = 0 := tsum_zero
    rw [← h0]
    refine tendsto_tsum_of_dominated_convergence hmaj_sum
      (fun i ↦ by simpa using (hterm_tendsto i).abs) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ₀ hδ)] with θ hθ_b i
    rw [Real.norm_eq_abs, abs_abs]
    exact (norm_integral_le_integral_norm _).trans <|
      integral_mono (hR_int hθ_b i).norm
        (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (fun _ ↦ M_const)
          (fun _ ↦ (abs_of_nonneg hM_const).le))
        fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_norm_le hθ_b i ω
  have ht_ne :
      Tendsto (fun θ ↦ ‖θ - θ₀‖⁻¹ * ‖policyAdvantage M (π θ₀) (π θ) t s -
        policyAdvantage M (π θ₀) (π θ₀) t s - (θ - θ₀) * L‖) (𝓝[≠] θ₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htsum_tendsto
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ₀ hδ),
      self_mem_nhdsWithin] with θ hθ_b hθ_ne
    have hself0 : policyAdvantage M (π θ₀) (π θ₀) t s = 0 :=
      policyAdvantage_self hγ hr' hΓ' (π θ₀) t s
    let f1 : ℕ → S × A → ℝ := fun i u ↦
      ∑ a : A, (π θ (t + i) u.1 a).toReal * advantage M (π θ₀) (t + i) u.1 a
    let f2 : ℕ → S × A → ℝ := fun i u ↦
      ∑ a : A, dπ θ₀ (t + i) u.1 a * advantage M (π θ₀) (t + i) u.1 a
    have hf1_le (i : ℕ) (u : S × A) : |f1 i u| ≤ 2 * Γ_B * R_B :=
      pmf_abs_sum_mul_le' (π θ (t + i) u.1) (hadv_bnd (t + i) u.1)
    have hf2_le (i : ℕ) (u : S × A) : |f2 i u| ≤ C0 := by
      calc |f2 i u|
        _ ≤ ∑ a : A, |dπ θ₀ (t + i) u.1 a * advantage M (π θ₀) (t + i) u.1 a| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, D_B * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hd θ₀ hθ₀ (t + i) u.1 a) (hadv_bnd (t + i) u.1 a) (abs_nonneg _) hD
        _ = C0 := by simp [C0]; ring
    have hs1 := summable_traj_discountProd hγ hΓ' (π θ₀) t s f1 (by positivity) hf1_le
    have hs2 := (summable_traj_discountProd hγ hΓ' (π θ₀) t s f2 hC0 hf2_le).mul_left (θ - θ₀)
    rw [hself0, sub_zero, policyAdvantage_def, show (θ - θ₀) * L = ∑' i : ℕ, (θ - θ₀) *
      ∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ from tsum_mul_left.symm,
      ← hs1.tsum_sub hs2, Real.norm_eq_abs]
    have hdiff_eq (i : ℕ) :
        (∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
        (θ - θ₀) * (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ) =
        ∫ ω, discountProd M ω t (t + i) *
          ∑ a : A, (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) -
            (θ - θ₀) * dπ θ₀ (t + i) (ω (t + i)).1 a) *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a ∂μ := by
      rw [← integral_const_mul, ← integral_sub
        (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (f1 i) (hf1_le i))
        ((integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (f2 i) (hf2_le i)).const_mul (θ - θ₀))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have h0 := sum_action_mul_advantage_eq_zero hγ hr' hΓ' (π θ₀) (t + i) (ω (t + i)).1
      calc discountProd M ω t (t + i) * f1 i (ω (t + i)) -
            (θ - θ₀) * (discountProd M ω t (t + i) * f2 i (ω (t + i)))
        _ = discountProd M ω t (t + i) * (f1 i (ω (t + i)) -
              (∑ a : A, (π θ₀ (t + i) (ω (t + i)).1 a).toReal *
                advantage M (π θ₀) (t + i) (ω (t + i)).1 a) -
              (θ - θ₀) * f2 i (ω (t + i))) := by rw [h0, sub_zero]; ring
        _ = _ := by
          congr 1
          simp only [f1, f2, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hR_term (i : ℕ) :
        ‖θ - θ₀‖⁻¹ * |∫ ω, discountProd M ω t (t + i) *
          ∑ a : A, (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) -
            (θ - θ₀) * dπ θ₀ (t + i) (ω (t + i)).1 a) *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a ∂μ| =
        |∫ ω, R i θ ω ∂μ| := by
      rw [← abs_of_nonneg (inv_nonneg.2 (norm_nonneg (θ - θ₀))), ← abs_mul, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [R, gR]; ring
    have hnorm_sum_diff : Summable (fun i : ℕ ↦ |∫ ω, R i θ ω ∂μ|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦
        (norm_integral_le_integral_norm _).trans <|
          integral_mono (hR_int hθ_b i).norm
            (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (fun _ ↦ M_const)
              (fun _ ↦ (abs_of_nonneg hM_const).le))
            fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_norm_le hθ_b i ω) hmaj_sum
    have hsum_abs : Summable (fun i : ℕ ↦
        ‖(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
          (θ - θ₀) * (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (hnorm_sum_diff.mul_left ‖θ - θ₀‖)
      rw [Real.norm_eq_abs, hdiff_eq i, ← hR_term i, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hθ_ne)), one_mul]
    calc ‖θ - θ₀‖⁻¹ * |∑' i : ℕ, ((∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
          (θ - θ₀) * (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ))|
      _ ≤ ‖θ - θ₀‖⁻¹ * ∑' i : ℕ, |(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
            (θ - θ₀) * (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ)| :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs)
          (inv_nonneg.2 (norm_nonneg _))
      _ = ∑' i : ℕ, ‖θ - θ₀‖⁻¹ * |(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
            (θ - θ₀) * (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ)| :=
        tsum_mul_left.symm
      _ = ∑' i : ℕ, |∫ ω, R i θ ω ∂μ| := tsum_congr fun i ↦ by rw [hdiff_eq i, hR_term i]
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  have ht_pure : Tendsto (fun θ ↦ ‖θ - θ₀‖⁻¹ *
      ‖policyAdvantage M (π θ₀) (π θ) t s - policyAdvantage M (π θ₀) (π θ₀) t s -
        ContinuousLinearMap.toSpanSingleton ℝ L (θ - θ₀)‖) (pure θ₀) (𝓝 0) := by
    rw [tendsto_pure_left]; intro u hu; simp [mem_of_mem_nhds hu]
  have ht_sup := ht_pure.sup (by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using ht_ne)
  rwa [← nhdsWithin_insert, show insert θ₀ ({θ₀}ᶜ : Set ℝ) = Set.univ by ext x; simp [em],
    nhdsWithin_univ] at ht_sup

/-- Directional derivative equality:
$\frac{d}{d\theta} D^{\pi(\theta_0), \pi(\theta)}_t(s)\big|_{\theta = \theta_0} =
\frac{d}{d\theta} V^{\pi(\theta)}_t(s)\big|_{\theta = \theta_0}$. -/
theorem deriv_policyAdvantage_self_eq_deriv_stateValue [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    deriv (fun θ ↦ policyAdvantage M (π θ₀) (π θ) t s) θ₀ =
      deriv (fun θ ↦ stateValue M (π θ) t s) θ₀ :=
  (hasDerivAt_policyAdvantage_self hγ hr hΓ hU_open hθ₀ hπ hD hd t s).deriv.trans
    (hasDerivAt_stateValue_scalar hγ hr hΓ hvan hU_open hθ₀ hπ hD hd t s).deriv.symm

end PolicyAdvantage

/-! ### Assumption 4.1 and TRPO Policy Improvement Bound (Theorem 4.4) -/

section TRPOImprovement

variable {S A : Type*}

/-- **Assumption 4.1**: there exists $M_{bd} > 0$ such that
$\sum_{i = t}^\infty (i - t) \prod_{j = t + 1}^i \max_{s, a, s'} \gamma_j(s, a, s') < M_{bd}$
for all $t \ge 0$. -/
def HasTRPODiscountBound (M : NVMDP S A) : Prop :=
  ∃ M_bd : ℝ, 0 < M_bd ∧ ∀ t : ℕ,
    Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
    ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd

/-- Definitional unfolding of `HasTRPODiscountBound`. -/
theorem hasTRPODiscountBound_def (M : NVMDP S A) :
    HasTRPODiscountBound M =
      ∃ M_bd : ℝ, 0 < M_bd ∧ ∀ t : ℕ,
        Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
        ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd := by rfl

/-- Characterization of `HasTRPODiscountBound`. -/
@[simp, grind =]
theorem hasTRPODiscountBound_iff {M : NVMDP S A} :
    HasTRPODiscountBound M ↔
      ∃ M_bd : ℝ, 0 < M_bd ∧ ∀ t : ℕ,
        Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
        ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd := by rfl

/-- Counterexample showing that support inclusion (`hac`) cannot be omitted in Lemma 4.3, even
when `HasTRPODiscountBound M` holds and the denominator `(π i (ω i).1 (ω i).2).toReal` is strictly
positive (`= 1`) almost surely under `trajMeasureFromState M π 0 false`. -/
theorem exists_counterexample_policyAdvantage_importance :
    ∃ (M : NVMDP Bool Bool) (π π' : Policy Bool Bool),
      IsRegularNVMDP M ∧ HasTRPODiscountBound M ∧
      (∀ᵐ ω ∂(trajMeasureFromState M π 0 false), ∀ i, 0 < (π i (ω i).1 (ω i).2).toReal) ∧
      policyAdvantage M π π' 0 false = 1 ∧
      (∫ ω, (∑' i : ℕ, discountProd M ω 0 (0 + i) *
        advantage M π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2 *
        ((π' (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal /
          (π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal))
        ∂(trajMeasureFromState M π 0 false)) = 0 ∧
      policyAdvantage M π π' 0 false ≠
        ∫ ω, (∑' i : ℕ, discountProd M ω 0 (0 + i) *
          advantage M π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2 *
          ((π' (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal /
            (π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal))
          ∂(trajMeasureFromState M π 0 false) := by
  let M : NVMDP Bool Bool :=
    { transition := fun _ s _ ↦ PMF.pure s
      reward := fun _ _ a _ ↦ if a then 1 else 0
      discount := fun _ _ _ _ ↦ 0 }
  let π : Policy Bool Bool := fun _ _ ↦ PMF.pure false
  let π' : Policy Bool Bool := fun _ _ ↦ PMF.pure true
  have hreg : IsRegularNVMDP M :=
    isRegularNVMDP_of_discount_lt_one (M := M) (γ := 0) (fun _ _ _ _ ↦ le_rfl)
      ⟨1, zero_lt_one, fun _ _ a _ ↦ by cases a <;> norm_num [M]⟩ le_rfl zero_lt_one
      (fun _ _ _ _ ↦ le_rfl)
  have htrpo : HasTRPODiscountBound M := by
    rw [hasTRPODiscountBound_iff]
    refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    have hzero : (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) = fun _ ↦ 0 := by
      ext i; cases i with
      | zero => simp
      | succ k =>
        have hmd0 : maxDiscount M t = 0 :=
          le_antisymm (maxDiscount_le_of_nonneg le_rfl fun _ _ _ ↦ le_rfl)
            (maxDiscount_nonneg hreg.nonnegDiscount t)
        rw [maxDiscountProd_succ_split M (by omega : t < t + (k + 1)), hmd0, zero_mul, mul_zero]
    rw [hzero]; exact ⟨summable_zero, by simp⟩
  have hae_pos : ∀ᵐ ω ∂(trajMeasureFromState M π 0 false),
      ∀ i, 0 < (π i (ω i).1 (ω i).2).toReal := by
    rw [ae_all_iff]; intro i
    have hact_zero : ∀ k t s,
        trajMeasureFromStateAction M π t s false {ω | (ω (t + k)).2 ≠ false} = 0 := by
      have hind (t n : ℕ) (s : Bool) (Φ : (Bool × Bool) → (Bool × Bool) → TrajSpace Bool Bool → ℝ)
          (hΦ_eq : ∀ ω, Φ (ω t) (ω (t + 1)) ω = if (ω n).2 = false then 0 else 1)
          (hΦ_dep : ∀ s' a' y₁ y₂, (∀ m ≥ t + 1, y₁ m = y₂ m) →
            Φ (s, false) (s', a') y₁ = Φ (s, false) (s', a') y₂)
          (hΦ_int : ∀ s' a', (π (t + 1) s' a').toReal = 0 ∨
            ∫ y, Φ (s, false) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a') = 0) :
          trajMeasureFromStateAction M π t s false {ω | (ω n).2 ≠ false} = 0 := by
        let S₁ : Set (TrajSpace Bool Bool) := {ω | (ω n).2 ≠ false}
        have hmeas : MeasurableSet S₁ := measurableSet_traj_coord n {u | u.2 ≠ false}
        have hphi : (fun ω ↦ Φ (ω t) (ω (t + 1)) ω) = S₁.indicator 1 := funext fun ω ↦ by
          rw [hΦ_eq, Set.indicator_apply]; dsimp only [S₁, Set.mem_ofPred_eq, Pi.one_apply]
          split_ifs <;> simp_all
        have h0 : ∫ ω, Φ (ω t) (ω (t + 1)) ω ∂(trajMeasureFromStateAction M π t s false) = 0 := by
          rw [integral_trajMeasureFromStateAction_oneStep M π t s false Φ hΦ_dep
            (hphi ▸ (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hmeas)]
          have ht (s' a' : Bool) : (M.transition t s false s').toReal * (π (t + 1) s' a').toReal *
              ∫ y, Φ (s, false) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a') = 0 := by
            rcases hΦ_int s' a' with h | h <;> simp [h]
          simp [ht]
        rw [hphi, integral_indicator_one hmeas] at h0
        exact ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (measure_ne_top _ _)
      intro k; induction k with
      | zero =>
        intro t s
        exact hind t (t + 0) s (fun u _ _ ↦ if u.2 = false then 0 else 1)
          (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ Or.inr (by simp))
      | succ k ih =>
        intro t s
        refine hind t (t + (k + 1)) s (fun _ _ y ↦ if (y (t + (k + 1))).2 = false then 0 else 1)
          (fun _ ↦ rfl) (fun _ _ y₁ y₂ hy ↦ by rw [hy (t + (k + 1)) (by omega)]) fun s' a' ↦ ?_
        cases a' with
        | true => exact Or.inl (by simp [π])
        | false =>
          refine Or.inr (integral_eq_zero_of_ae ?_)
          have hih : ∀ᵐ y ∂(trajMeasureFromStateAction M π (t + 1) s' false),
              (y (t + 1 + k)).2 = false := ae_iff.2 (ih (t + 1) s')
          filter_upwards [hih] with y hy
          simp [show t + (k + 1) = t + 1 + k by omega, hy]
    have hmeas : MeasurableSet {ω : TrajSpace Bool Bool | (ω i).2 ≠ false} :=
      measurableSet_traj_coord i {u | u.2 ≠ false}
    have hmu0 : trajMeasureFromState M π 0 false {ω | (ω i).2 ≠ false} = 0 := by
      rw [trajMeasureFromState_eq_sum M π 0 false hmeas]
      simpa [π] using hact_zero i 0 false
    filter_upwards [ae_iff.2 hmu0] with ω hω; simp [π, hω]
  have havg (k : ℕ) (s' a' : Bool) : avgReward M k s' a' = if a' then 1 else 0 := by
    rw [avgReward_eq_sum]; cases s' <;> simp [M]
  have hQ (k : ℕ) (s' a' : Bool) : actionValue M π k s' a' = if a' then 1 else 0 := by
    rw [actionValue_eq_avgReward_add hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum π k s' a', havg]; simp [M]
  have hV (k : ℕ) (s' : Bool) : stateValue M π k s' = 0 := by
    rw [stateValue_eq_sum_actionValue hreg.nonnegDiscount hreg.boundedRewards
      hreg.boundedDiscountSum π k s']; simp [π, hQ]
  have hdisc (ω : TrajSpace Bool Bool) (i : ℕ) :
      discountProd M ω 0 (0 + i) = if i = 0 then 1 else 0 := by
    cases i with
    | zero => exact discountProd_of_le M ω le_rfl
    | succ k => rw [Nat.zero_add, discountProd_succ_split M (↑ω) (Nat.succ_pos k)]; simp [M]
  have hLHS : policyAdvantage M π π' 0 false = 1 := by
    rw [policyAdvantage_def, tsum_eq_single 0 fun i hi ↦ by
      cases i with
      | zero => exact absurd rfl hi
      | succ k =>
        have h0 (ω : TrajSpace Bool Bool) : discountProd M ω 0 (0 + (k + 1)) = 0 := by
          rw [hdisc ω (k + 1)]; simp
        simp_rw [h0, zero_mul, integral_zero]]
    have h0 (ω : TrajSpace Bool Bool) : discountProd M ω 0 (0 + 0) = 1 :=
      discountProd_of_le M ω le_rfl
    simp [h0, π', hQ, hV]
  have hRHS :
      (∫ ω, (∑' i : ℕ, discountProd M ω 0 (0 + i) *
        advantage M π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2 *
        ((π' (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal /
          (π (0 + i) (ω (0 + i)).1 (ω (0 + i)).2).toReal))
        ∂(trajMeasureFromState M π 0 false)) = 0 := by
    have hpt (k : ℕ) (s' a' : Bool) :
        advantage M π k s' a' * ((π' k s' a').toReal / (π k s' a').toReal) = 0 := by
      cases a' <;> simp [π, π']
    simp_rw [mul_assoc, hpt, mul_zero, tsum_zero, integral_zero]
  exact ⟨M, π, π', hreg, htrpo, hae_pos, hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

private lemma summable_maxDiscountProd_of_trpo {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hTRPO : HasTRPODiscountBound M) (t : ℕ) :
    Summable (fun i : ℕ ↦ maxDiscountProd M t (t + i)) := by
  rw [hasTRPODiscountBound_iff] at hTRPO
  obtain ⟨_, _, hM⟩ := hTRPO; rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ maxDiscountProd_nonneg hγ t (t + (k + 1)))
    (fun k ↦ ?_) ((summable_nat_add_iff 1).2 (hM t).1)
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith [maxDiscountProd_nonneg hγ t (t + (k + 1))]

/-- Assumption 4.1 implies summability of `((i : ℝ) + 1) * maxDiscountProd M t (t + i)`. -/
theorem HasTRPODiscountBound.summable_succ_mul_maxDiscountProd {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hTRPO : HasTRPODiscountBound M) (t : ℕ) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) * maxDiscountProd M t (t + i)) := by
  rw [hasTRPODiscountBound_iff] at hTRPO
  obtain ⟨M_bd, hM0, hM⟩ := hTRPO
  rw [show (fun i : ℕ ↦ ((i : ℝ) + 1) * maxDiscountProd M t (t + i)) =
      fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i) + maxDiscountProd M t (t + i) from
    funext fun i ↦ by ring]
  exact (hM t).1.add (summable_maxDiscountProd_of_trpo hγ (hasTRPODiscountBound_iff.2
    ⟨M_bd, hM0, hM⟩) t)

/-- Assumption 4.1 implies Assumption 2.3 (`HasVanishingDiscountProd M`). -/
theorem HasTRPODiscountBound.hasVanishingDiscountProd {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hTRPO : HasTRPODiscountBound M) :
    HasVanishingDiscountProd M := by
  intro t; have ht0 := (summable_maxDiscountProd_of_trpo hγ hTRPO t).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht0 ⊢; intro ε hε; obtain ⟨N, hN⟩ := ht0 ε hε
  exact ⟨t + N, fun m hm ↦ by simpa [show t + (m - t) = m by omega] using hN (m - t) (by omega)⟩

/-- Total variation distance $D_{TV}(p \,\|\, q) = \frac{1}{2} \sum_a |p(a) - q(a)|$. -/
noncomputable def pmfTVDist [Fintype A] (p q : PMF A) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : A, |(p a).toReal - (q a).toReal|

/-- Definitional unfolding of `pmfTVDist`. -/
theorem pmfTVDist_def [Fintype A] (p q : PMF A) :
    pmfTVDist p q = (1 / 2 : ℝ) * ∑ a : A, |(p a).toReal - (q a).toReal| := by rfl

/-- Non-negativity of `pmfTVDist`. -/
theorem pmfTVDist_nonneg [Fintype A] (p q : PMF A) : 0 ≤ pmfTVDist p q := by
  rw [pmfTVDist_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Total variation distance of a distribution to itself is `0`. -/
@[simp]
theorem pmfTVDist_self [Fintype A] (p : PMF A) : pmfTVDist p p = 0 := by simp [pmfTVDist_def]

/-- Symmetry of `pmfTVDist`. -/
theorem pmfTVDist_comm [Fintype A] (p q : PMF A) : pmfTVDist p q = pmfTVDist q p := by
  simp only [pmfTVDist_def, abs_sub_comm]

/-- Total variation distance between two PMFs is at most `1`. -/
theorem pmfTVDist_le_one [Fintype A] (p q : PMF A) : pmfTVDist p q ≤ 1 := by
  rw [pmfTVDist_def]
  have hsum : ∑ a : A, |(p a).toReal - (q a).toReal| ≤ 2 :=
    (Finset.sum_le_sum fun a _ ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])).trans_eq
      (by rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one'', sum_pmf_toReal_eq_one'']; norm_num)
  linarith

private lemma sum_min_pmf_toReal [Fintype A] (p q : PMF A) :
    ∑ a : A, min (p a).toReal (q a).toReal = 1 - pmfTVDist p q := by
  have hmin (a : A) : min (p a).toReal (q a).toReal =
      (1 / 2 : ℝ) * ((p a).toReal + (q a).toReal - |(p a).toReal - (q a).toReal|) := by
    cases le_total (p a).toReal (q a).toReal with
    | inl h => rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    | inr h => rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp_rw [hmin, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_pmf_toReal_eq_one'', pmfTVDist_def]; ring

private lemma sum_posPart_pmf_toReal [Fintype A] (p q : PMF A) :
    ∑ a : A, max ((p a).toReal - (q a).toReal) 0 = pmfTVDist p q := by
  have hmax (a : A) : max ((p a).toReal - (q a).toReal) 0 =
      (1 / 2 : ℝ) * (((p a).toReal - (q a).toReal) + |(p a).toReal - (q a).toReal|) := by
    cases le_total ((p a).toReal - (q a).toReal) 0 with
    | inl h => rw [max_eq_right h, abs_of_nonpos h]; ring
    | inr h => rw [max_eq_left h, abs_of_nonneg h]; ring
  simp_rw [hmax, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_pmf_toReal_eq_one'', pmfTVDist_def]; ring

/-- Uniform total variation distance bound $\alpha_t(\pi, \pi') =
\sup_{j \ge t, x \in S} D_{TV}(\pi_j(\cdot \mid x) \,\|\, \pi'_j(\cdot \mid x))$. -/
noncomputable def policyMaxTVDist [Fintype A] (π π' : Policy S A) (t : ℕ) : ℝ :=
  ⨆ (j : {j : ℕ // t ≤ j}) (x : S), pmfTVDist (π j.1 x) (π' j.1 x)

/-- Definitional unfolding of `policyMaxTVDist`. -/
theorem policyMaxTVDist_def [Fintype A] (π π' : Policy S A) (t : ℕ) :
    policyMaxTVDist π π' t =
      ⨆ (j : {j : ℕ // t ≤ j}) (x : S), pmfTVDist (π j.1 x) (π' j.1 x) := by rfl

private lemma bddAbove_policyMaxTVDist_outer [Fintype A] (π π' : Policy S A) (t : ℕ) :
    BddAbove (Set.range fun j : {j : ℕ // t ≤ j} ↦ ⨆ x : S, pmfTVDist (π j.1 x) (π' j.1 x)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩
  cases isEmpty_or_nonempty S; · simp
  · exact ciSup_le fun x ↦ pmfTVDist_le_one _ _

/-- Pointwise domination: for $j \ge t$ and $x \in S$,
$D_{TV}(\pi_j(\cdot \mid x) \,\|\, \pi'_j(\cdot \mid x)) \le \alpha_t(\pi, \pi')$. -/
theorem pmfTVDist_le_policyMaxTVDist [Fintype A]
    (π π' : Policy S A) {t j : ℕ} (hj : t ≤ j) (x : S) :
    pmfTVDist (π j x) (π' j x) ≤ policyMaxTVDist π π' t := by
  rw [policyMaxTVDist_def]
  exact (le_ciSup ⟨1, by rintro _ ⟨y, rfl⟩; exact pmfTVDist_le_one _ _⟩ x).trans
    (le_ciSup (bddAbove_policyMaxTVDist_outer π π' t) ⟨j, hj⟩)

/-- Non-negativity of `policyMaxTVDist`. -/
theorem policyMaxTVDist_nonneg [Fintype A] (π π' : Policy S A) (t : ℕ) :
    0 ≤ policyMaxTVDist π π' t := by
  cases isEmpty_or_nonempty S; · simp [policyMaxTVDist_def]
  · obtain ⟨s⟩ := ‹Nonempty S›
    exact (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_policyMaxTVDist π π' le_rfl s)

/-- `policyMaxTVDist π π t = 0`. -/
@[simp]
theorem policyMaxTVDist_self [Fintype A] (π : Policy S A) (t : ℕ) :
    policyMaxTVDist π π t = 0 := by simp [policyMaxTVDist_def]

/-- Symmetry of `policyMaxTVDist`. -/
theorem policyMaxTVDist_comm [Fintype A] (π π' : Policy S A) (t : ℕ) :
    policyMaxTVDist π π' t = policyMaxTVDist π' π t := by
  simp only [policyMaxTVDist_def, pmfTVDist_comm]

/-- `policyMaxTVDist π π' t ≤ 1`. -/
theorem policyMaxTVDist_le_one [Fintype A] (π π' : Policy S A) (t : ℕ) :
    policyMaxTVDist π π' t ≤ 1 := by
  rw [policyMaxTVDist_def]; refine ciSup_le fun j ↦ ?_
  cases isEmpty_or_nonempty S; · simp
  · exact ciSup_le fun x ↦ pmfTVDist_le_one _ _

/-! #### Maximal Coupling of Finite PMFs (Proof 1 of Theorem 4.4) -/

/-- Joint probability weight for the maximal coupling of two finite PMFs. -/
noncomputable def maximalCouplingWeight [Fintype A] [DecidableEq A]
    (p q : PMF A) (u : A × A) : ℝ :=
  (if u.1 = u.2 then min (p u.1).toReal (q u.1).toReal else 0) +
    if pmfTVDist p q = 0 then 0 else
      max ((p u.1).toReal - (q u.1).toReal) 0 *
        max ((q u.2).toReal - (p u.2).toReal) 0 / pmfTVDist p q

/-- Definitional unfolding of `maximalCouplingWeight`. -/
theorem maximalCouplingWeight_def [Fintype A] [DecidableEq A] (p q : PMF A) :
    maximalCouplingWeight p q = fun u : A × A ↦
      (if u.1 = u.2 then min (p u.1).toReal (q u.1).toReal else 0) +
        if pmfTVDist p q = 0 then 0 else
          max ((p u.1).toReal - (q u.1).toReal) 0 *
            max ((q u.2).toReal - (p u.2).toReal) 0 / pmfTVDist p q := by rfl

/-- Pointwise evaluation of `maximalCouplingWeight`. -/
@[simp, grind =]
theorem maximalCouplingWeight_apply [Fintype A] [DecidableEq A] (p q : PMF A) (u : A × A) :
    maximalCouplingWeight p q u =
      (if u.1 = u.2 then min (p u.1).toReal (q u.1).toReal else 0) +
        if pmfTVDist p q = 0 then 0 else
          max ((p u.1).toReal - (q u.1).toReal) 0 *
            max ((q u.2).toReal - (p u.2).toReal) 0 / pmfTVDist p q := by rfl

private lemma maximalCouplingWeight_nonneg [Fintype A] [DecidableEq A]
    (p q : PMF A) (u : A × A) : 0 ≤ maximalCouplingWeight p q u := by
  rw [maximalCouplingWeight_apply]; refine add_nonneg ?_ ?_
  · split_ifs; · exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  · split_ifs; · exact le_rfl
    · exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (pmfTVDist_nonneg p q)

private lemma maximalCouplingWeight_sum_snd [Fintype A] [DecidableEq A] (p q : PMF A) (a : A) :
    ∑ a' : A, maximalCouplingWeight p q (a, a') = (p a).toReal := by
  simp_rw [maximalCouplingWeight_apply]; rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hd0 : pmfTVDist p q = 0
  · simp only [hd0, ↓reduceIte, Finset.sum_const_zero, add_zero]
    have hd0' := hd0; rw [pmfTVDist_def, mul_eq_zero] at hd0'
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1
      (hd0'.resolve_left (by norm_num)) a (Finset.mem_univ a)
    simp [sub_eq_zero.1 (abs_eq_zero.1 h0)]
  · simp only [hd0, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc,
      sum_posPart_pmf_toReal q p, pmfTVDist_comm q p, div_self hd0, mul_one]
    cases le_total (p a).toReal (q a).toReal with
    | inl h => rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
    | inr h => rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring

private lemma maximalCouplingWeight_sum_fst [Fintype A] [DecidableEq A] (p q : PMF A) (a' : A) :
    ∑ a : A, maximalCouplingWeight p q (a, a') = (q a').toReal := by
  have hsym (a : A) : maximalCouplingWeight p q (a, a') = maximalCouplingWeight q p (a', a) := by
    rw [maximalCouplingWeight_apply, maximalCouplingWeight_apply, pmfTVDist_comm p q]
    by_cases ha : a = a' <;> simp_all [min_comm, mul_comm, eq_comm]
  simp_rw [hsym]; exact maximalCouplingWeight_sum_snd q p a'

/-- Normalization of `maximalCouplingWeight` as nonnegative reals. -/
theorem maximalCouplingWeight_sum_nnreal [Fintype A] [DecidableEq A] (p q : PMF A) :
    ∑ u : A × A, Real.toNNReal (maximalCouplingWeight p q u) = 1 := by
  ext; push_cast
  have hsum : ∑ u : A × A, maximalCouplingWeight p q u = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [maximalCouplingWeight_sum_snd, sum_pmf_toReal_eq_one'']
  exact (Finset.sum_congr rfl fun u _ ↦
    Real.coe_toNNReal _ (maximalCouplingWeight_nonneg p q u)).trans hsum

/-- Maximal coupling of two finite probability mass functions `p, q : PMF A`. -/
noncomputable def maximalCouplingPMF [Fintype A] [DecidableEq A] (p q : PMF A) : PMF (A × A) :=
  PMF.ofFintype (fun u ↦ (Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0∞))
    (by
      have h1 : (∑ u : A × A, (Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0∞)) =
          ((∑ u : A × A, Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0) : ℝ≥0∞) := by
        push_cast; rfl
      rw [h1, maximalCouplingWeight_sum_nnreal]; rfl)

/-- Definitional unfolding of `maximalCouplingPMF`. -/
theorem maximalCouplingPMF_def [Fintype A] [DecidableEq A] (p q : PMF A) :
    maximalCouplingPMF p q =
      PMF.ofFintype (fun u ↦ (Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0∞))
        (by
          have h1 : (∑ u : A × A, (Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0∞)) =
              ((∑ u : A × A, Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0) : ℝ≥0∞) := by
            push_cast; rfl
          rw [h1, maximalCouplingWeight_sum_nnreal]; rfl) := by rfl

/-- Pointwise evaluation of `maximalCouplingPMF`. -/
@[simp, grind =]
theorem maximalCouplingPMF_apply [Fintype A] [DecidableEq A] (p q : PMF A) (u : A × A) :
    maximalCouplingPMF p q u = (Real.toNNReal (maximalCouplingWeight p q u) : ℝ≥0∞) := by
  rw [maximalCouplingPMF_def, PMF.ofFintype_apply]

private lemma maximalCouplingPMF_apply_toReal [Fintype A] [DecidableEq A]
    (p q : PMF A) (u : A × A) :
    (maximalCouplingPMF p q u).toReal = maximalCouplingWeight p q u := by
  rw [maximalCouplingPMF_apply, ENNReal.coe_toReal]
  exact Real.coe_toNNReal _ (maximalCouplingWeight_nonneg p q u)

/-- First marginal of `maximalCouplingPMF p q` equals `p`. -/
theorem maximalCouplingPMF_fst_marginal [Fintype A] [DecidableEq A] (p q : PMF A) (a : A) :
    ∑ a' : A, (maximalCouplingPMF p q (a, a')).toReal = (p a).toReal := by
  simp_rw [maximalCouplingPMF_apply_toReal]; exact maximalCouplingWeight_sum_snd p q a

/-- Second marginal of `maximalCouplingPMF p q` equals `q`. -/
theorem maximalCouplingPMF_snd_marginal [Fintype A] [DecidableEq A] (p q : PMF A) (a' : A) :
    ∑ a : A, (maximalCouplingPMF p q (a, a')).toReal = (q a').toReal := by
  simp_rw [maximalCouplingPMF_apply_toReal]; exact maximalCouplingWeight_sum_fst p q a'

/-- Diagonal (agreement) mass of `maximalCouplingPMF p q` equals `1 - pmfTVDist p q`. -/
theorem maximalCouplingPMF_diag_sum [Fintype A] [DecidableEq A] (p q : PMF A) :
    ∑ a : A, (maximalCouplingPMF p q (a, a)).toReal = 1 - pmfTVDist p q := by
  have hterm (a : A) : (maximalCouplingPMF p q (a, a)).toReal = min (p a).toReal (q a).toReal := by
    rw [maximalCouplingPMF_apply_toReal, maximalCouplingWeight_apply]; simp only [↓reduceIte]
    have h0 : max ((p a).toReal - (q a).toReal) 0 * max ((q a).toReal - (p a).toReal) 0 = 0 := by
      cases le_total (p a).toReal (q a).toReal with
      | inl h => rw [max_eq_right (sub_nonpos.2 h), zero_mul]
      | inr h => rw [max_eq_right (sub_nonpos.2 h), mul_zero]
    split_ifs <;> simp [h0]
  simp_rw [hterm]; exact sum_min_pmf_toReal p q

/-- Off-diagonal (disagreement) mass of `maximalCouplingPMF p q` equals `pmfTVDist p q`. -/
theorem maximalCouplingPMF_offDiag_sum [Fintype A] [DecidableEq A] (p q : PMF A) :
    ∑ u ∈ Finset.univ.filter (fun u : A × A ↦ u.1 ≠ u.2),
      (maximalCouplingPMF p q u).toReal = pmfTVDist p q := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (A × A))
    (fun u : A × A ↦ u.1 ≠ u.2) (fun u ↦ (maximalCouplingPMF p q u).toReal)
  rw [sum_pmf_toReal_eq_one'' (maximalCouplingPMF p q)] at hsplit
  have hdiag : ∑ u ∈ Finset.univ.filter (fun u : A × A ↦ ¬u.1 ≠ u.2),
      (maximalCouplingPMF p q u).toReal = ∑ a : A, (maximalCouplingPMF p q (a, a)).toReal :=
    Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_univ u.1)
      (fun u₁ hu₁ u₂ hu₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu₁ hu₂
        ext <;> simp_all)
      (fun a _ ↦ ⟨(a, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        cases u; simp_all)
  rw [hdiag, maximalCouplingPMF_diag_sum] at hsplit; linarith

/-- Bernoulli-type inequality $1 - (1 - \alpha)^k \le k \alpha$ for $0 \le \alpha \le 1$. -/
theorem one_sub_one_sub_pow_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    1 - (1 - α) ^ k ≤ (k : ℝ) * α := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (1 - α) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.2 hα1) (by linarith)
    calc 1 - (1 - α) ^ (k + 1)
      _ = (1 - (1 - α) ^ k) + α * (1 - α) ^ k := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * α + α * 1 := add_le_add ih (mul_le_mul_of_nonneg_left hpow hα0)
      _ = ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring

private lemma coupling_expected_step_diff_bound [Fintype A]
    (p q : PMF A) (f g : A → ℝ) {B D : ℝ}
    (hf : ∀ a, |f a| ≤ B) (hg : ∀ a, |g a| ≤ B) (hdiag : ∀ a, |f a - g a| ≤ D) :
    |∑ a' : A, (q a').toReal * f a' - ∑ a : A, (p a).toReal * g a| ≤
      pmfTVDist p q * (2 * B) + (1 - pmfTVDist p q) * D := by
  classical
  let c := maximalCouplingPMF p q
  have h1 : ∑ a' : A, (q a').toReal * f a' = ∑ u : A × A, (c u).toReal * f u.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, maximalCouplingPMF_snd_marginal]
  have h2 : ∑ a : A, (p a).toReal * g a = ∑ u : A × A, (c u).toReal * g u.1 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, maximalCouplingPMF_fst_marginal]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (A × A))
    (fun u : A × A ↦ u.1 ≠ u.2) (fun u ↦ (c u).toReal * f u.2 - (c u).toReal * g u.1)
  have hdiag_eq : ∑ u ∈ Finset.univ.filter (fun u : A × A ↦ ¬u.1 ≠ u.2),
      ((c u).toReal * f u.2 - (c u).toReal * g u.1) =
      ∑ a : A, (c (a, a)).toReal * (f a - g a) :=
    Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_univ u.1)
      (fun u₁ hu₁ u₂ hu₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu₁ hu₂
        ext <;> simp_all)
      (fun a _ ↦ ⟨(a, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
        cases u; simp_all [mul_sub])
  rw [← hsplit, hdiag_eq]
  have hoff_bnd : |∑ u ∈ Finset.univ.filter (fun u : A × A ↦ u.1 ≠ u.2),
        ((c u).toReal * f u.2 - (c u).toReal * g u.1)| ≤ pmfTVDist p q * (2 * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun u : A × A ↦ (c u).toReal * (2 * B)) fun u _ ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans ((add_le_add (hf u.2) (hg u.1)).trans_eq (by ring)))
          ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, maximalCouplingPMF_offDiag_sum])
  have hdiag_bnd : |∑ a : A, (c (a, a)).toReal * (f a - g a)| ≤ (1 - pmfTVDist p q) * D :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun a : A ↦ (c (a, a)).toReal * D) fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hdiag a) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, maximalCouplingPMF_diag_sum])
  exact (abs_add_le _ _).trans (add_le_add hoff_bnd hdiag_bnd)

private lemma coupling_traj_state_diff_bound [Finite S] [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t₀ : ℕ) (h : ℕ → S → ℝ) {H_B : ℝ} (hHB : 0 ≤ H_B)
    (hh : ∀ k x, |h k x| ≤ H_B) :
    ∀ (k t : ℕ) (s : S), t₀ ≤ t →
      |(∫ ω, discountProd M ω t (t + k) * h (t + k) (ω (t + k)).1
          ∂(trajMeasureFromState M π' t s)) -
        (∫ ω, discountProd M ω t (t + k) * h (t + k) (ω (t + k)).1
          ∂(trajMeasureFromState M π t s))| ≤
        2 * (1 - (1 - policyMaxTVDist π π' t₀) ^ k) * H_B * maxDiscountProd M t (t + k) := by
  let _ := Fintype.ofFinite S
  let α := policyMaxTVDist π π' t₀
  have hα0 := policyMaxTVDist_nonneg π π' t₀; have hα1 := policyMaxTVDist_le_one π π' t₀
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hdiscount_le (j : ℕ) (x : S) (a : A) (x' : S) : M.discount j x a x' ≤ maxDiscount M j :=
    discount_le_maxDiscount_of_finite M j x a x'
  intro k; induction k with
  | zero =>
    intro t s _
    have h0 (π_pol : Policy S A) : (∫ ω, discountProd M ω t (t + 0) * h (t + 0) (ω (t + 0)).1
        ∂(trajMeasureFromState M π_pol t s)) = h t s := by
      rw [integral_discountProd_zero_trajMeasureFromState M π_pol t s
        (fun u ↦ h (t + 0) u.1) (fun u ↦ hh (t + 0) u.1)]
      simp only [Nat.add_zero, tsum_mul_right, pmf_tsum_toReal_eq_one'', one_mul]
    rw [h0 π', h0 π]; simp
  | succ k ih =>
    intro t s ht; have heq : t + (k + 1) = t + 1 + k := by omega
    let E (π_pol : Policy S A) (x' : S) : ℝ :=
      ∫ y, discountProd M y (t + 1) (t + 1 + k) * h (t + 1 + k) (y (t + 1 + k)).1
        ∂(trajMeasureFromState M π_pol (t + 1) x')
    have hE_bnd (π_pol : Policy S A) (x' : S) :
        |E π_pol x'| ≤ H_B * maxDiscountProd M (t + 1) (t + 1 + k) :=
      abs_integral_le_of_bound' fun y ↦ by
        rw [abs_mul, abs_of_nonneg (discountProd_nonneg hγ y _ _), mul_comm]
        exact mul_le_mul (hh _ _) (discountProd_le_maxDiscountProd_of_finite hγ y _ _)
          (discountProd_nonneg hγ y _ _) hHB
    have hunroll (π_pol : Policy S A) :
        (∫ ω, discountProd M ω t (t + (k + 1)) * h (t + (k + 1)) (ω (t + (k + 1))).1
          ∂(trajMeasureFromState M π_pol t s)) =
        ∑ a : A, (π_pol t s a).toReal *
          ∑ x' : S, (M.transition t s a x').toReal * M.discount t s a x' * E π_pol x' := by
      rw [integral_discountProd_succ_trajMeasureFromState hγ hΓ π_pol
        (fun u ↦ h (t + (k + 1)) u.1) (fun _ ↦ hh _ _) t k s, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [tsum_fintype]; congr 1
      refine Finset.sum_congr rfl fun x' _ ↦ ?_; congr 1; simp only [E, heq]
    rw [hunroll π', hunroll π]
    let Φ (π_pol : Policy S A) (a : A) : ℝ :=
      ∑ x' : S, (M.transition t s a x').toReal * M.discount t s a x' * E π_pol x'
    have hstep_scale (a : A) {C1 C2 : ℝ} (g1 : S → ℝ) (hg1 : ∀ x', |g1 x'| ≤ C1)
        (hC : ∀ x', M.discount t s a x' * C1 ≤ C2) :
        |∑ x' : S, (M.transition t s a x').toReal * M.discount t s a x' * g1 x'| ≤ C2 := by
      simpa only [mul_assoc] using
        pmf_abs_sum_mul_le' (M.transition t s a) (f := fun x' ↦ M.discount t s a x' * g1 x')
          (C := C2) fun x' ↦ by
            rw [abs_mul, abs_of_nonneg (hγ t s a x')]
            exact (mul_le_mul_of_nonneg_left (hg1 x') (hγ t s a x')).trans (hC x')
    have hsplit_m : maxDiscount M t * maxDiscountProd M (t + 1) (t + 1 + k) =
        maxDiscountProd M t (t + (k + 1)) := by
      rw [maxDiscountProd_succ_split M (by omega : t < t + (k + 1)), heq]
    have hΦ_bnd (π_pol : Policy S A) (a : A) :
        |Φ π_pol a| ≤ H_B * maxDiscountProd M t (t + (k + 1)) :=
      hstep_scale a (E π_pol) (hE_bnd π_pol) fun x' ↦
        (mul_le_mul_of_nonneg_right (hdiscount_le t s a x')
          (mul_nonneg hHB (maxDiscountProd_nonneg hγ _ _))).trans_eq (by rw [← hsplit_m]; ring)
    have hΦ_diag (a : A) :
        |Φ π' a - Φ π a| ≤ 2 * (1 - (1 - α) ^ k) * H_B * maxDiscountProd M t (t + (k + 1)) := by
      dsimp only [Φ]; rw [← Finset.sum_sub_distrib]
      rw [show (∑ x' : S, ((M.transition t s a x').toReal * M.discount t s a x' * E π' x' -
            (M.transition t s a x').toReal * M.discount t s a x' * E π x')) =
          ∑ x' : S, (M.transition t s a x').toReal * M.discount t s a x' * (E π' x' - E π x') from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hscale0 : 0 ≤ 2 * (1 - (1 - α) ^ k) * H_B * maxDiscountProd M (t + 1) (t + 1 + k) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sub_nonneg.2 (pow_le_one₀ h1α (by linarith)))) hHB) (maxDiscountProd_nonneg hγ _ _)
      exact hstep_scale a (fun x' ↦ E π' x' - E π x') (fun x' ↦ ih (t + 1) x' (by omega))
        fun x' ↦ (mul_le_mul_of_nonneg_right (hdiscount_le t s a x') hscale0).trans_eq
          (by rw [← hsplit_m]; ring)
    let p_diff := pmfTVDist (π t s) (π' t s)
    have hp_le : p_diff ≤ α := pmfTVDist_le_policyMaxTVDist π π' ht s
    have hcoeff : (1 - p_diff) * (1 - (1 - α) ^ k) + p_diff ≤ 1 - (1 - α) ^ (k + 1) := by
      have hpow0 : 0 ≤ (1 - α) ^ k := pow_nonneg h1α k
      rw [show 1 - (1 - α) ^ (k + 1) = (1 - α) * (1 - (1 - α) ^ k) + α by rw [pow_succ]; ring]
      nlinarith
    have hscale : 0 ≤ 2 * H_B * maxDiscountProd M t (t + (k + 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) hHB) (maxDiscountProd_nonneg hγ t _)
    have hfactor : p_diff * (2 * (H_B * maxDiscountProd M t (t + (k + 1)))) +
        (1 - p_diff) * (2 * (1 - (1 - α) ^ k) * H_B * maxDiscountProd M t (t + (k + 1))) =
        ((1 - p_diff) * (1 - (1 - α) ^ k) + p_diff) *
          (2 * H_B * maxDiscountProd M t (t + (k + 1))) := by ring
    exact (coupling_expected_step_diff_bound (π t s) (π' t s) (Φ π') (Φ π)
      (hΦ_bnd π') (hΦ_bnd π) hΦ_diag).trans <|
      hfactor.le.trans <| (mul_le_mul_of_nonneg_right hcoeff hscale).trans_eq (by ring)

/-- **Theorem 4.4 (`\label{thm:prfm-diff-absbnd}`, Maximal-Coupling Proof 1)**:
$|V^{\pi'}_t(s) - V^\pi_t(s) - D^{\pi, \pi'}_t(s)| \le 4 A_B M_{bd} \alpha_t(\pi, \pi')^2$. -/
theorem abs_performanceDifference_sub_policyAdvantage_le_coupling
    [Finite S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hTRPO : HasTRPODiscountBound M) (π π' : Policy S A)
    {A_B : ℝ} (hAB : 0 ≤ A_B) (hadv : ∀ k s a, |advantage M π k s a| ≤ A_B)
    {M_bd : ℝ} (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) ≤ M_bd)
    (t : ℕ) (s : S) :
    |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| ≤
      4 * A_B * M_bd * (policyMaxTVDist π π' t) ^ 2 := by
  classical
  let α := policyMaxTVDist π π' t
  have hα0 := policyMaxTVDist_nonneg π π' t; have hα1 := policyMaxTVDist_le_one π π' t
  have hM0 : 0 ≤ M_bd :=
    (tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg i) (maxDiscountProd_nonneg hγ t (t + i))).trans
      (hM t).2
  let g : ℕ → S → ℝ := fun k x ↦ if t ≤ k then
    ∑ a' : A, (π' k x a').toReal * advantage M π k x a' -
      ∑ a : A, (π k x a).toReal * advantage M π k x a else 0
  have hg_bnd (k : ℕ) (x : S) : |g k x| ≤ 2 * α * A_B := by
    dsimp only [g]; split_ifs with hk
    · exact ((coupling_expected_step_diff_bound (D := 0) (π k x) (π' k x)
        (advantage M π k x) (advantage M π k x) (hadv k x) (hadv k x) (fun _ ↦ by simp)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pmfTVDist_le_policyMaxTVDist π π' hk x) (by norm_num)) hAB)
    · simp only [abs_zero]; positivity
  have hadv_step (π_pol : Policy S A) (i : ℕ) (x : S) :
      |∑ a' : A, (π_pol (t + i) x a').toReal * advantage M π (t + i) x a'| ≤ A_B :=
    pmf_abs_sum_mul_le' (π_pol (t + i) x) fun a' ↦ hadv (t + i) x a'
  have hseries_diff : stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s =
      ∑' i : ℕ, ((∫ ω, discountProd M ω t (t + i) * g (t + i) (ω (t + i)).1
        ∂(trajMeasureFromState M π' t s)) -
        (∫ ω, discountProd M ω t (t + i) * g (t + i) (ω (t + i)).1
          ∂(trajMeasureFromState M π t s))) := by
    have hs1 := summable_traj_discountProd hγ hΓ π' t s
      (fun i u ↦ advantage M π (t + i) u.1 u.2) hAB (fun _ _ ↦ hadv _ _ _)
    have hs2 := summable_traj_discountProd hγ hΓ π t s
      (fun i u ↦ ∑ a' : A, (π' (t + i) u.1 a').toReal * advantage M π (t + i) u.1 a')
      hAB (fun i _ ↦ hadv_step π' i _)
    rw [performanceDifference_eq_tsum_integral hγ hr hΓ (hTRPO.hasVanishingDiscountProd hγ)
      π π' t s, policyAdvantage_def, ← hs1.tsum_sub hs2]
    refine tsum_congr fun i ↦ ?_
    have hzero_π (π_pol : Policy S A) : (∫ ω, discountProd M ω t (t + i) *
        (∑ a : A, (π (t + i) (ω (t + i)).1 a).toReal * advantage M π (t + i) (ω (t + i)).1 a)
        ∂(trajMeasureFromState M π_pol t s)) = 0 := by
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) *
          (∑ a : A, (π (t + i) (ω (t + i)).1 a).toReal *
            advantage M π (t + i) (ω (t + i)).1 a)) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [sum_action_mul_advantage_eq_zero hγ hr hΓ, mul_zero], integral_zero]
    have hint_g (π_pol : Policy S A) : (∫ ω, discountProd M ω t (t + i) * g (t + i) (ω (t + i)).1
        ∂(trajMeasureFromState M π_pol t s)) =
        (∫ ω, discountProd M ω t (t + i) * (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
          advantage M π (t + i) (ω (t + i)).1 a') ∂(trajMeasureFromState M π_pol t s)) -
        (∫ ω, discountProd M ω t (t + i) * (∑ a : A, (π (t + i) (ω (t + i)).1 a).toReal *
          advantage M π (t + i) (ω (t + i)).1 a) ∂(trajMeasureFromState M π_pol t s)) := by
      rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) * g (t + i) (ω (t + i)).1) =
          fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) *
            (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
              advantage M π (t + i) (ω (t + i)).1 a') - discountProd M ω t (t + i) *
            (∑ a : A, (π (t + i) (ω (t + i)).1 a).toReal *
              advantage M π (t + i) (ω (t + i)).1 a) from funext fun _ ↦ by
          dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right t i)).elim]; ring,
        integral_sub (integrable_traj_discountProd hγ hΓ π_pol t i s _ fun _ ↦ hadv_step π' i _)
          (integrable_traj_discountProd hγ hΓ π_pol t i s _ fun _ ↦ hadv_step π i _)]
    rw [← integral_action_sum_eq_integral_coord hγ hΓ π'
      (fun k u ↦ advantage M π k u.1 u.2) (fun k u ↦ hadv k u.1 u.2) i t s,
      hint_g π', hint_g π, hzero_π π', hzero_π π, sub_zero, sub_zero]
  rw [hseries_diff, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (((hM t).1).mul_left (4 * A_B * α ^ 2)).hasSum fun i ↦ ?_).trans
    ((tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left (hM t).2 (by positivity))).trans_eq
      (by ring))
  rw [Real.norm_eq_abs]
  exact (coupling_traj_state_diff_bound hγ hΓ π π' t g (by positivity) hg_bnd i t s le_rfl).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_sub_one_sub_pow_le hα0 hα1 i) (by norm_num)) (by positivity))
      (maxDiscountProd_nonneg hγ t (t + i))).trans_eq (by ring)

/-! #### Matrix Telescoping Proof (Proof 2 of Theorem 4.4) -/

private lemma mul_le_succ_mul_of_nonneg' {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) (i : ℕ) :
    m * C ≤ C * (((i : ℝ) + 1) * m) := by
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
  nlinarith [mul_nonneg hC hm]

/-- Policy matrix difference sup-norm bound. -/
theorem norm_policyMat_sub_mulVec_le [Fintype S] [Fintype A] [DecidableEq S]
    (π π' : Policy S A) {t i : ℕ} (hi : t ≤ i) (v : S × A → ℝ) :
    ‖(policyMat π' i - policyMat π i).mulVec v‖ ≤ 2 * policyMaxTVDist π π' t * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (policyMaxTVDist_nonneg π π' t)) (norm_nonneg v))).2
    fun s ↦ ?_
  rw [Real.norm_eq_abs, Matrix.sub_mulVec, Pi.sub_apply, policyMat_mulVec_apply,
    policyMat_mulVec_apply, ← Finset.sum_sub_distrib]
  calc |∑ a : A, ((π' i s a).toReal * v (s, a) - (π i s a).toReal * v (s, a))|
    _ ≤ ∑ a : A, |(π i s a).toReal - (π' i s a).toReal| * ‖v‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
        rw [← sub_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v (s, a)) (abs_nonneg _)
    _ = 2 * pmfTVDist (π i s) (π' i s) * ‖v‖ := by rw [← Finset.sum_mul, pmfTVDist_def]; ring
    _ ≤ 2 * policyMaxTVDist π π' t * ‖v‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pmfTVDist_le_policyMaxTVDist π π' hi s) (by norm_num))
      (norm_nonneg v)

/-- Policy-advantage product sup-norm bound. -/
theorem norm_policyMat_mulVec_advantageVec_le [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (π π' : Policy S A)
    {A_B : ℝ} (hAB : 0 ≤ A_B) (hadv : ∀ k s a, |advantage M π k s a| ≤ A_B)
    {t i : ℕ} (hi : t ≤ i) :
    ‖(policyMat π' i).mulVec (advantageVec M π i)‖ ≤ 2 * A_B * policyMaxTVDist π π' t := by
  rw [show (policyMat π' i).mulVec (advantageVec M π i) =
      (policyMat π' i - policyMat π i).mulVec (advantageVec M π i) by
    rw [Matrix.sub_mulVec, policyMat_mulVec_advantageVec hγ hr hΓ π i, sub_zero]]
  exact (norm_policyMat_sub_mulVec_le π π' hi _).trans <|
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hAB).2 fun sa ↦ hadv i sa.1 sa.2)
      (mul_nonneg (by norm_num) (policyMaxTVDist_nonneg π π' t))).trans_eq (by ring)

/-- One-step transition-discount matrix difference bound. -/
theorem norm_stateStepMat_sub_mulVec_le [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (π π' : Policy S A)
    {t i : ℕ} (hi : t ≤ i) (v : S → ℝ) :
    ‖(stateStepMat M π' i - stateStepMat M π i).mulVec v‖ ≤
      2 * policyMaxTVDist π π' t * maxDiscount M i * ‖v‖ := by
  rw [show stateStepMat M π' i - stateStepMat M π i =
      (policyMat π' i - policyMat π i) * stateDiscountMat M i by
    rw [stateStepMat_def, stateStepMat_def, Matrix.sub_mul], ← Matrix.mulVec_mulVec]
  exact (norm_policyMat_sub_mulVec_le π π' hi _).trans <|
    (mul_le_mul_of_nonneg_left (norm_stateDiscountMat_mulVec_le hγ i v)
      (mul_nonneg (by norm_num) (policyMaxTVDist_nonneg π π' t))).trans_eq (by ring)

/-- Inductive $k$-step transition-discount product difference bound. -/
theorem norm_stateStepProd_sub_mulVec_le [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (π π' : Policy S A) :
    ∀ (k t : ℕ) (v : S → ℝ),
      ‖(stateStepProd M π' t (t + k) - stateStepProd M π t (t + k)).mulVec v‖ ≤
        2 * (k : ℝ) * policyMaxTVDist π π' t * maxDiscountProd M t (t + k) * ‖v‖ := by
  intro k; induction k with
  | zero => intro t v; simp
  | succ k ih =>
    intro t v; have heq : t + (k + 1) = t + 1 + k := by omega
    have hsplit_eq : stateStepProd M π' t (t + (k + 1)) - stateStepProd M π t (t + (k + 1)) =
        stateStepMat M π' t *
          (stateStepProd M π' (t + 1) (t + 1 + k) - stateStepProd M π (t + 1) (t + 1 + k)) +
        (stateStepMat M π' t - stateStepMat M π t) * stateStepProd M π (t + 1) (t + 1 + k) := by
      rw [heq, stateStepProd_succ_split M π' (by omega : t < t + 1 + k),
        stateStepProd_succ_split M π (by omega : t < t + 1 + k), Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hα_mono : policyMaxTVDist π π' (t + 1) ≤ policyMaxTVDist π π' t := by
      rw [policyMaxTVDist_def]; refine ciSup_le fun j ↦ ?_
      cases isEmpty_or_nonempty S; · simp [policyMaxTVDist_nonneg π π' t]
      · exact ciSup_le fun x ↦ pmfTVDist_le_policyMaxTVDist π π' (by omega) x
    have hprod_split : maxDiscount M t * maxDiscountProd M (t + 1) (t + 1 + k) =
        maxDiscountProd M t (t + (k + 1)) := by
      rw [heq, maxDiscountProd_succ_split M (by omega : t < t + 1 + k)]
    rw [hsplit_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have ht1 : ‖(stateStepMat M π' t).mulVec
          ((stateStepProd M π' (t + 1) (t + 1 + k) -
            stateStepProd M π (t + 1) (t + 1 + k)).mulVec v)‖ ≤
        2 * (k : ℝ) * policyMaxTVDist π π' t * maxDiscountProd M t (t + (k + 1)) * ‖v‖ :=
      (norm_stateStepMat_mulVec_le hγ π' t _).trans <|
        (mul_le_mul_of_nonneg_left (ih (t + 1) v) (maxDiscount_nonneg hγ t)).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα_mono (by positivity))
          (maxDiscountProd_nonneg hγ (t + 1) (t + 1 + k))) (norm_nonneg v))
          (maxDiscount_nonneg hγ t)).trans_eq (by rw [← hprod_split]; ring)
    have ht2 : ‖(stateStepMat M π' t - stateStepMat M π t).mulVec
          ((stateStepProd M π (t + 1) (t + 1 + k)).mulVec v)‖ ≤
        2 * policyMaxTVDist π π' t * maxDiscountProd M t (t + (k + 1)) * ‖v‖ :=
      (norm_stateStepMat_sub_mulVec_le hγ π π' le_rfl _).trans <|
        (mul_le_mul_of_nonneg_left (norm_stateStepProd_mulVec_le hγ π (t + 1) (t + 1 + k) v)
          (mul_nonneg (mul_nonneg (by norm_num) (policyMaxTVDist_nonneg π π' t))
            (maxDiscount_nonneg hγ t))).trans_eq (by rw [← hprod_split]; ring)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by push_cast; ring))

/-- **Theorem 4.4 (`\label{thm:prfm-diff-absbnd}`, Matrix Proof 2)**:
derives the TRPO policy improvement bound directly from the matrix telescoping series. -/
theorem abs_performanceDifference_sub_policyAdvantage_le_matrix
    [Finite S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hTRPO : HasTRPODiscountBound M) (π π' : Policy S A)
    {A_B : ℝ} (hAB : 0 ≤ A_B) (hadv : ∀ k s a, |advantage M π k s a| ≤ A_B)
    {M_bd : ℝ} (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) ≤ M_bd)
    (t : ℕ) (s : S) :
    |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| ≤
      4 * A_B * M_bd * (policyMaxTVDist π π' t) ^ 2 := by
  classical
  let _ := Fintype.ofFinite S
  let α := policyMaxTVDist π π' t; have hα0 := policyMaxTVDist_nonneg π π' t
  have hsum_bound (π_pol : Policy S A) : Summable (fun i : ℕ ↦
      (stateStepProd M π_pol t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) :=
    Summable.of_norm_bounded
      ((hTRPO.summable_succ_mul_maxDiscountProd hγ t).mul_left (2 * A_B * α)) fun i ↦
      (norm_stateStepProd_mulVec_le hγ π_pol t (t + i) _).trans <|
        (mul_le_mul_of_nonneg_left
          (norm_policyMat_mulVec_advantageVec_le hγ hr hΓ π π' hAB hadv (Nat.le_add_right t i))
          (maxDiscountProd_nonneg hγ t (t + i))).trans
          (mul_le_succ_mul_of_nonneg' (by positivity) (maxDiscountProd_nonneg hγ t (t + i)) i)
  have hdiff_vec : stateValueVec M π' t - stateValueVec M π t - policyAdvantageVec M π π' t =
      ∑' i : ℕ, (stateStepProd M π' t (t + i) - stateStepProd M π t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i))) := by
    rw [performanceDifferenceVec_eq_tsum hγ hr hΓ (hTRPO.hasVanishingDiscountProd hγ) π π' t,
      policyAdvantageVec_eq_tsum hγ hr hΓ π π' t, ← (hsum_bound π').tsum_sub (hsum_bound π)]
    exact tsum_congr fun i ↦ (Matrix.sub_mulVec _ _ _).symm
  have hvec_norm : ‖stateValueVec M π' t - stateValueVec M π t - policyAdvantageVec M π π' t‖ ≤
      4 * A_B * M_bd * α ^ 2 := by
    rw [hdiff_vec]
    refine (tsum_of_norm_bounded (((hM t).1).mul_left (4 * A_B * α ^ 2)).hasSum fun i ↦
      (norm_stateStepProd_sub_mulVec_le hγ π π' i t _).trans <| (mul_le_mul_of_nonneg_left
        (norm_policyMat_mulVec_advantageVec_le hγ hr hΓ π π' hAB hadv (Nat.le_add_right t i))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i)) hα0)
          (maxDiscountProd_nonneg hγ t (t + i)))).trans_eq (by ring)).trans
      ((tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left (hM t).2 (by positivity))).trans_eq
        (by ring))
  have hs_eval : |(stateValueVec M π' t - stateValueVec M π t - policyAdvantageVec M π π' t) s| =
      |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| := by
    simp [Pi.sub_apply]
  rw [← hs_eval, ← Real.norm_eq_abs]; exact (norm_le_pi_norm _ s).trans hvec_norm

/-- **Theorem 4.4 (`\label{thm:prfm-diff-absbnd}`, General Advantage-Bound Form)**:
$|V^{\pi'}_t(s) - V^\pi_t(s) - D^{\pi, \pi'}_t(s)| \le 4 A_B M_{bd} \alpha_t(\pi, \pi')^2$. -/
theorem abs_performanceDifference_sub_policyAdvantage_le_of_advantage_bound
    [Finite S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hTRPO : HasTRPODiscountBound M) (π π' : Policy S A)
    {A_B : ℝ} (hAB : 0 ≤ A_B) (hadv : ∀ k s a, |advantage M π k s a| ≤ A_B)
    {M_bd : ℝ} (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) ≤ M_bd)
    (t : ℕ) (s : S) :
    |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| ≤
      4 * A_B * M_bd * (policyMaxTVDist π π' t) ^ 2 :=
  abs_performanceDifference_sub_policyAdvantage_le_coupling
    hγ hr hΓ hTRPO π π' hAB hadv hM t s

/-- **Theorem 4.4**:
$|V^{\pi'}_t(s) - V^\pi_t(s) - D^{\pi, \pi'}_t(s)| \le (8 \Gamma_B R_B M_{bd})
\alpha_t(\pi, \pi')^2$. -/
theorem abs_performanceDifference_sub_policyAdvantage_le
    [Finite S] [Fintype A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 < R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {M_bd : ℝ} (hM0 : 0 < M_bd)
    (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd)
    (π π' : Policy S A) (t : ℕ) (s : S) :
    |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| ≤
      (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' t) ^ 2 :=
  (abs_performanceDifference_sub_policyAdvantage_le_of_advantage_bound hγ
    ⟨R_B, hR, hr⟩ ⟨Γ_B, hΓ0, fun tr k ↦ ⟨hΓ_sum tr k, hΓ_le tr k⟩⟩
    (hasTRPODiscountBound_iff.2 ⟨M_bd, hM0, hM⟩) π π' (by positivity)
    (abs_advantage_le hγ hR.le hr hΓ_sum hΓ_le π)
    (fun k ↦ ⟨(hM k).1, (hM k).2.le⟩) t s).trans_eq (by ring)

/-- **TRPO Surrogate Policy Improvement**:
$\mathbb{E}_{s_t \sim \rho}[V^{\pi'}_t(s_t) - V^\pi_t(s_t)] \ge
\mathbb{E}_{s_t \sim \rho}[D^{\pi, \pi'}_t(s_t)] -
(8 \Gamma_B R_B M_{bd}) \alpha_t(\pi, \pi')^2$. -/
theorem expected_stateValue_ge_of_surrogate
    [Fintype S] [Fintype A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 < R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {M_bd : ℝ} (hM0 : 0 < M_bd)
    (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd)
    (ρ : PMF S) (π π' : Policy S A) (t : ℕ) :
    (∑ s : S, (ρ s).toReal * policyAdvantage M π π' t s) -
      (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' t) ^ 2 ≤
      (∑ s : S, (ρ s).toReal * stateValue M π' t s) -
        (∑ s : S, (ρ s).toReal * stateValue M π t s) := by
  have hpt (s : S) : policyAdvantage M π π' t s -
      (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' t) ^ 2 ≤
      stateValue M π' t s - stateValue M π t s := by
    linarith [(abs_le.1 (abs_performanceDifference_sub_policyAdvantage_le hγ hR hr hΓ0 hΓ_sum hΓ_le
      hM0 hM π π' t s)).1]
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one'',
    one_mul] using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpt s) (ENNReal.toReal_nonneg (a := ρ s))

/-- Monotonic policy improvement corollary when the TRPO surrogate is non-negative. -/
theorem expected_stateValue_mono_of_surrogate_nonneg
    [Fintype S] [Fintype A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 < R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {M_bd : ℝ} (hM0 : 0 < M_bd)
    (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd)
    (ρ : PMF S) (π π' : Policy S A) (t : ℕ)
    (hsurr : 0 ≤ (∑ s : S, (ρ s).toReal * policyAdvantage M π π' t s) -
      (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' t) ^ 2) :
    ∑ s : S, (ρ s).toReal * stateValue M π t s ≤
      ∑ s : S, (ρ s).toReal * stateValue M π' t s := by
  linarith [expected_stateValue_ge_of_surrogate hγ hR hr hΓ0 hΓ_sum hΓ_le hM0 hM ρ π π' t]

/-- **Theorem 4.4 (`\label{thm:prfm-diff-absbnd}`, Existential Constant Form)**:
under `HasNonnegDiscount`, `HasBoundedRewards`, `HasBoundedDiscountSum`, and Assumption 4.1
(`HasTRPODiscountBound`), there exists $C \ge 0$ such that
$|V^{\pi'}_t(s) - V^\pi_t(s) - D^{\pi, \pi'}_t(s)| \le C \alpha_t(\pi, \pi')^2$. -/
theorem exists_abs_performanceDifference_sub_policyAdvantage_le
    [Finite S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hTRPO : HasTRPODiscountBound M) :
    ∃ C ≥ 0, ∀ (π π' : Policy S A) (t : ℕ) (s : S),
      |stateValue M π' t s - stateValue M π t s - policyAdvantage M π π' t s| ≤
        C * (policyMaxTVDist π π' t) ^ 2 := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  obtain ⟨M_bd, hM0, hM⟩ := hasTRPODiscountBound_iff.1 hTRPO
  exact ⟨8 * Γ_B * R_B * M_bd, by positivity, fun π π' t s ↦
    abs_performanceDifference_sub_policyAdvantage_le hγ hR hr_le hΓ0
      (fun tr k ↦ (hΓ_le tr k).1) (fun tr k ↦ (hΓ_le tr k).2) hM0 hM π π' t s⟩

/-- Monotonic policy improvement when `π'` maximizes the TRPO surrogate. -/
theorem expected_stateValue_mono_of_argmax_surrogate
    [Fintype S] [Fintype A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 < R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {M_bd : ℝ} (hM0 : 0 < M_bd)
    (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd)
    (ρ : PMF S) (π π' : Policy S A) (t : ℕ)
    (hmax : ∀ πbar : Policy S A,
      (∑ s : S, (ρ s).toReal * policyAdvantage M π πbar t s) -
        (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π πbar t) ^ 2 ≤
      (∑ s : S, (ρ s).toReal * policyAdvantage M π π' t s) -
        (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist π π' t) ^ 2) :
    ∑ s : S, (ρ s).toReal * stateValue M π t s ≤
      ∑ s : S, (ρ s).toReal * stateValue M π' t s := by
  have hsurr := hmax π
  simp only [policyAdvantage_self hγ ⟨R_B, hR, hr⟩
    ⟨Γ_B, hΓ0, fun tr k ↦ ⟨hΓ_sum tr k, hΓ_le tr k⟩⟩ π t,
    policyMaxTVDist_self, mul_zero, Finset.sum_const_zero, zero_pow two_ne_zero, sub_zero] at hsurr
  exact expected_stateValue_mono_of_surrogate_nonneg hγ hR hr hΓ0 hΓ_sum hΓ_le hM0 hM ρ π π' t hsurr

/-- Iterative TRPO surrogate maximization produces a non-decreasing sequence of expected
state-values. -/
theorem monotone_expected_stateValue_of_trpo_iter
    [Fintype S] [Fintype A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 < R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    {M_bd : ℝ} (hM0 : 0 < M_bd)
    (hM : ∀ t : ℕ, Summable (fun i : ℕ ↦ (i : ℝ) * maxDiscountProd M t (t + i)) ∧
      ∑' i : ℕ, (i : ℝ) * maxDiscountProd M t (t + i) < M_bd)
    (ρ : PMF S) (t : ℕ) (seq : ℕ → Policy S A)
    (hiter : ∀ k (πbar : Policy S A),
      (∑ s : S, (ρ s).toReal * policyAdvantage M (seq k) πbar t s) -
        (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist (seq k) πbar t) ^ 2 ≤
      (∑ s : S, (ρ s).toReal * policyAdvantage M (seq k) (seq (k + 1)) t s) -
        (8 * Γ_B * R_B * M_bd) * (policyMaxTVDist (seq k) (seq (k + 1)) t) ^ 2) :
    Monotone (fun k ↦ ∑ s : S, (ρ s).toReal * stateValue M (seq k) t s) :=
  monotone_nat_of_le_succ fun k ↦
    expected_stateValue_mono_of_argmax_surrogate hγ hR hr hΓ0 hΓ_sum hΓ_le hM0 hM ρ
      (seq k) (seq (k + 1)) t (hiter k)

end TRPOImprovement

end Papers.arxiv_2511_17598
