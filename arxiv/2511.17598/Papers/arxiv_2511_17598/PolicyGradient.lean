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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2511_17598.PerformanceDiff

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Policy Gradient Theorem for Non-stationary and Varying-discounting MDPs

This module formalizes the Policy Gradient Theorem (Theorem 4.1)
from Section 4 and Appendix `\label{sec:apndx-proofs}` of Zhizuo Chen
and Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision Processes for
Reinforcement Learning* (`arXiv:2511.17598v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Policy derivative matrices and baseline cancellation**: `policyDerivMat`,
   `policyDerivMat_mul_stateLiftMat`, `policyDerivMat_mulVec_advantageVec`,
   `hasDerivAt_policy_eq_zero_of_apply_eq_zero`, `hasFDerivAt_policy_eq_zero_of_apply_eq_zero`,
   `sum_deriv_policy_eq_zero`, `sum_deriv_policy_mul_actionValue_eq`,
   `hasDerivAt_stateValue_bellman`, `hasDerivAt_stateValue_eq_sum_range_add`, and
   `hasDerivAt_stateValueVec_selfiter`.
2. **Scalar and matrix Policy Gradient Theorem (Theorem 4.1)**: `hasDerivAt_stateValue_scalar`,
   `hasDerivAt_stateValue_eq_integral_advantage`, `hasDerivAt_stateValue_eq_integral_actionValue`,
   `hasDerivAt_stateValueVec_tsum`, and `hasDerivAt_stateValue_matrix`, proved under
   `IsRegularNVMDP` alone via Lemma 4.2, the mean value theorem, and dominated convergence (without
   extra higher-order discount-moment, score-ratio bound, connectedness, or state-finiteness
   hypotheses).
3. **Multi-parameter Fréchet derivative and Hilbert-space gradient versions**:
   `hasFDerivAt_stateValue_eq_integral_advantage`,
   `hasFDerivAt_stateValue_eq_integral_actionValue`,
   `hasGradientAt_stateValue_eq_integral_advantage`, and
   `hasGradientAt_stateValue_eq_integral_actionValue`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`, Section 4.1 and Appendix):
  * `\label{vs-grd-iter-ex}`: `hasDerivAt_stateValue_bellman`,
    `hasDerivAt_stateValue_eq_sum_range_add`.
  * `\label{svderiv-selfiter-nvmdp-mat}`: `hasDerivAt_stateValueVec_selfiter`.
  * `\label{svderiv-recurs-nvmdp-mat}`: `hasDerivAt_stateValueVec_tsum`,
    `hasDerivAt_stateValue_matrix`.
  * `\label{thm:pol-grad-nvmdp}`, `\label{pol-grad-nvmdp}`: `hasDerivAt_stateValue_scalar`,
    `hasDerivAt_stateValue_eq_integral_advantage`,
    `hasDerivAt_stateValue_eq_integral_actionValue`,
    `hasFDerivAt_stateValue_eq_integral_advantage`,
    `hasFDerivAt_stateValue_eq_integral_actionValue`,
    `hasGradientAt_stateValue_eq_integral_advantage`,
    `hasGradientAt_stateValue_eq_integral_actionValue`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2511_17598

/-! ### Policy Derivative Matrices, Baseline Cancellation, and Bellman Recursion -/

section PolicyDerivMatrix

variable {S A : Type*}

/-- Derivative matrix $\partial \bm{\Pi}^\pi_t \in \mathbb{R}^{|S| \times |S \times A|}$ with
entry `dπ t s ā` if `s = s̄` and `0` otherwise. -/
def policyDerivMat [DecidableEq S] (dπ : ℕ → S → A → ℝ) (t : ℕ) : Matrix S (S × A) ℝ :=
  fun s sa ↦ if s = sa.1 then dπ t s sa.2 else 0

/-- Definitional unfolding of `policyDerivMat`. -/
theorem policyDerivMat_def [DecidableEq S] (dπ : ℕ → S → A → ℝ) (t : ℕ) :
    policyDerivMat dπ t = fun s sa ↦ if s = sa.1 then dπ t s sa.2 else 0 := by rfl

/-- Entrywise evaluation of `policyDerivMat`. -/
@[simp, grind =]
theorem policyDerivMat_apply [DecidableEq S] (dπ : ℕ → S → A → ℝ) (t : ℕ) (s : S)
    (sa : S × A) :
    policyDerivMat dπ t s sa = if s = sa.1 then dπ t s sa.2 else 0 := by rfl

private lemma policyDerivMat_mulVec_apply [Fintype S] [Fintype A] [DecidableEq S]
    (dπ : ℕ → S → A → ℝ) (t : ℕ) (v : S × A → ℝ) (s : S) :
    ((policyDerivMat dπ t).mulVec v) s = ∑ a : A, dπ t s a * v (s, a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Since each row of `policyDerivMat` sums to zero when $\sum_a \partial \pi_t(a \mid s) = 0$,
$(\partial \bm{\Pi}^\pi_t) \bm{U} = \bm{0}$. -/
theorem policyDerivMat_mul_stateLiftMat [Fintype S] [Fintype A] [DecidableEq S]
    {dπ : ℕ → S → A → ℝ} (t : ℕ) (hsum0 : ∀ s : S, ∑ a : A, dπ t s a = 0) :
    policyDerivMat dπ t * (stateLiftMat : Matrix (S × A) S ℝ) = 0 := by
  ext s s'; rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
  by_cases hss : s = s'
  · subst hss; simp [hsum0]
  · simp [hss]

/-- Replacement of action-values by advantages under `policyDerivMat`:
$(\partial \bm{\Pi}^\pi_t) \bm{A}^\pi_t = (\partial \bm{\Pi}^\pi_t) \bm{Q}^\pi_t$. -/
theorem policyDerivMat_mulVec_advantageVec [Fintype S] [Fintype A] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) {dπ : ℕ → S → A → ℝ} (t : ℕ)
    (hsum0 : ∀ s : S, ∑ a : A, dπ t s a = 0) :
    (policyDerivMat dπ t).mulVec (advantageVec M π t) =
      (policyDerivMat dπ t).mulVec (actionValueVec M π t) := by
  rw [advantageVec_eq_sub_stateLiftMat_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    policyDerivMat_mul_stateLiftMat t hsum0, Matrix.zero_mulVec, sub_zero]

/-- If $\theta \mapsto \pi_\theta(a \mid s)$ is differentiable at $\theta_0$ and vanishes at
$\theta_0$, its derivative at $\theta_0$ vanishes by Fermat's local minimum theorem. -/
theorem hasDerivAt_policy_eq_zero_of_apply_eq_zero {π : ℝ → Policy S A} {dπ : ℝ} {θ₀ : ℝ}
    {i : ℕ} {s : S} {a : A}
    (hderiv : HasDerivAt (fun θ ↦ (π θ i s a).toReal) dπ θ₀)
    (hzero : (π θ₀ i s a).toReal = 0) : dπ = 0 :=
  IsLocalMin.hasDerivAt_eq_zero
    (Filter.Eventually.of_forall fun _ ↦ hzero.trans_le ENNReal.toReal_nonneg) hderiv

/-- If $\theta \mapsto \pi_\theta(a \mid s)$ has Fréchet derivative `dπ` at $\theta_0$ and
vanishes at $\theta_0$, then `dπ = 0` by Fermat's local minimum theorem. -/
theorem hasFDerivAt_policy_eq_zero_of_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {π : E → Policy S A} {dπ : E →L[ℝ] ℝ} {θ₀ : E}
    {i : ℕ} {s : S} {a : A}
    (hderiv : HasFDerivAt (fun θ ↦ (π θ i s a).toReal) dπ θ₀)
    (hzero : (π θ₀ i s a).toReal = 0) : dπ = 0 :=
  IsLocalMin.hasFDerivAt_eq_zero
    (Filter.Eventually.of_forall fun _ ↦ hzero.trans_le ENNReal.toReal_nonneg) hderiv

/-- Differentiating $\sum_a \pi_\theta(a \mid s) = 1$ yields
$\sum_a \partial \pi_t(a \mid s) = 0$. -/
theorem sum_deriv_policy_eq_zero [Fintype A] {π : ℝ → Policy S A} {dπ : ℕ → S → A → ℝ}
    {θ₀ : ℝ} (hderiv : ∀ i s a, HasDerivAt (fun θ ↦ (π θ i s a).toReal) (dπ i s a) θ₀)
    (i : ℕ) (s : S) : ∑ a : A, dπ i s a = 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hderiv i s a
  rw [show (fun θ ↦ ∑ a : A, (π θ i s a).toReal) = fun _ ↦ (1 : ℝ) from
    funext fun θ ↦ sum_pmf_toReal_eq_one'' (π θ i s)] at hsum
  exact hsum.unique (hasDerivAt_const θ₀ (1 : ℝ))

private lemma sum_fderiv_policy_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype A] {π : E → Policy S A} {dπ : ℕ → S → A → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hderiv : ∀ i s a, HasFDerivAt (fun θ ↦ (π θ i s a).toReal) (dπ i s a) θ₀)
    (i : ℕ) (s : S) : ∑ a : A, dπ i s a = 0 := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hderiv i s a
  rw [show (fun θ ↦ ∑ a : A, (π θ i s a).toReal) = fun _ ↦ (1 : ℝ) from
    funext fun θ ↦ sum_pmf_toReal_eq_one'' (π θ i s)] at hsum
  exact hsum.unique (hasFDerivAt_const (1 : ℝ) θ₀)

/-- Scalar baseline cancellation:
$\sum_a (\partial \pi_i(a \mid s)) Q^\pi_i(s, a) =
\sum_a (\partial \pi_i(a \mid s)) A^\pi_i(s, a)$. -/
theorem sum_deriv_policy_mul_actionValue_eq [Fintype A] (M : NVMDP S A) (π₀ : Policy S A)
    {dπ : ℕ → S → A → ℝ} (hsum0 : ∀ i s, ∑ a : A, dπ i s a = 0) (i : ℕ) (s : S) :
    ∑ a : A, dπ i s a * actionValue M π₀ i s a =
      ∑ a : A, dπ i s a * advantage M π₀ i s a := by
  have hV : ∑ a : A, dπ i s a * stateValue M π₀ i s = 0 := by
    rw [← Finset.sum_mul, hsum0 i s, zero_mul]
  calc ∑ a : A, dπ i s a * actionValue M π₀ i s a
    _ = (∑ a : A, dπ i s a * actionValue M π₀ i s a) -
          ∑ a : A, dπ i s a * stateValue M π₀ i s := by rw [hV, sub_zero]
    _ = ∑ a : A, dπ i s a * advantage M π₀ i s a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [advantage_apply]; ring

/-- One-step Bellman derivative recursion in scalar form. -/
theorem hasDerivAt_stateValue_bellman [Fintype S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    {π : ℝ → Policy S A} {dπ : ℕ → S → A → ℝ} {dV : ℕ → S → ℝ} {θ₀ : ℝ}
    (hπ : ∀ i s a, HasDerivAt (fun θ ↦ (π θ i s a).toReal) (dπ i s a) θ₀)
    (hV : ∀ i s, HasDerivAt (fun θ ↦ stateValue M (π θ) i s) (dV i s) θ₀)
    (t : ℕ) (s : S) :
    dV t s =
      (∑ a : A, dπ t s a * advantage M (π θ₀) t s a) +
      ∑ a : A, (π θ₀ t s a).toReal *
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * dV (t + 1) s' := by
  have hQ (a : A) : HasDerivAt (fun θ ↦ actionValue M (π θ) t s a)
      (∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * dV (t + 1) s') θ₀ := by
    rw [show (fun θ ↦ actionValue M (π θ) t s a) = fun θ ↦ avgReward M t s a +
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
          stateValue M (π θ) (t + 1) s' from
      funext fun θ ↦ actionValue_eq_avgReward_add_sum hγ hr hΓ (π θ) t s a]
    exact (HasDerivAt.fun_sum fun s' _ ↦
      (hV (t + 1) s').const_mul ((M.transition t s a s').toReal * M.discount t s a s')).const_add _
  have hV_prod : HasDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∑ a : A, (dπ t s a * actionValue M (π θ₀) t s a +
        (π θ₀ t s a).toReal *
          ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * dV (t + 1) s')) θ₀ := by
    rw [show (fun θ ↦ stateValue M (π θ) t s) =
        fun θ ↦ ∑ a : A, (π θ t s a).toReal * actionValue M (π θ) t s a from
      funext fun θ ↦ stateValue_eq_sum_actionValue hγ hr hΓ (π θ) t s]
    exact HasDerivAt.fun_sum fun a _ ↦ (hπ t s a).mul (hQ a)
  rw [(hV t s).unique hV_prod, Finset.sum_add_distrib,
    sum_deriv_policy_mul_actionValue_eq M (π θ₀) (sum_deriv_policy_eq_zero hπ) t s]

/-- Finite-horizon $m$-step unrolling of the scalar policy gradient. -/
theorem hasDerivAt_stateValue_eq_sum_range_add [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M)
    {π : ℝ → Policy S A} {dπ : ℕ → S → A → ℝ} {dV : ℕ → S → ℝ} {θ₀ : ℝ}
    (hπ : ∀ i s a, HasDerivAt (fun θ ↦ (π θ i s a).toReal) (dπ i s a) θ₀)
    (hV : ∀ i s, HasDerivAt (fun θ ↦ stateValue M (π θ) i s) (dV i s) θ₀)
    (t m : ℕ) (s : S) :
    dV t s =
      (∑ i ∈ Finset.range m,
        ∫ ω, discountProd M ω t (t + i) *
          (∑ a : A, dπ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
          ∂(trajMeasureFromState M (π θ₀) t s)) +
      ((stateStepProd M (π θ₀) t (t + m)).mulVec (dV (t + m))) s := by
  induction m generalizing t s with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', add_comm (∑ _ ∈ Finset.range m, _), add_assoc,
      hasDerivAt_stateValue_bellman hγ hr hΓ hπ hV t s]
    congr 1
    · have h0 := integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ (π θ₀)
        (fun u : S × A ↦ ∑ a : A, dπ t u.1 a * advantage M (π θ₀) t u.1 a) 0 t s
      simp only [Nat.add_zero, stateStepProd_self, Matrix.one_mulVec, policyMat_mulVec_apply,
        ← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul] at h0
      simp only [Nat.add_zero]; exact h0.symm
    · let g_step (i : ℕ) : S × A → ℝ := fun u ↦
        ∑ a : A, dπ (t + 1 + i) u.1 a * advantage M (π θ₀) (t + 1 + i) u.1 a
      have hdV1 : dV (t + 1) =
          (∑ i ∈ Finset.range m,
            (stateStepProd M (π θ₀) (t + 1) (t + 1 + i)).mulVec
              ((policyMat (π θ₀) (t + 1 + i)).mulVec (g_step i))) +
          (stateStepProd M (π θ₀) (t + 1) (t + 1 + m)).mulVec (dV (t + 1 + m)) :=
        funext fun s' ↦ by
          rw [ih (t + 1) s', Pi.add_apply, Finset.sum_apply]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦
            integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ (π θ₀) (g_step i) i (t + 1) s'
      rw [← stateStepMat_mulVec_apply M (π θ₀) t _ s, hdV1, Matrix.mulVec_add, Pi.add_apply,
        Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec_mulVec,
        ← stateStepProd_succ_split M (π θ₀) (by omega : t < t + 1 + m),
        show t + 1 + m = t + (m + 1) by omega]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : t + (i + 1) = t + 1 + i := by omega
      rw [Matrix.mulVec_mulVec,
        ← stateStepProd_succ_split M (π θ₀) (by omega : t < t + 1 + i), ← heq,
        ← integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ (π θ₀) (g_step i) (i + 1) t s]
      simp only [g_step, ← heq]

/-- One-step matrix Bellman derivative recursion. -/
theorem hasDerivAt_stateValueVec_selfiter [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M)
    {π : ℝ → Policy S A} {dπ : ℕ → S → A → ℝ} {dV : ℕ → S → ℝ} {θ₀ : ℝ}
    (hπ : ∀ i s a, HasDerivAt (fun θ ↦ (π θ i s a).toReal) (dπ i s a) θ₀)
    (hV : ∀ i, HasDerivAt (fun θ ↦ stateValueVec M (π θ) i) (dV i) θ₀) (t : ℕ) :
    dV t =
      (policyDerivMat dπ t).mulVec (advantageVec M (π θ₀) t) +
      (stateStepMat M (π θ₀) t).mulVec (dV (t + 1)) := by
  ext s
  rw [hasDerivAt_stateValue_bellman hγ hr hΓ hπ (fun i x ↦ (hasDerivAt_pi.1 (hV i)) x) t s,
    Pi.add_apply, policyDerivMat_mulVec_apply, stateStepMat_mulVec_apply]; rfl

end PolicyDerivMatrix

/-! ### Policy Gradient Theorem: Scalar, Matrix, Fréchet, and Gradient Forms -/

section PolicyGradientTheorem

variable {S A : Type*}

private lemma discount_le_of_boundedDiscountSum' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) {Γ_B : ℝ}
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (j : ℕ) (s : S) (a : A) (s' : S) : M.discount j s a s' ≤ Γ_B := by
  let traj : ℕ → S × A := fun n ↦ if n ≤ j then (s, a) else (s', a)
  have h1 := (hΓ_sum traj j).sum_le_tsum (Finset.range 2)
    (fun m _ ↦ discountProd_nonneg hγ traj j (j + m))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have h1' : discountProd M traj j (j + 1) = M.discount j s a s' := by
    rw [discountProd_succ_left]; simp [traj]
  simp only [Nat.add_zero, discountProd_of_le M traj le_rfl, h1'] at h1
  linarith [h1.trans (hΓ_le traj j)]

private lemma abs_sum_deriv_mul_le [Fintype A] {dπ : ℕ → S → A → ℝ} {D_B B : ℝ}
    (hD : 0 ≤ D_B) (hd : ∀ k s a, |dπ k s a| ≤ D_B)
    {f : ℕ → S → A → ℝ} (hf : ∀ k s a, |f k s a| ≤ B)
    (k : ℕ) (s : S) :
    |∑ a : A, dπ k s a * f k s a| ≤ (Fintype.card A : ℝ) * D_B * B := by
  calc |∑ a : A, dπ k s a * f k s a|
    _ ≤ ∑ a : A, |dπ k s a * f k s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, D_B * B := Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hd k s a) (hf k s a) (abs_nonneg _) hD
    _ = (Fintype.card A : ℝ) * D_B * B := by simp [mul_assoc]

private lemma integral_discountProd_policyDeriv_advantage_eq [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π₀ : Policy S A) (dπ : ℕ → S → A → ℝ) (t i : ℕ) (s : S) :
    (∫ ω, discountProd M ω t (t + i) *
      (∑ a : A, dπ (t + i) (ω (t + i)).1 a * advantage M π₀ (t + i) (ω (t + i)).1 a)
      ∂(trajMeasureFromState M π₀ t s)) =
    ((stateStepProd M π₀ t (t + i)).mulVec
      ((policyDerivMat dπ (t + i)).mulVec (advantageVec M π₀ (t + i)))) s := by
  let f_i : S × A → ℝ := fun u ↦ ∑ a : A, dπ (t + i) u.1 a * advantage M π₀ (t + i) u.1 a
  change (∫ ω, discountProd M ω t (t + i) * f_i (ω (t + i))
    ∂(trajMeasureFromState M π₀ t s)) = _
  rw [integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ π₀ f_i i t s]
  refine congrArg (fun v ↦ ((stateStepProd M π₀ t (t + i)).mulVec v) s) (funext fun x ↦ ?_)
  simp only [policyMat_mulVec_apply, policyDerivMat_mulVec_apply, f_i, ← Finset.sum_mul,
    sum_pmf_toReal_eq_one'', one_mul, advantageVec_apply]

private lemma stateValue_sub_eq_tsum_integral_ball [Fintype A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) {R_B : ℝ} (hR : 0 < R_B)
    (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {Γ_B : ℝ} (hΓ0 : 0 < Γ_B)
    (hΓ_sum : ∀ (traj : ℕ → S × A) (t : ℕ), Summable (fun i : ℕ ↦ discountProd M traj t (t + i)))
    (hΓ_le : ∀ (traj : ℕ → S × A) (t : ℕ), ∑' i : ℕ, discountProd M traj t (t + i) ≤ Γ_B)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {dπ : E → ℕ → S → A → (E →L[ℝ] ℝ)} {U : Set E} {θ₀ : E}
    (hπ : ∀ θ ∈ U, ∀ i s a, HasFDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖dπ θ i s a‖ ≤ D_B)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball θ₀ δ ⊆ U)
    {θ : E} (hθ : θ ∈ Metric.ball θ₀ δ) :
    (∀ k x a, |(π θ k x a).toReal - (π θ₀ k x a).toReal| ≤ D_B * ‖θ - θ₀‖) ∧
    (∀ k x, stateValue M (π θ) k x - stateValue M (π θ₀) k x =
      ∑' i : ℕ, ∫ ω, discountProd M ω k (k + i) *
        (∑ a : A, ((π θ (k + i) (ω (k + i)).1 a).toReal -
          (π θ₀ (k + i) (ω (k + i)).1 a).toReal) *
          advantage M (π θ) (k + i) (ω (k + i)).1 a)
        ∂(trajMeasureFromState M (π θ₀) k x)) ∧
    (∀ k x, |stateValue M (π θ) k x - stateValue M (π θ₀) k x| ≤
      Γ_B * ((Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)) * ‖θ - θ₀‖) ∧
    (∀ k x a, |advantage M (π θ) k x a - advantage M (π θ₀) k x a| ≤
      (Γ_B + 1) * (Γ_B * ((Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B))) * ‖θ - θ₀‖) := by
  have hr' : HasBoundedRewards M := ⟨R_B, hR, hr⟩
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, fun tr k ↦ ⟨hΓ_sum tr k, hΓ_le tr k⟩⟩
  have hπ_lip (k : ℕ) (x : S) (a : A) :
      |(π θ k x a).toReal - (π θ₀ k x a).toReal| ≤ D_B * ‖θ - θ₀‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_ball θ₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hπ z (hball hz) k x a).hasFDerivWithinAt)
        (fun z hz ↦ hd z (hball hz) k x a) (Metric.mem_ball_self hδ) hθ
  have hadv_bnd (π' : Policy S A) := abs_advantage_le hγ hR.le hr hΓ_sum hΓ_le π'
  have hdiff_eq (k : ℕ) (x : S) :
      stateValue M (π θ) k x - stateValue M (π θ₀) k x =
        ∑' i : ℕ, ∫ ω, discountProd M ω k (k + i) *
          (∑ a : A, ((π θ (k + i) (ω (k + i)).1 a).toReal -
            (π θ₀ (k + i) (ω (k + i)).1 a).toReal) *
            advantage M (π θ) (k + i) (ω (k + i)).1 a)
          ∂(trajMeasureFromState M (π θ₀) k x) := by
    have hpd := performanceDifference_eq_tsum_integral hγ hr' hΓ' hvan (π θ) (π θ₀) k x
    have hneg := congrArg Neg.neg hpd
    rw [neg_sub, ← tsum_neg] at hneg
    refine hneg.trans (tsum_congr fun i ↦ ?_)
    rw [← integral_action_sum_eq_integral_coord hγ hΓ' (π θ₀)
      (fun m u ↦ advantage M (π θ) m u.1 u.2) (fun m u ↦ hadv_bnd (π θ) m u.1 u.2) i k x,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 := sum_action_mul_advantage_eq_zero hγ hr' hΓ' (π θ) (k + i) (ω (k + i)).1
    calc -(discountProd M ω k (k + i) *
          ∑ a : A, (π θ₀ (k + i) (ω (k + i)).1 a).toReal *
            advantage M (π θ) (k + i) (ω (k + i)).1 a)
      _ = discountProd M ω k (k + i) *
            (∑ a : A, (π θ (k + i) (ω (k + i)).1 a).toReal *
              advantage M (π θ) (k + i) (ω (k + i)).1 a) -
          discountProd M ω k (k + i) *
            (∑ a : A, (π θ₀ (k + i) (ω (k + i)).1 a).toReal *
              advantage M (π θ) (k + i) (ω (k + i)).1 a) := by rw [h0, mul_zero, zero_sub]
      _ = discountProd M ω k (k + i) *
            ∑ a : A, ((π θ (k + i) (ω (k + i)).1 a).toReal -
              (π θ₀ (k + i) (ω (k + i)).1 a).toReal) *
              advantage M (π θ) (k + i) (ω (k + i)).1 a := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
  let C0 : ℝ := (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  have hsum_lip (m : ℕ) (y : S) :
      |∑ a : A, ((π θ m y a).toReal - (π θ₀ m y a).toReal) * advantage M (π θ) m y a| ≤
        C0 * ‖θ - θ₀‖ := by
    calc |∑ a : A, ((π θ m y a).toReal - (π θ₀ m y a).toReal) * advantage M (π θ) m y a|
      _ ≤ ∑ a : A, |((π θ m y a).toReal - (π θ₀ m y a).toReal) *
            advantage M (π θ) m y a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : A, (D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hπ_lip m y a) (hadv_bnd (π θ) m y a) (abs_nonneg _)
          (mul_nonneg hD (norm_nonneg _))
      _ = C0 * ‖θ - θ₀‖ := by simp [C0]; ring
  have hV_lip (k : ℕ) (x : S) :
      |stateValue M (π θ) k x - stateValue M (π θ₀) k x| ≤ Γ_B * C0 * ‖θ - θ₀‖ := by
    rw [hdiff_eq k x, ← Real.norm_eq_abs]
    have hmaj := summable_traj_discountProd hγ hΓ' (π θ₀) k x
      (fun _ _ ↦ C0 * ‖θ - θ₀‖) (mul_nonneg hC0 (norm_nonneg _))
      fun _ _ ↦ (abs_of_nonneg (mul_nonneg hC0 (norm_nonneg _))).le
    refine (tsum_of_norm_bounded hmaj.hasSum fun i ↦ ?_).trans ?_
    · refine (norm_integral_le_integral_norm _).trans <| integral_mono
        (integrable_traj_discountProd hγ hΓ' (π θ₀) k i x _ fun _ ↦ hsum_lip (k + i) _).norm
        (integrable_traj_discountProd hγ hΓ' (π θ₀) k i x _
          fun _ ↦ (abs_of_nonneg (mul_nonneg hC0 (norm_nonneg _))).le)
        fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω k (k + i))]
      exact mul_le_mul_of_nonneg_left (hsum_lip (k + i) _) (discountProd_nonneg hγ ω k (k + i))
    · rw [← integral_tsum_traj_discountProd hγ hΓ' (π θ₀) k x
        (fun _ _ ↦ C0 * ‖θ - θ₀‖) (mul_nonneg hC0 (norm_nonneg _))
        fun _ _ ↦ (abs_of_nonneg (mul_nonneg hC0 (norm_nonneg _))).le]
      refine (le_abs_self _).trans <| abs_integral_le_of_bound' fun ω ↦ ?_
      rw [abs_of_nonneg (tsum_nonneg fun i ↦
        mul_nonneg (discountProd_nonneg hγ ω k (k + i)) (mul_nonneg hC0 (norm_nonneg _))),
        tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (hΓ_le ω k) (mul_nonneg hC0 (norm_nonneg _))).trans_eq
        (by ring)
  have hA_lip (k : ℕ) (x : S) (a : A) :
      |advantage M (π θ) k x a - advantage M (π θ₀) k x a| ≤
        (Γ_B + 1) * (Γ_B * C0) * ‖θ - θ₀‖ := by
    have hQ_lip :
        |actionValue M (π θ) k x a - actionValue M (π θ₀) k x a| ≤
          Γ_B * (Γ_B * C0) * ‖θ - θ₀‖ := by
      rw [actionValue_eq_avgReward_add hγ hr' hΓ' (π θ) k x a,
        actionValue_eq_avgReward_add hγ hr' hΓ' (π θ₀) k x a, add_sub_add_left_eq_sub]
      have hsum (π_pol : Policy S A) :
          Summable (fun x' : S ↦ (M.transition k x a x').toReal * M.discount k x a x' *
            stateValue M π_pol (k + 1) x') := by
        refine Summable.of_norm_bounded
          ((ENNReal.summable_toReal (M.transition k x a).tsum_coe_ne_top).mul_right
          (Γ_B * (Γ_B * R_B))) fun x' ↦ ?_
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg (hγ k x a x')]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (discount_le_of_boundedDiscountSum' hγ hΓ_sum hΓ_le k x a x')
            (abs_stateValue_le hγ hR.le hr hΓ_sum hΓ_le π_pol (k + 1) x')
            (abs_nonneg _) hΓ0.le)
          ENNReal.toReal_nonneg
      rw [← (hsum (π θ)).tsum_sub (hsum (π θ₀))]
      have hsub_eq : (fun x' : S ↦
          (M.transition k x a x').toReal * M.discount k x a x' * stateValue M (π θ) (k + 1) x' -
          (M.transition k x a x').toReal * M.discount k x a x' * stateValue M (π θ₀) (k + 1) x') =
          fun x' ↦ (M.transition k x a x').toReal * (M.discount k x a x' *
            (stateValue M (π θ) (k + 1) x' - stateValue M (π θ₀) (k + 1) x')) :=
        funext fun _ ↦ by ring
      rw [hsub_eq, ← Real.norm_eq_abs]
      have hmaj := (ENNReal.summable_toReal (M.transition k x a).tsum_coe_ne_top).mul_right
        (Γ_B * (Γ_B * C0 * ‖θ - θ₀‖))
      refine (tsum_of_norm_bounded hmaj.hasSum fun x' ↦ ?_).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg (hγ k x a x')]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (discount_le_of_boundedDiscountSum' hγ hΓ_sum hΓ_le k x a x')
            (hV_lip (k + 1) x') (abs_nonneg _) hΓ0.le)
          ENNReal.toReal_nonneg
      · rw [tsum_mul_right, pmf_tsum_toReal_eq_one'', one_mul]
        exact le_of_eq (by ring)
    rw [advantage_apply, advantage_apply, show (actionValue M (π θ) k x a -
        stateValue M (π θ) k x) - (actionValue M (π θ₀) k x a - stateValue M (π θ₀) k x) =
        (actionValue M (π θ) k x a - actionValue M (π θ₀) k x a) -
          (stateValue M (π θ) k x - stateValue M (π θ₀) k x) by ring]
    exact (abs_sub _ _).trans ((add_le_add hQ_lip (hV_lip k x)).trans_eq (by ring))
  exact ⟨hπ_lip, hdiff_eq, hV_lip, hA_lip⟩

private lemma hasFDerivAt_stateValue_scalar_aux [Fintype A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {dπ : E → ℕ → S → A → (E →L[ℝ] ℝ)} {U : Set E} {θ₀ : E}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasFDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖dπ θ i s a‖ ≤ D_B)
    (t : ℕ) (s : S) :
    HasFDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) •
        ∑ a : A, advantage M (π θ₀) (t + i) (ω (t + i)).1 a •
          dπ θ₀ (t + i) (ω (t + i)).1 a) ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ_sum : ∀ tr k, Summable (fun i ↦ discountProd M tr k (k + i)) :=
    fun tr k ↦ (hΓ_le_pair tr k).1
  have hΓ_le : ∀ tr k, ∑' i, discountProd M tr k (k + i) ≤ Γ_B :=
    fun tr k ↦ (hΓ_le_pair tr k).2
  have hr' : HasBoundedRewards M := ⟨R_B, hR, hr_le⟩
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le hΓ_sum hΓ_le (π θ₀)
  let μ := trajMeasureFromState M (π θ₀) t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M (π θ₀) t s
  let G : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    ∑ a : A, advantage M (π θ₀) k u.1 a • dπ θ₀ k u.1 a
  let C0 : ℝ := (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  have hG_norm (k : ℕ) (u : S × A) : ‖G k u‖ ≤ C0 := by
    dsimp only [G]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : A, ‖advantage M (π θ₀) k u.1 a • dπ θ₀ k u.1 a‖
      _ ≤ ∑ _a : A, (2 * Γ_B * R_B) * D_B := Finset.sum_le_sum fun a _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hadv_bnd k u.1 a) (hd θ₀ hθ₀ k u.1 a) (norm_nonneg _) (by positivity)
      _ = C0 := by simp [C0]; ring
  have hG_w (k : ℕ) (x : S) : ∑ a : A, (π θ₀ (t + k) x a).toReal * ‖G (t + k) (x, a)‖ ≤ C0 :=
    (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hG_norm (t + k) (x, a))
      ENNReal.toReal_nonneg).trans (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul])
  obtain ⟨h_ae_sum, h_int⟩ :=
    integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s G hC0 hG_w
  let L : E →L[ℝ] ℝ := ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) ∂μ
  have hL_eval (v : E) :
      L v = ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a v * advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
        ∂μ := by
    have happ : L v = ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) v ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm h_int).symm
    rw [happ]
    have hae_v : (fun ω : TrajSpace S A ↦
        (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) v) =ᵐ[μ]
        fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
          (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a v *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a) := by
      filter_upwards [h_ae_sum] with ω hω
      change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
      rw [(ContinuousLinearMap.apply ℝ ℝ v).map_tsum hω]
      refine tsum_congr fun i ↦ ?_
      change (discountProd M ω t (t + i) • G (t + i) (ω (t + i))) v = _
      simp only [G, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [integral_congr_ae hae_v]
    refine integral_tsum_traj_discountProd hγ hΓ' (π θ₀) t s
      (fun i u ↦ ∑ a : A, dπ θ₀ (t + i) u.1 a v * advantage M (π θ₀) (t + i) u.1 a)
      (mul_nonneg hC0 (norm_nonneg v)) fun i u ↦ ?_
    calc |∑ a : A, dπ θ₀ (t + i) u.1 a v * advantage M (π θ₀) (t + i) u.1 a|
      _ ≤ ∑ a : A, |dπ θ₀ (t + i) u.1 a v * advantage M (π θ₀) (t + i) u.1 a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : A, (D_B * ‖v‖) * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((dπ θ₀ (t + i) u.1 a).le_opNorm v |>.trans
          (mul_le_mul_of_nonneg_right (hd θ₀ hθ₀ (t + i) u.1 a) (norm_nonneg v)))
          (hadv_bnd (t + i) u.1 a) (abs_nonneg _) (mul_nonneg hD (norm_nonneg v))
      _ = C0 * ‖v‖ := by simp [C0]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open θ₀ hθ₀
  let gR : ℕ → E → S × A → ℝ := fun i θ u ↦
    ‖θ - θ₀‖⁻¹ * ∑ a : A, (((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) *
      advantage M (π θ) (t + i) u.1 a -
      dπ θ₀ (t + i) u.1 a (θ - θ₀) * advantage M (π θ₀) (t + i) u.1 a)
  let R : ℕ → E → TrajSpace S A → ℝ := fun i θ ω ↦
    discountProd M ω t (t + i) * gR i θ (ω (t + i))
  let M_const : ℝ := (Fintype.card A : ℝ) * (4 * D_B * (2 * Γ_B * R_B))
  have hM_const : 0 ≤ M_const := by positivity
  have hgR_sum_le {θ : E} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (u : S × A) :
      |∑ a : A, (((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) *
        advantage M (π θ) (t + i) u.1 a -
        dπ θ₀ (t + i) u.1 a (θ - θ₀) * advantage M (π θ₀) (t + i) u.1 a)| ≤
      M_const * ‖θ - θ₀‖ := by
    have hball_res := stateValue_sub_eq_tsum_integral_ball hγ hR hr_le hΓ0 hΓ_sum hΓ_le hvan
      hπ hD hd hδ hball hθ_b
    have hπ_lip := hball_res.1
    have hadv_θ_bnd := abs_advantage_le hγ hR.le hr_le hΓ_sum hΓ_le (π θ)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : A, |((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) *
            advantage M (π θ) (t + i) u.1 a -
          dπ θ₀ (t + i) u.1 a (θ - θ₀) * advantage M (π θ₀) (t + i) u.1 a|
      _ ≤ ∑ _a : A, ((D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B) +
            (D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B)) := Finset.sum_le_sum fun a _ ↦ by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hπ_lip (t + i) _ a) (hadv_θ_bnd (t + i) _ a)
            (abs_nonneg _) (mul_nonneg hD (norm_nonneg _))
        · rw [abs_mul]
          exact mul_le_mul ((dπ θ₀ (t + i) _ a).le_opNorm (θ - θ₀) |>.trans
            (mul_le_mul_of_nonneg_right (hd θ₀ hθ₀ (t + i) _ a) (norm_nonneg _)))
            (hadv_bnd (t + i) _ a) (abs_nonneg _) (mul_nonneg hD (norm_nonneg _))
      _ ≤ M_const * ‖θ - θ₀‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M_const]
        have hn : 0 ≤ (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B) * ‖θ - θ₀‖ := by positivity
        linarith
  have hgR_le {θ : E} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (u : S × A) :
      |gR i θ u| ≤ M_const := by
    dsimp only [gR]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    by_cases hθ0 : θ = θ₀
    · simp [hθ0, hM_const]
    · have hnpos : ‖θ - θ₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hθ0)
      calc ‖θ - θ₀‖⁻¹ * |∑ a : A, _|
        _ ≤ ‖θ - θ₀‖⁻¹ * (M_const * ‖θ - θ₀‖) :=
          mul_le_mul_of_nonneg_left (hgR_sum_le hθ_b i u) (inv_nonneg.2 (norm_nonneg _))
        _ = M_const := by rw [mul_left_comm, inv_mul_cancel₀ hnpos, mul_one]
  have hR_norm_le {θ : E} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) (ω : TrajSpace S A) :
      |R i θ ω| ≤ discountProd M ω t (t + i) * M_const := by
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
    exact mul_le_mul_of_nonneg_left (hgR_le hθ_b i (ω (t + i)))
      (discountProd_nonneg hγ ω t (t + i))
  have hR_int {θ : E} (hθ_b : θ ∈ Metric.ball θ₀ δ) (i : ℕ) : Integrable (R i θ) μ :=
    integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (gR i θ) (hgR_le hθ_b i)
  have hterm_tendsto (i : ℕ) :
      Tendsto (fun θ ↦ ∫ ω, R i θ ω ∂μ) (𝓝[≠] θ₀) (𝓝 0) := by
    have hmeas (θ : E) : AEStronglyMeasurable (R i θ) μ :=
      (aemeasurable_discountProd_mul' hcm (gR i θ) i).aestronglyMeasurable
    have h_ev_ball : ∀ᶠ θ in 𝓝[≠] θ₀, θ ∈ Metric.ball θ₀ δ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ₀ hδ)
    have h_bound : ∀ᶠ θ in 𝓝[≠] θ₀, ∀ᵐ ω ∂μ, ‖R i θ ω‖ ≤ Γ_B * M_const := by
      filter_upwards [h_ev_ball] with θ hθ_b
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      refine (hR_norm_le hθ_b i ω).trans (mul_le_mul_of_nonneg_right ?_ hM_const)
      exact ((hΓ_sum ω t).le_tsum i fun k _ ↦
        discountProd_nonneg hγ ω t (t + k)).trans (hΓ_le ω t)
    have h_lim : ∀ᵐ ω ∂μ, Tendsto (fun θ ↦ R i θ ω) (𝓝[≠] θ₀) (𝓝 0) := by
      filter_upwards with ω
      have hrew (θ : E) : R i θ ω = discountProd M ω t (t + i) * ∑ a : A,
          ((‖θ - θ₀‖⁻¹ * ((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal -
            dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀))) *
            advantage M (π θ) (t + i) (ω (t + i)).1 a +
            (‖θ - θ₀‖⁻¹ * dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)) *
              (advantage M (π θ) (t + i) (ω (t + i)).1 a -
                advantage M (π θ₀) (t + i) (ω (t + i)).1 a)) := by
        dsimp only [R, gR]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      simp_rw [hrew]
      have hterm_a (a : A) : Tendsto (fun θ ↦
          (‖θ - θ₀‖⁻¹ * ((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal -
            dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀))) *
            advantage M (π θ) (t + i) (ω (t + i)).1 a +
          (‖θ - θ₀‖⁻¹ * dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)) *
            (advantage M (π θ) (t + i) (ω (t + i)).1 a -
              advantage M (π θ₀) (t + i) (ω (t + i)).1 a)) (𝓝[≠] θ₀) (𝓝 0) := by
        have hp1 : Tendsto (fun θ ↦
            (‖θ - θ₀‖⁻¹ * ((π θ (t + i) (ω (t + i)).1 a).toReal -
              (π θ₀ (t + i) (ω (t + i)).1 a).toReal -
              dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀))) *
              advantage M (π θ) (t + i) (ω (t + i)).1 a) (𝓝[≠] θ₀) (𝓝 0) := by
          have hf_t := (hasFDerivAt_iff_tendsto.1 (hπ θ₀ hθ₀ (t + i) (ω (t + i)).1 a)).mono_left
            (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
          have hnorm_t : Tendsto (fun θ ↦
              (‖θ - θ₀‖⁻¹ * ‖(π θ (t + i) (ω (t + i)).1 a).toReal -
                (π θ₀ (t + i) (ω (t + i)).1 a).toReal -
                dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)‖) * (2 * Γ_B * R_B))
              (𝓝[≠] θ₀) (𝓝 0) := by
            simpa using hf_t.mul_const (2 * Γ_B * R_B)
          refine tendsto_zero_iff_norm_tendsto_zero.2 <|
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_t
              (fun _ ↦ norm_nonneg _) fun θ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            ← Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left
            (abs_advantage_le hγ hR.le hr_le hΓ_sum hΓ_le (π θ) (t + i) _ a) ?_
          exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)
        have hp2 : Tendsto (fun θ ↦
            (‖θ - θ₀‖⁻¹ * dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)) *
              (advantage M (π θ) (t + i) (ω (t + i)).1 a -
                advantage M (π θ₀) (t + i) (ω (t + i)).1 a)) (𝓝[≠] θ₀) (𝓝 0) := by
          let L_A := (Γ_B + 1) * (Γ_B * C0)
          have hLA : 0 ≤ L_A := by positivity
          have hnorm_t : Tendsto (fun θ ↦ D_B * (L_A * ‖θ - θ₀‖)) (𝓝[≠] θ₀) (𝓝 0) := by
            have ht0 : Tendsto (fun θ : E ↦ ‖θ - θ₀‖) (𝓝[≠] θ₀) (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.1
                ((tendsto_sub_nhds_zero_iff.2 tendsto_id).mono_left nhdsWithin_le_nhds)
            simpa using (ht0.const_mul L_A).const_mul D_B
          refine tendsto_zero_iff_norm_tendsto_zero.2 <|
            tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_t
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [h_ev_ball] with θ hθ_b
          have hadv_lip := (stateValue_sub_eq_tsum_integral_ball hγ hR hr_le hΓ0 hΓ_sum hΓ_le
            hvan hπ hD hd hδ hball hθ_b).2.2.2 (t + i) (ω (t + i)).1 a
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
          have hd_le : ‖θ - θ₀‖⁻¹ * |dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)| ≤ D_B := by
            by_cases h0 : ‖θ - θ₀‖ = 0
            · simp [h0, hD]
            · calc ‖θ - θ₀‖⁻¹ * |dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀)|
                _ ≤ ‖θ - θ₀‖⁻¹ * (D_B * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left
                  ((dπ θ₀ (t + i) _ a).le_opNorm (θ - θ₀) |>.trans
                    (mul_le_mul_of_nonneg_right (hd θ₀ hθ₀ (t + i) _ a) (norm_nonneg _)))
                  (inv_nonneg.2 (norm_nonneg _))
                _ = D_B := by rw [mul_left_comm, inv_mul_cancel₀ h0, mul_one]
          exact mul_le_mul hd_le hadv_lip (abs_nonneg _) hD
        simpa using hp1.add hp2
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
          fun _ ↦ (abs_of_nonneg hM_const).le)
        fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_norm_le hθ_b i ω
  have ht_ne :
      Tendsto (fun θ ↦ ‖θ - θ₀‖⁻¹ * ‖stateValue M (π θ) t s - stateValue M (π θ₀) t s -
        L (θ - θ₀)‖) (𝓝[≠] θ₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htsum_tendsto
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ₀ hδ),
      self_mem_nhdsWithin] with θ hθ_b hθ_ne
    have hV_diff := (stateValue_sub_eq_tsum_integral_ball hγ hR hr_le hΓ0 hΓ_sum hΓ_le hvan
      hπ hD hd hδ hball hθ_b).2.1 t s
    have hL_diff := hL_eval (θ - θ₀)
    let f1 : ℕ → S × A → ℝ := fun i u ↦ ∑ a : A, ((π θ (t + i) u.1 a).toReal -
      (π θ₀ (t + i) u.1 a).toReal) * advantage M (π θ) (t + i) u.1 a
    let f2 : ℕ → S × A → ℝ := fun i u ↦
      ∑ a : A, dπ θ₀ (t + i) u.1 a (θ - θ₀) * advantage M (π θ₀) (t + i) u.1 a
    have hf1_le (i : ℕ) (u : S × A) : |f1 i u| ≤ C0 * ‖θ - θ₀‖ := by
      calc |f1 i u|
        _ ≤ ∑ a : A, |((π θ (t + i) u.1 a).toReal - (π θ₀ (t + i) u.1 a).toReal) *
              advantage M (π θ) (t + i) u.1 a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, (D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((stateValue_sub_eq_tsum_integral_ball hγ hR hr_le hΓ0 hΓ_sum hΓ_le
            hvan hπ hD hd hδ hball hθ_b).1 (t + i) u.1 a)
            (abs_advantage_le hγ hR.le hr_le hΓ_sum hΓ_le (π θ) (t + i) u.1 a)
            (abs_nonneg _) (mul_nonneg hD (norm_nonneg _))
        _ = C0 * ‖θ - θ₀‖ := by simp [C0]; ring
    have hf2_le (i : ℕ) (u : S × A) : |f2 i u| ≤ C0 * ‖θ - θ₀‖ := by
      calc |f2 i u|
        _ ≤ ∑ a : A, |dπ θ₀ (t + i) u.1 a (θ - θ₀) *
              advantage M (π θ₀) (t + i) u.1 a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, (D_B * ‖θ - θ₀‖) * (2 * Γ_B * R_B) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((dπ θ₀ (t + i) u.1 a).le_opNorm (θ - θ₀) |>.trans
            (mul_le_mul_of_nonneg_right (hd θ₀ hθ₀ (t + i) u.1 a) (norm_nonneg _)))
            (hadv_bnd (t + i) u.1 a) (abs_nonneg _) (mul_nonneg hD (norm_nonneg _))
        _ = C0 * ‖θ - θ₀‖ := by simp [C0]; ring
    have hs1 := summable_traj_discountProd hγ hΓ' (π θ₀) t s f1
      (mul_nonneg hC0 (norm_nonneg (θ - θ₀))) hf1_le
    have hs2 := summable_traj_discountProd hγ hΓ' (π θ₀) t s f2
      (mul_nonneg hC0 (norm_nonneg (θ - θ₀))) hf2_le
    change stateValue M (π θ) t s - stateValue M (π θ₀) t s =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ at hV_diff
    change L (θ - θ₀) =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ at hL_diff
    rw [hV_diff, hL_diff, ← hs1.tsum_sub hs2, Real.norm_eq_abs]
    have hdiff_eq (i : ℕ) :
        (∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
        (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ) =
        ∫ ω, discountProd M ω t (t + i) *
          ∑ a : A, (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) *
            advantage M (π θ) (t + i) (ω (t + i)).1 a -
            dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀) *
              advantage M (π θ₀) (t + i) (ω (t + i)).1 a) ∂μ := by
      rw [← integral_sub
        (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (f1 i) (hf1_le i))
        (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (f2 i) (hf2_le i))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [f1, f2]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hnorm_sum_diff : Summable (fun i : ℕ ↦ |∫ ω, R i θ ω ∂μ|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦
        (norm_integral_le_integral_norm _).trans <|
          integral_mono (hR_int hθ_b i).norm
            (integrable_traj_discountProd hγ hΓ' (π θ₀) t i s (fun _ ↦ M_const)
              fun _ ↦ (abs_of_nonneg hM_const).le)
            fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_norm_le hθ_b i ω) hmaj_sum
    have hR_term (i : ℕ) :
        ‖θ - θ₀‖⁻¹ * |∫ ω, discountProd M ω t (t + i) *
          ∑ a : A, (((π θ (t + i) (ω (t + i)).1 a).toReal -
            (π θ₀ (t + i) (ω (t + i)).1 a).toReal) *
            advantage M (π θ) (t + i) (ω (t + i)).1 a -
            dπ θ₀ (t + i) (ω (t + i)).1 a (θ - θ₀) *
              advantage M (π θ₀) (t + i) (ω (t + i)).1 a) ∂μ| =
        |∫ ω, R i θ ω ∂μ| := by
      rw [← abs_of_nonneg (inv_nonneg.2 (norm_nonneg (θ - θ₀))), ← abs_mul, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [R, gR]; ring
    have hsum_abs : Summable (fun i : ℕ ↦
        ‖(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
          (∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ)‖) := by
      have hmaj' : Summable (fun i : ℕ ↦ ‖θ - θ₀‖ * |∫ ω, R i θ ω ∂μ|) :=
        hnorm_sum_diff.mul_left ‖θ - θ₀‖
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hmaj'
      rw [Real.norm_eq_abs, hdiff_eq i, ← hR_term i, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hθ_ne)), one_mul]
    calc ‖θ - θ₀‖⁻¹ * |∑' i : ℕ, ((∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
          ∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ)|
      _ ≤ ‖θ - θ₀‖⁻¹ * ∑' i : ℕ, |(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
            ∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ| :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs)
          (inv_nonneg.2 (norm_nonneg _))
      _ = ∑' i : ℕ, ‖θ - θ₀‖⁻¹ * |(∫ ω, discountProd M ω t (t + i) * f1 i (ω (t + i)) ∂μ) -
            ∫ ω, discountProd M ω t (t + i) * f2 i (ω (t + i)) ∂μ| := tsum_mul_left.symm
      _ = ∑' i : ℕ, |∫ ω, R i θ ω ∂μ| := tsum_congr fun i ↦ by rw [hdiff_eq i, hR_term i]
  rw [hasFDerivAt_iff_tendsto]
  have ht_pure : Tendsto (fun θ ↦ ‖θ - θ₀‖⁻¹ *
      ‖stateValue M (π θ) t s - stateValue M (π θ₀) t s - L (θ - θ₀)‖)
      (pure θ₀) (𝓝 0) := by
    rw [tendsto_pure_left]; intro u hu; simp [mem_of_mem_nhds hu]
  have ht_sup := ht_pure.sup ht_ne
  rwa [← nhdsWithin_insert, show insert θ₀ ({θ₀}ᶜ : Set E) = Set.univ by ext x; simp [em],
    nhdsWithin_univ] at ht_sup

/-- **Theorem 4.1 (`\label{thm:pol-grad-nvmdp}`, Scalar Proof)**:
the derivative of `V^{π(θ)}_t(s)` at `θ₀` equals the discounted advantage-weighted policy gradient
series, requiring only `IsRegularNVMDP` and uniform derivative bounds on an open neighborhood. -/
theorem hasDerivAt_stateValue_scalar [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    HasDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let dπ' : ℝ → ℕ → S → A → (ℝ →L[ℝ] ℝ) := fun θ k x a ↦
    ContinuousLinearMap.toSpanSingleton ℝ (dπ θ k x a)
  have hπ' : ∀ θ ∈ U, ∀ i s a, HasFDerivAt (fun x ↦ (π x i s a).toReal) (dπ' θ i s a) θ :=
    fun θ hθ i x a ↦ (hπ θ hθ i x a).hasFDerivAt
  have hd' : ∀ θ ∈ U, ∀ i s a, ‖dπ' θ i s a‖ ≤ D_B := fun θ hθ i x a ↦ by
    simpa [dπ', Real.norm_eq_abs] using hd θ hθ i x a
  have hf := hasFDerivAt_stateValue_scalar_aux hγ hr hΓ hvan hU_open hθ₀ hπ' hD hd' t s
  have hderiv := hf.hasDerivAt
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ_sum : ∀ tr k, Summable (fun i ↦ discountProd M tr k (k + i)) :=
    fun tr k ↦ (hΓ_le_pair tr k).1
  have hΓ_le : ∀ tr k, ∑' i, discountProd M tr k (k + i) ≤ Γ_B :=
    fun tr k ↦ (hΓ_le_pair tr k).2
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le hΓ_sum hΓ_le (π θ₀)
  let μ := trajMeasureFromState M (π θ₀) t s
  let G : ℕ → S × A → (ℝ →L[ℝ] ℝ) := fun k u ↦
    ∑ a : A, advantage M (π θ₀) k u.1 a • dπ' θ₀ k u.1 a
  let C0 : ℝ := (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  have hG_w (k : ℕ) (x : S) : ∑ a : A, (π θ₀ (t + k) x a).toReal * ‖G (t + k) (x, a)‖ ≤ C0 := by
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul])
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a' : A, ‖advantage M (π θ₀) (t + k) x a' • dπ' θ₀ (t + k) x a'‖
      _ ≤ ∑ _a' : A, (2 * Γ_B * R_B) * D_B := Finset.sum_le_sum fun a' _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hadv_bnd (t + k) x a') (hd' θ₀ hθ₀ (t + k) x a') (norm_nonneg _)
          (by positivity)
      _ = C0 := by simp [C0]; ring
  obtain ⟨h_ae_sum, h_int⟩ :=
    integrable_tsum_discountProd_smul_of_weighted_bound hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀)
      t s G hC0 hG_w
  have heq : (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) ∂μ) 1 =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a)
        ∂μ := by
    have happ : (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) ∂μ) 1 =
        ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) 1 ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm h_int).symm
    rw [happ]
    have hae_v : (fun ω : TrajSpace S A ↦
        (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) 1) =ᵐ[μ]
        fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
          (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a *
            advantage M (π θ₀) (t + i) (ω (t + i)).1 a) := by
      filter_upwards [h_ae_sum] with ω hω
      change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) _ = _
      rw [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_tsum hω]
      refine tsum_congr fun i ↦ ?_
      change (discountProd M ω t (t + i) • G (t + i) (ω (t + i))) 1 = _
      simp only [G, dπ', smul_apply, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Finset.mul_sum, one_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [integral_congr_ae hae_v]
    exact integral_tsum_traj_discountProd hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀) t s
      (fun i u ↦ ∑ a : A, dπ θ₀ (t + i) u.1 a * advantage M (π θ₀) (t + i) u.1 a) hC0
      fun i u ↦ abs_sum_deriv_mul_le hD (hd θ₀ hθ₀) hadv_bnd (t + i) u.1
  rwa [heq] at hderiv

private lemma score_op_weighted_bound [Fintype A]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π₀ : Policy S A) (g₀ : ℕ → S → A → F) {D_B B : ℝ} (hD : 0 ≤ D_B) (hB : 0 ≤ B)
    (hg : ∀ k x a, ‖g₀ k x a‖ ≤ D_B) (f : ℕ → S → A → ℝ) (hf : ∀ k x a, |f k x a| ≤ B)
    (t k : ℕ) (x : S) :
    ∑ a : A, (π₀ (t + k) x a).toReal *
      ‖(f (t + k) x a / (π₀ (t + k) x a).toReal) • g₀ (t + k) x a‖ ≤
      (Fintype.card A : ℝ) * D_B * B := by
  calc ∑ a : A, (π₀ (t + k) x a).toReal *
        ‖(f (t + k) x a / (π₀ (t + k) x a).toReal) • g₀ (t + k) x a‖
    _ ≤ ∑ _a : A, B * D_B := Finset.sum_le_sum fun a _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hp0 : (π₀ (t + k) x a).toReal = 0
      · simp only [hp0, div_zero, zero_mul, mul_zero]; positivity
      · rw [← mul_assoc, mul_div_assoc', mul_comm ((π₀ (t + k) x a).toReal) _,
          mul_div_cancel_right₀ _ hp0]
        exact mul_le_mul (hf (t + k) x a) (hg (t + k) x a) (norm_nonneg _) hB
    _ = (Fintype.card A : ℝ) * D_B * B := by simp; ring

private lemma hasDerivAt_of_hasFDerivAt_score_integral [Finite A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π₀ : Policy S A) (dπ₀ : ℕ → S → A → ℝ) {D_B B : ℝ} (hD : 0 ≤ D_B) (hB : 0 ≤ B)
    (hd : ∀ k x a, |dπ₀ k x a| ≤ D_B) (f : ℕ → S → A → ℝ) (hf_bnd : ∀ k x a, |f k x a| ≤ B)
    (t : ℕ) (s : S) {F : ℝ → ℝ} {θ₀ : ℝ}
    (hf : HasFDerivAt F
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          ContinuousLinearMap.toSpanSingleton ℝ (dπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2))
        ∂(trajMeasureFromState M π₀ t s)) θ₀) :
    HasDerivAt F
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        (dπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal))
        ∂(trajMeasureFromState M π₀ t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let μ := trajMeasureFromState M π₀ t s
  let dπ' : ℕ → S → A → (ℝ →L[ℝ] ℝ) := fun k x a ↦
    ContinuousLinearMap.toSpanSingleton ℝ (dπ₀ k x a)
  let S_op : ℕ → S × A → (ℝ →L[ℝ] ℝ) := fun k u ↦
    (f k u.1 u.2 / (π₀ k u.1 u.2).toReal) • dπ' k u.1 u.2
  have hd' (k : ℕ) (x : S) (a : A) : ‖dπ' k x a‖ ≤ D_B := by
    simpa [dπ', Real.norm_eq_abs] using hd k x a
  have hSop_w (k : ℕ) (x : S) : ∑ a : A, (π₀ (t + k) x a).toReal * ‖S_op (t + k) (x, a)‖ ≤
      (Fintype.card A : ℝ) * D_B * B :=
    score_op_weighted_bound π₀ dπ' hD hB hd' f hf_bnd t k x
  obtain ⟨hS_ae, hS_int⟩ := integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ π₀ t s
    S_op (by positivity) hSop_w
  have hS_rew :
      (fun ω : TrajSpace S A ↦ ∑' i : ℕ,
        (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ' (t + i) (ω (t + i)).1 (ω (t + i)).2) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) •
        S_op (t + i) (ω (t + i)) := by
    funext ω; refine tsum_congr fun i ↦ ?_; dsimp only [S_op]; rw [smul_smul, mul_div_assoc]
  have hderiv := hf.hasDerivAt
  rw [hS_rew] at hderiv
  have happ :
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) ∂μ) 1 =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) 1 ∂μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hS_int).symm
  have hae :
      (fun ω : TrajSpace S A ↦
        (∑' i : ℕ, discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) 1) =ᵐ[μ]
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
        f (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        (dπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) := by
    filter_upwards [hS_ae] with ω hω
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) _ = _
    rw [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_tsum hω]
    refine tsum_congr fun i ↦ ?_
    change (discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) 1 = _
    simp only [S_op, dπ', smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    ring
  rw [happ, integral_congr_ae hae] at hderiv; exact hderiv

private lemma hasGradientAt_of_hasFDerivAt_score_integral [Finite A]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π₀ : Policy S A) (gradπ₀ : ℕ → S → A → E) {D_B B : ℝ} (hD : 0 ≤ D_B) (hB : 0 ≤ B)
    (hg : ∀ k x a, ‖gradπ₀ k x a‖ ≤ D_B) (f : ℕ → S → A → ℝ) (hf_bnd : ∀ k x a, |f k x a| ≤ B)
    (t : ℕ) (s : S) {F : E → ℝ} {θ₀ : E}
    (hf : HasFDerivAt F
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          (InnerProductSpace.toDual ℝ E) (gradπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2))
        ∂(trajMeasureFromState M π₀ t s)) θ₀) :
    HasGradientAt F
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          gradπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M π₀ t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let μ := trajMeasureFromState M π₀ t s
  let Φ := InnerProductSpace.toDual ℝ E
  let Φ_clm : E →L[ℝ] StrongDual ℝ E :=
    { toLinearMap :=
        { toFun := Φ
          map_add' := Φ.map_add
          map_smul' := fun c x ↦ by simp [Φ] }
      cont := Φ.continuous }
  let G_E : ℕ → S × A → E := fun k u ↦ (f k u.1 u.2 / (π₀ k u.1 u.2).toReal) • gradπ₀ k u.1 u.2
  have hGE_w (k : ℕ) (x : S) : ∑ a : A, (π₀ (t + k) x a).toReal * ‖G_E (t + k) (x, a)‖ ≤
      (Fintype.card A : ℝ) * D_B * B :=
    score_op_weighted_bound π₀ gradπ₀ hD hB hg f hf_bnd t k x
  obtain ⟨hE_ae, hE_int⟩ := integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ π₀ t s
    G_E (by positivity) hGE_w
  have hcomm := Φ_clm.integral_comp_comm hE_int
  have hae : (fun ω : TrajSpace S A ↦
      Φ_clm (∑' i : ℕ, discountProd M ω t (t + i) •
        G_E (t + i) (ω (t + i)))) =ᵐ[μ] fun ω : TrajSpace S A ↦ ∑' i : ℕ,
      (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
        (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
        Φ (gradπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2) := by
    filter_upwards [hE_ae] with ω hω
    rw [Φ_clm.map_tsum hω]
    refine tsum_congr fun i ↦ ?_
    dsimp only [G_E]
    rw [Φ_clm.map_smul, Φ_clm.map_smul, smul_smul, mul_div_assoc]; rfl
  have hE_rew :
      (fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) •
        G_E (t + i) (ω (t + i))) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ,
        (discountProd M ω t (t + i) * f (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          gradπ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 := by
    funext ω; refine tsum_congr fun i ↦ ?_; dsimp only [G_E]; rw [smul_smul, mul_div_assoc]
  rw [← integral_congr_ae hae, hcomm, hE_rew] at hf
  exact hasGradientAt_iff_hasFDerivAt.2 hf

/-- **Theorem 4.1 (`\label{pol-grad-nvmdp}`, Multi-Parameter Fréchet Form with Advantage)**:
the Fréchet derivative of `V^{π(θ)}_t(s)` at `θ₀` equals the discounted advantage-weighted
score-function trajectory integral in `E →L[ℝ] ℝ`, without requiring a uniform score-ratio bound
or finite state space. -/
theorem hasFDerivAt_stateValue_eq_integral_advantage [Finite A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {dπ : E → ℕ → S → A → (E →L[ℝ] ℝ)} {U : Set E} {θ₀ : E}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasFDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖dπ θ i s a‖ ≤ D_B)
    (t : ℕ) (s : S) :
    HasFDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) *
          advantage M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  have hf := hasFDerivAt_stateValue_scalar_aux hγ hr hΓ hvan hU_open hθ₀ hπ hD hd t s
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  let μ := trajMeasureFromState M (π θ₀) t s
  let G : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    ∑ a : A, advantage M (π θ₀) k u.1 a • dπ θ₀ k u.1 a
  let S_op : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    (advantage M (π θ₀) k u.1 u.2 / (π θ₀ k u.1 u.2).toReal) • dπ θ₀ k u.1 u.2
  let C0 : ℝ := (Fintype.card A : ℝ) * D_B * (2 * Γ_B * R_B)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  have hG_norm (k : ℕ) (u : S × A) : ‖G k u‖ ≤ C0 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a' : A, ‖advantage M (π θ₀) k u.1 a' • dπ θ₀ k u.1 a'‖
      _ ≤ ∑ _a' : A, (2 * Γ_B * R_B) * D_B := Finset.sum_le_sum fun a' _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hadv_bnd k u.1 a') (hd θ₀ hθ₀ k u.1 a') (norm_nonneg _) (by positivity)
      _ = C0 := by simp [C0]; ring
  have hG_w (k : ℕ) (x : S) : ∑ a : A, (π θ₀ (t + k) x a).toReal * ‖G (t + k) (x, a)‖ ≤ C0 :=
    (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hG_norm (t + k) (x, a))
      ENNReal.toReal_nonneg).trans (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul])
  have hSop_w (k : ℕ) (x : S) :
      ∑ a : A, (π θ₀ (t + k) x a).toReal * ‖S_op (t + k) (x, a)‖ ≤ C0 :=
    score_op_weighted_bound (π θ₀) (dπ θ₀) hD (by positivity) (hd θ₀ hθ₀)
      (advantage M (π θ₀)) hadv_bnd t k x
  obtain ⟨hG_ae, hG_int⟩ :=
    integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s G hC0 hG_w
  obtain ⟨hS_ae, hS_int⟩ :=
    integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s S_op hC0 hSop_w
  have heq :
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) ∂μ) =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) ∂μ := by
    ext v
    change (ContinuousLinearMap.apply ℝ ℝ v) _ = (ContinuousLinearMap.apply ℝ ℝ v) _
    rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hG_int,
      ← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hS_int]
    simp only [ContinuousLinearMap.apply_apply]
    have h_ae1 :
        (fun ω : TrajSpace S A ↦
          (∑' i : ℕ, discountProd M ω t (t + i) • G (t + i) (ω (t + i))) v) =ᵐ[μ]
        fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
          (G (t + i) (ω (t + i)) v) := by
      filter_upwards [hG_ae] with ω hω
      change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
      rw [(ContinuousLinearMap.apply ℝ ℝ v).map_tsum hω]; exact tsum_congr fun i ↦ rfl
    have h_ae2 :
        (fun ω : TrajSpace S A ↦
          (∑' i : ℕ, discountProd M ω t (t + i) • S_op (t + i) (ω (t + i))) v) =ᵐ[μ]
        fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
          (S_op (t + i) (ω (t + i)) v) := by
      filter_upwards [hS_ae] with ω hω
      change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
      rw [(ContinuousLinearMap.apply ℝ ℝ v).map_tsum hω]; exact tsum_congr fun i ↦ rfl
    rw [integral_congr_ae h_ae1, integral_congr_ae h_ae2]
    have hGv_w (k : ℕ) (x : S) :
        ∑ a : A, (π θ₀ (t + k) x a).toReal * |G (t + k) (x, a) v| ≤ C0 * ‖v‖ := by
      refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        ((G (t + k) (x, a)).le_opNorm v) ENNReal.toReal_nonneg).trans ?_
      exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hG_norm (t + k) (x, a)) (norm_nonneg v))
        ENNReal.toReal_nonneg).trans (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul])
    have hSv_w (k : ℕ) (x : S) :
        ∑ a : A, (π θ₀ (t + k) x a).toReal * |S_op (t + k) (x, a) v| ≤ C0 * ‖v‖ := by
      refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        ((S_op (t + k) (x, a)).le_opNorm v) ENNReal.toReal_nonneg).trans ?_
      simpa only [← mul_assoc, ← Finset.sum_mul] using
        mul_le_mul_of_nonneg_right (hSop_w k x) (norm_nonneg v)
    rw [integral_tsum_traj_discountProd_eq_tsum_action_sum_of_weighted_bound hγ hΓ' (π θ₀) t s
        (fun k u ↦ G k u v) (mul_nonneg hC0 (norm_nonneg v)) hGv_w,
      integral_tsum_traj_discountProd_eq_tsum_action_sum_of_weighted_bound hγ hΓ' (π θ₀) t s
        (fun k u ↦ S_op k u v) (mul_nonneg hC0 (norm_nonneg v)) hSv_w]
    refine tsum_congr fun k ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; congr 1
    have hG_simp : ∑ a : A, (π θ₀ (t + k) (ω (t + k)).1 a).toReal *
        G (t + k) ((ω (t + k)).1, a) v = G (t + k) (ω (t + k)) v := by
      simp only [G, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul,
        sum_pmf_toReal_eq_one'', one_mul]
    rw [hG_simp]
    simp only [G, S_op, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hp0 : (π θ₀ (t + k) (ω (t + k)).1 a).toReal = 0
    · have hd0 := hasFDerivAt_policy_eq_zero_of_apply_eq_zero
        (hπ θ₀ hθ₀ (t + k) (ω (t + k)).1 a) hp0
      simp [hp0, hd0]
    · rw [← mul_assoc, mul_div_assoc', mul_comm ((π θ₀ (t + k) (ω (t + k)).1 a).toReal) _,
        mul_div_cancel_right₀ _ hp0]
  have hS_rew :
      (fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) •
        S_op (t + i) (ω (t + i))) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ,
        (discountProd M ω t (t + i) *
          advantage M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 := by
    funext ω; refine tsum_congr fun i ↦ ?_; dsimp only [S_op]; rw [smul_smul, mul_div_assoc]
  exact (heq.trans (congrArg (fun φ ↦ ∫ ω, φ ω ∂μ) hS_rew)) ▸ hf

/-- **Theorem 4.1 (`\label{pol-grad-nvmdp}`, Scalar Trajectory Advantage Form)**:
$\nabla V^\pi_t(s) = \mathbb{E}^\pi[\sum_{i=t}^\infty \Gamma^\tau_{t, i} A^\pi_i(s_i, a_i)
\frac{\nabla \pi_i(a_i \mid s_i)}{\pi_i(a_i \mid s_i)} \mid s_t = s]$, without requiring a uniform
score-ratio bound, higher-order discount moments, or finite state space. -/
theorem hasDerivAt_stateValue_eq_integral_advantage [Finite A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    HasDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        advantage M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        (dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal))
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  let dπ' : ℝ → ℕ → S → A → (ℝ →L[ℝ] ℝ) := fun θ k x a ↦
    ContinuousLinearMap.toSpanSingleton ℝ (dπ θ k x a)
  have hf := hasFDerivAt_stateValue_eq_integral_advantage hγ ⟨R_B, hR, hr_le⟩
    ⟨Γ_B, hΓ0, hΓ_le_pair⟩ hvan hU_open hθ₀
    (fun θ hθ i x a ↦ (hπ θ hθ i x a).hasFDerivAt) hD
    (fun θ hθ i x a ↦ by simpa [dπ', Real.norm_eq_abs] using hd θ hθ i x a) t s
  exact hasDerivAt_of_hasFDerivAt_score_integral hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀) (dπ θ₀)
    hD (by positivity) (hd θ₀ hθ₀) (advantage M (π θ₀))
    (abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
      (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)) t s hf

/-- **Theorem 4.1 (`\label{pol-grad-nvmdp}`, Multi-Parameter Fréchet Form with Action-Value)**:
replacing `advantage` by `actionValue` leaves the Fréchet policy gradient invariant. -/
theorem hasFDerivAt_stateValue_eq_integral_actionValue [Finite A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {dπ : E → ℕ → S → A → (E →L[ℝ] ℝ)} {U : Set E} {θ₀ : E}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasFDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖dπ θ i s a‖ ≤ D_B)
    (t : ℕ) (s : S) :
    HasFDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) *
          actionValue M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  have hadv := hasFDerivAt_stateValue_eq_integral_advantage hγ hr hΓ hvan hU_open hθ₀
    hπ hD hd t s
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hq_bnd := abs_actionValue_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  have hv_bnd := abs_stateValue_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  have ha_bnd := abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  let μ := trajMeasureFromState M (π θ₀) t s
  let Q_op : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    (actionValue M (π θ₀) k u.1 u.2 / (π θ₀ k u.1 u.2).toReal) • dπ θ₀ k u.1 u.2
  let V_op : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    (stateValue M (π θ₀) k u.1 / (π θ₀ k u.1 u.2).toReal) • dπ θ₀ k u.1 u.2
  let A_op : ℕ → S × A → (E →L[ℝ] ℝ) := fun k u ↦
    (advantage M (π θ₀) k u.1 u.2 / (π θ₀ k u.1 u.2).toReal) • dπ θ₀ k u.1 u.2
  let CQ : ℝ := (Fintype.card A : ℝ) * D_B * (Γ_B * R_B)
  have hCQ : 0 ≤ CQ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (by positivity)
  have h_w (f : ℕ → S → A → ℝ) (hf_bnd : ∀ k x a, |f k x a| ≤ Γ_B * R_B) (k : ℕ) (x : S) :
      ∑ a : A, (π θ₀ (t + k) x a).toReal *
        ‖(f (t + k) x a / (π θ₀ (t + k) x a).toReal) • dπ θ₀ (t + k) x a‖ ≤ CQ :=
    score_op_weighted_bound (π θ₀) (dπ θ₀) hD (by positivity) (hd θ₀ hθ₀) f hf_bnd t k x
  have hA_w (k : ℕ) (x : S) :
      ∑ a : A, (π θ₀ (t + k) x a).toReal * ‖A_op (t + k) (x, a)‖ ≤ 2 * CQ :=
    (score_op_weighted_bound (π θ₀) (dπ θ₀) hD (by positivity) (hd θ₀ hθ₀)
      (advantage M (π θ₀)) ha_bnd t k x).trans_eq (by simp [CQ]; ring)
  obtain ⟨hQ_ae, hQ_int⟩ := integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s
    Q_op hCQ (h_w (actionValue M (π θ₀)) hq_bnd)
  obtain ⟨hV_ae, hV_int⟩ := integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s
    V_op hCQ (h_w (fun k x _ ↦ stateValue M (π θ₀) k x) fun k x _ ↦ hv_bnd k x)
  obtain ⟨hA_ae, _⟩ := integrable_tsum_discountProd_smul_of_weighted_bound hγ hΓ' (π θ₀) t s
    A_op (by positivity) hA_w
  have hV_zero :
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • V_op (t + i) (ω (t + i))) ∂μ) = 0 := by
    ext v
    change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hV_int, zero_apply]
    simp only [ContinuousLinearMap.apply_apply]
    have hae : (fun ω : TrajSpace S A ↦
        (∑' i : ℕ, discountProd M ω t (t + i) • V_op (t + i) (ω (t + i))) v) =ᵐ[μ]
        fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) *
          (V_op (t + i) (ω (t + i)) v) := by
      filter_upwards [hV_ae] with ω hω
      change (ContinuousLinearMap.apply ℝ ℝ v) _ = _
      rw [(ContinuousLinearMap.apply ℝ ℝ v).map_tsum hω]; exact tsum_congr fun i ↦ rfl
    rw [integral_congr_ae hae]
    have hVv_w (k : ℕ) (x : S) :
        ∑ a : A, (π θ₀ (t + k) x a).toReal * |V_op (t + k) (x, a) v| ≤ CQ * ‖v‖ := by
      refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        ((V_op (t + k) (x, a)).le_opNorm v) ENNReal.toReal_nonneg).trans ?_
      simpa only [← mul_assoc, ← Finset.sum_mul] using
        mul_le_mul_of_nonneg_right
          (h_w (fun k x _ ↦ stateValue M (π θ₀) k x) (fun k x _ ↦ hv_bnd k x) k x)
          (norm_nonneg v)
    rw [integral_tsum_traj_discountProd_eq_tsum_action_sum_of_weighted_bound hγ hΓ' (π θ₀) t s
      (fun k u ↦ V_op k u v) (mul_nonneg hCQ (norm_nonneg v)) hVv_w]
    have hsum_zero : ∑' k : ℕ, (0 : ℝ) = 0 := tsum_zero
    rw [← hsum_zero]
    refine tsum_congr fun k ↦ ?_
    have hfn : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + k) *
        ∑ a : A, (π θ₀ (t + k) (ω (t + k)).1 a).toReal *
          V_op (t + k) ((ω (t + k)).1, a) v) = fun _ ↦ 0 := funext fun ω ↦ by
      have hsum_a : ∑ a : A, (π θ₀ (t + k) (ω (t + k)).1 a).toReal *
          V_op (t + k) ((ω (t + k)).1, a) v =
          stateValue M (π θ₀) (t + k) (ω (t + k)).1 *
            (∑ a : A, dπ θ₀ (t + k) (ω (t + k)).1 a) v := by
        simp only [V_op, smul_apply, FunLike.coe_sum,
          Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hp0 : (π θ₀ (t + k) (ω (t + k)).1 a).toReal = 0
        · have hd0 := hasFDerivAt_policy_eq_zero_of_apply_eq_zero
            (hπ θ₀ hθ₀ (t + k) (ω (t + k)).1 a) hp0
          simp [hp0, hd0]
        · rw [← mul_assoc, mul_div_assoc', mul_comm ((π θ₀ (t + k) (ω (t + k)).1 a).toReal) _,
            mul_div_cancel_right₀ _ hp0]
      rw [hsum_a, sum_fderiv_policy_eq_zero (hπ θ₀ hθ₀) (t + k) _, zero_apply, mul_zero, mul_zero]
    rw [hfn, integral_zero]
  have heq :
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • A_op (t + i) (ω (t + i))) ∂μ) =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • Q_op (t + i) (ω (t + i))) ∂μ := by
    rw [← sub_zero (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) • Q_op (t + i) (ω (t + i))) ∂μ),
      ← hV_zero, ← integral_sub hQ_int hV_int]
    refine integral_congr_ae ?_
    filter_upwards [hQ_ae, hV_ae, hA_ae] with ω hQω hVω hAω
    rw [← hQω.tsum_sub hVω]
    refine tsum_congr fun i ↦ ?_
    dsimp only [A_op, Q_op, V_op]
    rw [← smul_sub, advantage_apply, sub_div, sub_smul]
  have hA_rew :
      (fun ω : TrajSpace S A ↦ ∑' i : ℕ,
        (discountProd M ω t (t + i) *
          advantage M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) •
        A_op (t + i) (ω (t + i)) := by
    funext ω; refine tsum_congr fun i ↦ ?_; dsimp only [A_op]; rw [smul_smul, mul_div_assoc]
  have hQ_rew :
      (fun ω : TrajSpace S A ↦ ∑' i : ℕ,
        (discountProd M ω t (t + i) *
          actionValue M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2) =
      fun ω : TrajSpace S A ↦ ∑' i : ℕ, discountProd M ω t (t + i) •
        Q_op (t + i) (ω (t + i)) := by
    funext ω; refine tsum_congr fun i ↦ ?_; dsimp only [Q_op]; rw [smul_smul, mul_div_assoc]
  rw [hA_rew, heq, ← hQ_rew] at hadv
  exact hadv

/-- **Theorem 4.1 (`NVMDP.tex:1030`, Scalar Trajectory Action-Value Form)**:
replacing `advantage` by `actionValue` leaves the scalar policy gradient invariant. -/
theorem hasDerivAt_stateValue_eq_integral_actionValue [Finite A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    HasDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        actionValue M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 *
        (dπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal))
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  let dπ' : ℝ → ℕ → S → A → (ℝ →L[ℝ] ℝ) := fun θ k x a ↦
    ContinuousLinearMap.toSpanSingleton ℝ (dπ θ k x a)
  have hf := hasFDerivAt_stateValue_eq_integral_actionValue hγ ⟨R_B, hR, hr_le⟩
    ⟨Γ_B, hΓ0, hΓ_le_pair⟩ hvan hU_open hθ₀
    (fun θ hθ i x a ↦ (hπ θ hθ i x a).hasFDerivAt) hD
    (fun θ hθ i x a ↦ by simpa [dπ', Real.norm_eq_abs] using hd θ hθ i x a) t s
  exact hasDerivAt_of_hasFDerivAt_score_integral hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀) (dπ θ₀)
    hD (by positivity) (hd θ₀ hθ₀) (actionValue M (π θ₀))
    (abs_actionValue_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
      (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)) t s hf

/-- **Theorem 4.1 (`\label{thm:pol-grad-nvmdp}`, Hilbert-Space Gradient with Advantage)**:
gradient form of the policy gradient theorem on a real Hilbert space `E`. -/
theorem hasGradientAt_stateValue_eq_integral_advantage [Finite A]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {gradπ : E → ℕ → S → A → E} {U : Set E} {θ₀ : E}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasGradientAt (fun x ↦ (π x i s a).toReal) (gradπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖gradπ θ i s a‖ ≤ D_B)
    (t : ℕ) (s : S) :
    HasGradientAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) *
          advantage M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          gradπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  let Φ := InnerProductSpace.toDual ℝ E
  let dπ : E → ℕ → S → A → (E →L[ℝ] ℝ) := fun θ k x a ↦ Φ (gradπ θ k x a)
  have hf := hasFDerivAt_stateValue_eq_integral_advantage hγ ⟨R_B, hR, hr_le⟩
    ⟨Γ_B, hΓ0, hΓ_le_pair⟩ hvan hU_open hθ₀
    (fun θ hθ i x a ↦ (hπ θ hθ i x a).hasFDerivAt) hD
    (fun θ hθ i x a ↦ by simpa [dπ, Φ] using hd θ hθ i x a) t s
  exact hasGradientAt_of_hasFDerivAt_score_integral hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀) (gradπ θ₀)
    hD (by positivity) (hd θ₀ hθ₀) (advantage M (π θ₀))
    (abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
      (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)) t s hf

/-- **Theorem 4.1 (`NVMDP.tex:1030`, Hilbert-Space Gradient with Action-Value)**:
replacing `advantage` by `actionValue` leaves the Hilbert-space policy gradient invariant. -/
theorem hasGradientAt_stateValue_eq_integral_actionValue [Finite A]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : E → Policy S A} {gradπ : E → ℕ → S → A → E} {U : Set E} {θ₀ : E}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasGradientAt (fun x ↦ (π x i s a).toReal) (gradπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, ‖gradπ θ i s a‖ ≤ D_B)
    (t : ℕ) (s : S) :
    HasGradientAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ,
        (discountProd M ω t (t + i) *
          actionValue M (π θ₀) (t + i) (ω (t + i)).1 (ω (t + i)).2 /
          (π θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2).toReal) •
          gradπ θ₀ (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  let Φ := InnerProductSpace.toDual ℝ E
  let dπ : E → ℕ → S → A → (E →L[ℝ] ℝ) := fun θ k x a ↦ Φ (gradπ θ k x a)
  have hf := hasFDerivAt_stateValue_eq_integral_actionValue hγ ⟨R_B, hR, hr_le⟩
    ⟨Γ_B, hΓ0, hΓ_le_pair⟩ hvan hU_open hθ₀
    (fun θ hθ i x a ↦ (hπ θ hθ i x a).hasFDerivAt) hD
    (fun θ hθ i x a ↦ by simpa [dπ, Φ] using hd θ hθ i x a) t s
  exact hasGradientAt_of_hasFDerivAt_score_integral hγ ⟨Γ_B, hΓ0, hΓ_le_pair⟩ (π θ₀) (gradπ θ₀)
    hD (by positivity) (hd θ₀ hθ₀) (actionValue M (π θ₀))
    (abs_actionValue_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
      (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)) t s hf

/-- Matrix series representation of the policy gradient,
proved under `IsRegularNVMDP` without requiring higher-order discount moments or connectedness. -/
theorem hasDerivAt_stateValueVec_tsum [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) :
    HasDerivAt (fun θ ↦ stateValueVec M (π θ) t)
      (∑' i : ℕ, (stateStepProd M (π θ₀) t (t + i)).mulVec
        ((policyDerivMat (dπ θ₀) (t + i)).mulVec (advantageVec M (π θ₀) (t + i)))) θ₀ := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hr' : HasBoundedRewards M := ⟨R_B, hR, hr_le⟩
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  have hsummable : Summable (fun i : ℕ ↦ (stateStepProd M (π θ₀) t (t + i)).mulVec
      ((policyDerivMat (dπ θ₀) (t + i)).mulVec (advantageVec M (π θ₀) (t + i)))) := by
    rw [Pi.summable]; intro s
    simp_rw [← integral_discountProd_policyDeriv_advantage_eq hγ hΓ' (π θ₀) (dπ θ₀) t _ s]
    exact summable_traj_discountProd hγ hΓ' (π θ₀) t s _ (by positivity) fun i u ↦
      abs_sum_deriv_mul_le hD (hd θ₀ hθ₀) hadv_bnd (t + i) u.1
  rw [hasDerivAt_pi]; intro s
  have hs := hasDerivAt_stateValue_scalar hγ hr' hΓ' hvan hU_open hθ₀ hπ hD hd t s
  simp_rw [integral_discountProd_policyDeriv_advantage_eq hγ hΓ' (π θ₀) (dπ θ₀) t _ s] at hs
  rwa [tsum_vec_apply _ hsummable s]

/-- **Theorem 4.1 (`\label{thm:pol-grad-nvmdp}`, Matrix Proof)**:
deduces the scalar policy gradient theorem directly from the matrix derivative expansion. -/
theorem hasDerivAt_stateValue_matrix [Finite S] [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M)
    {π : ℝ → Policy S A} {dπ : ℝ → ℕ → S → A → ℝ} {U : Set ℝ} {θ₀ : ℝ}
    (hU_open : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (hπ : ∀ θ ∈ U, ∀ i s a, HasDerivAt (fun x ↦ (π x i s a).toReal) (dπ θ i s a) θ)
    {D_B : ℝ} (hD : 0 ≤ D_B) (hd : ∀ θ ∈ U, ∀ i s a, |dπ θ i s a| ≤ D_B)
    (t : ℕ) (s : S) :
    HasDerivAt (fun θ ↦ stateValue M (π θ) t s)
      (∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        (∑ a : A, dπ θ₀ (t + i) (ω (t + i)).1 a * advantage M (π θ₀) (t + i) (ω (t + i)).1 a))
        ∂(trajMeasureFromState M (π θ₀) t s)) θ₀ := by
  classical
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le_pair⟩ := hΓ
  have hr' : HasBoundedRewards M := ⟨R_B, hR, hr_le⟩
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le_pair⟩
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le (fun tr k ↦ (hΓ_le_pair tr k).1)
    (fun tr k ↦ (hΓ_le_pair tr k).2) (π θ₀)
  let f : ℕ → S × A → ℝ := fun k u ↦ ∑ a : A, dπ θ₀ k u.1 a * advantage M (π θ₀) k u.1 a
  have hsummable : Summable (fun i : ℕ ↦ (stateStepProd M (π θ₀) t (t + i)).mulVec
      ((policyDerivMat (dπ θ₀) (t + i)).mulVec (advantageVec M (π θ₀) (t + i)))) := by
    rw [Pi.summable]; intro x
    simp_rw [← integral_discountProd_policyDeriv_advantage_eq hγ hΓ' (π θ₀) (dπ θ₀) t _ x]
    exact summable_traj_discountProd hγ hΓ' (π θ₀) t x _ (by positivity) fun i u ↦
      abs_sum_deriv_mul_le hD (hd θ₀ hθ₀) hadv_bnd (t + i) u.1
  have hvec := (hasDerivAt_pi.1 (hasDerivAt_stateValueVec_tsum hγ hr' hΓ' hvan
    hU_open hθ₀ hπ hD hd t)) s
  change HasDerivAt (fun θ ↦ stateValue M (π θ) t s) _ θ₀ at hvec
  rw [tsum_vec_apply _ hsummable s] at hvec
  have hroll := tsum_stateStepProd_mulVec_eq_integral hγ hΓ' (π θ₀) f (by positivity)
    (fun k u ↦ abs_sum_deriv_mul_le hD (hd θ₀ hθ₀) hadv_bnd k u.1) t s
  have hpol_eq (i : ℕ) :
      ((policyMat (π θ₀) (t + i)).mulVec (f (t + i))) =
      ((policyDerivMat (dπ θ₀) (t + i)).mulVec (advantageVec M (π θ₀) (t + i))) := by
    ext x
    simp only [policyMat_mulVec_apply, policyDerivMat_mulVec_apply, f, ← Finset.sum_mul,
      sum_pmf_toReal_eq_one'', one_mul, advantageVec_apply]
  simp_rw [hpol_eq] at hroll; rwa [hroll] at hvec

end PolicyGradientTheorem

end Papers.arxiv_2511_17598
