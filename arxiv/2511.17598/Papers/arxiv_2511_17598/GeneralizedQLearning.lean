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

public import PaperLib.Probability.StochasticApproximation.BernoulliSeries
public import PaperLib.Probability.StochasticApproximation.DelayedAsync
public import Papers.arxiv_2511_17598.DynamicProgramming
public import Papers.arxiv_2511_17598.QAggregators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Q-Learning and Almost-Sure Convergence in NVMDPs

This module formalizes Sections 3.2–3.3 (`\label{sec:q-learn}`, and
`NVMDP.tex:2185-2375`) of Zhizuo Chen and Theodore T. Allen, *Non-stationary and
Varying-discounting Markov Decision Processes for Reinforcement Learning* (`arXiv:2511.17598v2`),
in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **MDP-1/MDP-2 reduction (`NVMDP.tex:2204-2373`)**: maximal horizon discount `maxDiscountHorizon`
   ($\gamma_M$), scaling factor $\eta = \gamma_M + \varepsilon_0 > 0$, contraction modulus
   $\beta = \gamma_M / \eta \in [0, 1)$, rescaled tensors `scaleQTensor`
   and aggregators `scaleQAgg` (`\eqref{mdp1-to-mdp2-Qaf}`), and the scaled Bellman backup
   operator `scaledGenQOperator` with fixed point $x^\star((t, s), a, i) = \eta^t \hat{Q}^*_t(s, a)$
   (`scaledGenQOperator_fixedPoint`, `\eqref{mdp1-to-mdp2-optimav}`) and sup-norm contraction
   modulus $\beta$ (`isMaxContraction_scaledGenQOperator`).
2. **Algorithms 3 and 4**:
   multi-track lag-buffer state `GenQState S A n l H`, single-step buffer shift and TD update
   `genQStep`, recursive trajectory `genQTrajectory` (Algorithm 4), and single-track single-lag
   specialization `nvmdpQStep` and `nvmdpQTrajectory` (Algorithm 3).
3. **Lag-buffer delay reduction and Theorem 3.3**:
   lag-buffer timestamp map `bufferDelay`, stopped-filtration step-size divergence
   `ae_not_summable_track_stepSize`, and almost-sure convergence `genQLearning_ae_tendsto` (and
   two-filtration visit-indexed `genQLearning_ae_tendsto_of_visitTimes`) of all entries
   $\hat{Q}^{(i, j)}_k(t, s, a) \to \hat{Q}^*_t(s, a)$. Variant convergence corollaries are proved
   in `Papers.arxiv_2511_17598.QLearningVariants`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2511_17598

/-! ### MDP-1/MDP-2 reduction and scaled Bellman contraction -/

section MDP2Reduction

variable {S A : Type*}

private lemma pmf_sum_toReal_eq_one' {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional α)]
  have h1 : ENNReal.ofReal (∑' a : α, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.summable_toReal p.tsum_coe_ne_top)]
    simp only [ENNReal.ofReal_toReal (p.apply_ne_top _)]; exact p.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

/-- Maximal single-step discount rate $\gamma_M = \max_{0 \le t < H} \max_{s, a, s'}
\gamma_{t+1}(s, a, s')$ over horizon `H` (`0` when `H = 0`). -/
noncomputable def maxDiscountHorizon (M : NVMDP S A) (H : ℕ) : ℝ :=
  if h : 0 < H then
    have : Nonempty (Fin H) := ⟨⟨0, h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun t : Fin H ↦ maxDiscount M (t : ℕ))
  else 0

/-- Definitional unfolding of `maxDiscountHorizon`. -/
theorem maxDiscountHorizon_def (M : NVMDP S A) (H : ℕ) :
    maxDiscountHorizon M H = if h : 0 < H then
      have : Nonempty (Fin H) := ⟨⟨0, h⟩⟩
      Finset.univ.sup' Finset.univ_nonempty (fun t : Fin H ↦ maxDiscount M (t : ℕ)) else 0 := rfl

/-- At horizon `0`, `maxDiscountHorizon` equals `0`. -/
@[simp, grind =]
theorem maxDiscountHorizon_zero (M : NVMDP S A) : maxDiscountHorizon M 0 = 0 := by
  simp [maxDiscountHorizon]

/-- Nonnegativity of `maxDiscountHorizon` under nonnegative discount rates. -/
theorem maxDiscountHorizon_nonneg {M : NVMDP S A} (hγ : HasNonnegDiscount M) (H : ℕ) :
    0 ≤ maxDiscountHorizon M H := by
  rw [maxDiscountHorizon_def]; split_ifs with h
  · have : Nonempty (Fin H) := ⟨⟨0, h⟩⟩
    exact (maxDiscount_nonneg hγ 0).trans
      (Finset.le_sup' (fun t : Fin H ↦ maxDiscount M (t : ℕ)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every discount factor at step `t < H` is bounded above by `maxDiscountHorizon M H`. -/
theorem discount_le_maxDiscountHorizon [Finite S] [Finite A] (M : NVMDP S A)
    {H t : ℕ} (ht : t < H) (s : S) (a : A) (s' : S) :
    M.discount t s a s' ≤ maxDiscountHorizon M H := by
  have hpos : 0 < H := Nat.zero_lt_of_lt ht; rw [maxDiscountHorizon_def]; split_ifs
  exact (discount_le_maxDiscount_of_finite M t s a s').trans
    (Finset.le_sup' (fun u : Fin H ↦ maxDiscount M (u : ℕ)) (Finset.mem_univ ⟨t, ht⟩))

/-- The shifted scaling parameter $\eta = \gamma_M + \varepsilon_0$ is strictly positive. -/
theorem maxDiscountHorizon_add_pos {M : NVMDP S A} (hγ : HasNonnegDiscount M) (H : ℕ)
    {ε₀ : ℝ} (hε : 0 < ε₀) : 0 < maxDiscountHorizon M H + ε₀ :=
  add_pos_of_nonneg_of_pos (maxDiscountHorizon_nonneg hγ H) hε

/-- The contracted modulus $\beta = \gamma_M / (\gamma_M + \varepsilon_0)$ is nonnegative. -/
theorem maxDiscountHorizon_div_nonneg {M : NVMDP S A} (hγ : HasNonnegDiscount M) (H : ℕ)
    {ε₀ : ℝ} (hε : 0 < ε₀) : 0 ≤ maxDiscountHorizon M H / (maxDiscountHorizon M H + ε₀) :=
  div_nonneg (maxDiscountHorizon_nonneg hγ H) (maxDiscountHorizon_add_pos hγ H hε).le

/-- The contracted modulus $\beta = \gamma_M / (\gamma_M + \varepsilon_0)$ is strictly less
than `1`. -/
theorem maxDiscountHorizon_div_lt_one {M : NVMDP S A} (hγ : HasNonnegDiscount M) (H : ℕ)
    {ε₀ : ℝ} (hε : 0 < ε₀) : maxDiscountHorizon M H / (maxDiscountHorizon M H + ε₀) < 1 := by
  rw [div_lt_one (maxDiscountHorizon_add_pos hγ H hε)]; linarith

/-- Rescaled single-step discounts in MDP-2 satisfy $\gamma_{t+1}(s, a, s') / \eta \le \beta$. -/
theorem scaledDiscount_le_beta [Finite S] [Finite A] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {H t : ℕ} (ht : t < H) {ε₀ : ℝ} (hε : 0 < ε₀) (s : S) (a : A) (s' : S) :
    M.discount t s a s' / (maxDiscountHorizon M H + ε₀) ≤
      maxDiscountHorizon M H / (maxDiscountHorizon M H + ε₀) :=
  div_le_div_of_nonneg_right (discount_le_maxDiscountHorizon M ht s a s')
    (maxDiscountHorizon_add_pos hγ H hε).le

/-- Entrywise scalar multiplication on action-value tensors `QTensor A n l`. -/
def scaleQTensor {n l : ℕ} (c : ℝ) (Q : QTensor A n l) : QTensor A n l := fun a i j ↦ c * Q a i j

/-- Definitional unfolding of `scaleQTensor`. -/
theorem scaleQTensor_def {n l : ℕ} (c : ℝ) (Q : QTensor A n l) :
    scaleQTensor c Q = fun a i j ↦ c * Q a i j := rfl

/-- Pointwise evaluation of `scaleQTensor`. -/
@[simp, grind =]
theorem scaleQTensor_apply {n l : ℕ} (c : ℝ) (Q : QTensor A n l) (a : A) (i : Fin n) (j : Fin l) :
    scaleQTensor c Q a i j = c * Q a i j := rfl

/-- Scaling by `1` leaves a `QTensor` unchanged. -/
@[simp]
theorem scaleQTensor_one {n l : ℕ} (Q : QTensor A n l) : scaleQTensor 1 Q = Q := by ext a i j; simp

/-- Rescaled generalized Q-learning aggregator $\widetilde{f}(Q) = c \cdot f(c^{-1} Q)$
(`\eqref{mdp1-to-mdp2-Qaf}`). -/
noncomputable def scaleQAgg {n l : ℕ} (c : ℝ) (f : QTensor A n l → ℝ) : QTensor A n l → ℝ :=
  fun Q ↦ c * f (scaleQTensor c⁻¹ Q)

/-- Definitional unfolding of `scaleQAgg`. -/
theorem scaleQAgg_def {n l : ℕ} (c : ℝ) (f : QTensor A n l → ℝ) :
    scaleQAgg c f = fun Q ↦ c * f (scaleQTensor c⁻¹ Q) := rfl

/-- Pointwise evaluation of `scaleQAgg`. -/
@[simp, grind =]
theorem scaleQAgg_apply {n l : ℕ} (c : ℝ) (f : QTensor A n l → ℝ) (Q : QTensor A n l) :
    scaleQAgg c f Q = c * f (scaleQTensor c⁻¹ Q) := rfl

/-- Scaling an aggregator by `1` leaves it unchanged. -/
@[simp]
theorem scaleQAgg_one {n l : ℕ} (f : QTensor A n l → ℝ) : scaleQAgg 1 f = f := by ext Q; simp

/-- Positive rescaling preserves `IsMaxQPreserving` (`NVMDP.tex:2256`). -/
theorem isMaxQPreserving_scaleQAgg [Fintype A] [Nonempty A] {n l : ℕ} [NeZero n] [NeZero l]
    {c : ℝ} (hc : 0 < c) {f : QTensor A n l → ℝ} (hf : IsMaxQPreserving f) :
    IsMaxQPreserving (scaleQAgg c f) := by
  rw [isMaxQPreserving_iff_const]; intro v
  rw [scaleQAgg_apply, isMaxQPreserving_const_eq hf (scaleQTensor c⁻¹ (fun a _ _ ↦ v a))
    (fun a ↦ c⁻¹ * v a) (fun _ _ _ ↦ rfl)]
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' hc, maxActionQ_le_iff]; intro a
    exact (mul_le_mul_of_nonneg_left (le_maxActionQ v a) (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_eq_div c (maxActionQ v))
  · rw [maxActionQ_le_iff]; intro a
    calc v a = c * (c⁻¹ * v a) := (mul_inv_cancel_left₀ hc.ne' (v a)).symm
      _ ≤ c * maxActionQ (fun a' ↦ c⁻¹ * v a') :=
          mul_le_mul_of_nonneg_left (le_maxActionQ (fun a' ↦ c⁻¹ * v a') a) hc.le

/-- Positive rescaling preserves `IsNonexpansiveQAgg` (`NVMDP.tex:2256`). -/
theorem isNonexpansiveQAgg_scaleQAgg [Fintype A] [Nonempty A] {n l : ℕ} [NeZero n] [NeZero l]
    {c : ℝ} (hc : 0 < c) {f : QTensor A n l → ℝ} (hf : IsNonexpansiveQAgg f) :
    IsNonexpansiveQAgg (scaleQAgg c f) := by
  intro Q Q'; rw [scaleQAgg_apply, scaleQAgg_apply, ← mul_sub, abs_mul, abs_of_pos hc]
  let d (p : A × Fin n × Fin l) : ℝ := |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|
  refine (mul_le_mul_of_nonneg_left (hf _ _) hc.le).trans ?_
  rw [← le_div_iff₀' hc]; refine Finset.sup'_le _ _ fun p _ ↦ ?_
  simp only [scaleQTensor_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  exact (mul_le_mul_of_nonneg_left (Finset.le_sup' d (Finset.mem_univ p))
    (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_eq_div _ _)

private lemma abs_qAgg_le [Fintype A] [Nonempty A] {n l : ℕ} [NeZero n] [NeZero l]
    {g : QTensor A n l → ℝ} (hg_max : IsMaxQPreserving g) (hg_lip : IsNonexpansiveQAgg g)
    (Q : QTensor A n l) : |g Q| ≤ tensorMaxAbs Q := by
  have hg0 : g 0 = 0 := by
    rw [isMaxQPreserving_const_eq hg_max 0 (fun _ ↦ 0) (fun _ _ _ ↦ rfl), maxActionQ_const]
  rw [tensorMaxAbs_def]; simpa [hg0] using hg_lip Q 0

private lemma abs_scaleQAgg_le [Fintype A] [Nonempty A] {n l : ℕ} [NeZero n] [NeZero l]
    {c : ℝ} (hc : 0 < c) {f : QTensor A n l → ℝ}
    (hf_max : IsMaxQPreserving f) (hf_lip : IsNonexpansiveQAgg f) (Q : QTensor A n l) :
    |scaleQAgg c f Q| ≤ tensorMaxAbs Q :=
  abs_qAgg_le (isMaxQPreserving_scaleQAgg hc hf_max) (isNonexpansiveQAgg_scaleQAgg hc hf_lip) Q

/-- Scaled generalized Q-learning Bellman operator on MDP-2
(`F^{(x, a, i)}` in `\eqref{mdp2-Q-upd}`). -/
noncomputable def scaledGenQOperator [Fintype S]
    {n l : ℕ} (M : NVMDP S A) (H : ℕ) (η : ℝ) (f : Fin n → QTensor A n l → ℝ)
    (idx : (Fin H × S) × A × Fin n) (X : ((Fin H × S) × A × Fin n) → Fin l → ℝ) : ℝ :=
  let t := idx.1.1; let s := idx.1.2; let a := idx.2.1; let i := idx.2.2
  η ^ (t : ℕ) * avgReward M t s a +
    if h : (t : ℕ) + 1 < H then
      ∑ s' : S, (M.transition t s a s').toReal * (M.discount t s a s' / η) *
        scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ X ((⟨(t : ℕ) + 1, h⟩, s'), a', i') j')
    else 0

/-- Definitional unfolding of `scaledGenQOperator`. -/
theorem scaledGenQOperator_def [Fintype S] {n l : ℕ} (M : NVMDP S A)
    (H : ℕ) (η : ℝ) (f : Fin n → QTensor A n l → ℝ) (idx : (Fin H × S) × A × Fin n)
    (X : ((Fin H × S) × A × Fin n) → Fin l → ℝ) :
    scaledGenQOperator M H η f idx X = η ^ (idx.1.1 : ℕ) * avgReward M idx.1.1 idx.1.2 idx.2.1 +
      if h : (idx.1.1 : ℕ) + 1 < H then
        ∑ s' : S, (M.transition idx.1.1 idx.1.2 idx.2.1 s').toReal *
          (M.discount idx.1.1 idx.1.2 idx.2.1 s' / η) *
          scaleQAgg (η ^ ((idx.1.1 : ℕ) + 1)) (f idx.2.2)
            (fun a' i' j' ↦ X ((⟨(idx.1.1 : ℕ) + 1, h⟩, s'), a', i') j')
      else 0 := rfl

/-- Fixed-point identity for `scaledGenQOperator` (`\eqref{mdp1-to-mdp2-optimav}`):
$x^\star((t, s), a, i) = \eta^t \hat{Q}^*_t(s, a)$ is an exact fixed point. -/
theorem scaledGenQOperator_fixedPoint [Fintype S] [Fintype A] [Nonempty A]
    {n l : ℕ} [NeZero n] [NeZero l] (M : NVMDP S A) (H : ℕ) {η : ℝ} (hη : 0 < η)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (idx : (Fin H × S) × A × Fin n) :
    scaledGenQOperator M H η f idx
      (fun u _ ↦ η ^ (u.1.1 : ℕ) * dpValueIterQ M H u.1.1 u.1.2 u.2.1) =
      η ^ (idx.1.1 : ℕ) * dpValueIterQ M H idx.1.1 idx.1.2 idx.2.1 := by
  rcases idx with ⟨⟨t, s⟩, a, i⟩
  dsimp only [scaledGenQOperator]; rw [dpValueIterQ_of_lt M t.isLt s a, mul_add]; congr 1
  split_ifs with h
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hagg : scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' _ _ ↦ η ^ ((t : ℕ) + 1) * dpValueIterQ M H ((t : ℕ) + 1) s' a') =
          η ^ ((t : ℕ) + 1) * dpValueIterV M H ((t : ℕ) + 1) s' := by
      have hscale_max := isMaxQPreserving_scaleQAgg (pow_pos hη ((t : ℕ) + 1)) (hf_max i)
      rw [isMaxQPreserving_const_eq hscale_max _
        (fun a' ↦ η ^ ((t : ℕ) + 1) * dpValueIterQ M H ((t : ℕ) + 1) s' a') (fun _ _ _ ↦ rfl),
        dpValueIterV_of_lt M h s', maxActionQ_def]
      refine le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b ↦ dpValueIterQ M H ((t : ℕ) + 1) s' b) (Finset.mem_univ a'))
        (pow_nonneg hη.le _)) ?_
      rw [← le_div_iff₀' (pow_pos hη ((t : ℕ) + 1))]
      refine Finset.sup'_le _ _ fun a' _ ↦ (le_div_iff₀' (pow_pos hη ((t : ℕ) + 1))).mpr
        (Finset.le_sup' (fun b ↦ η ^ ((t : ℕ) + 1) * dpValueIterQ M H ((t : ℕ) + 1) s' b)
          (Finset.mem_univ a'))
    rw [hagg, pow_succ]; have hη_ne : η ≠ 0 := hη.ne'; field_simp [hη_ne]
  · simp [dpValueIterV_of_ge M (by omega : H ≤ (t : ℕ) + 1)]

/-- Contraction property of `scaledGenQOperator` (`NVMDP.tex:2355-2371`): for $\varepsilon_0 > 0$
and $\eta = \gamma_M + \varepsilon_0$, `scaledGenQOperator M H η f` is a weighted sup-norm
contraction around $x^\star((t, s), a, i) = \eta^t \hat{Q}^*_t(s, a)$ with modulus
$\beta = \gamma_M / \eta \in [0, 1)$. -/
theorem isMaxContraction_scaledGenQOperator [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {ε₀ : ℝ} (hε : 0 < ε₀)
    {f : Fin n → QTensor A n l → ℝ}
    (hf_max : ∀ i, IsMaxQPreserving (f i)) (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) :
    ProbabilityTheory.IsMaxContraction
      (scaledGenQOperator M H (maxDiscountHorizon M H + ε₀) f)
      (fun u : (Fin H × S) × A × Fin n ↦
        (maxDiscountHorizon M H + ε₀) ^ (u.1.1 : ℕ) * dpValueIterQ M H u.1.1 u.1.2 u.2.1)
      (maxDiscountHorizon M H / (maxDiscountHorizon M H + ε₀)) := by
  let η : ℝ := maxDiscountHorizon M H + ε₀
  have hη : 0 < η := maxDiscountHorizon_add_pos hγ H hε
  let xStar : (Fin H × S) × A × Fin n → ℝ :=
    fun u ↦ η ^ (u.1.1 : ℕ) * dpValueIterQ M H u.1.1 u.1.2 u.2.1
  let β : ℝ := maxDiscountHorizon M H / η
  refine ⟨maxDiscountHorizon_div_nonneg hγ H hε, maxDiscountHorizon_div_lt_one hγ H hε, ?_⟩
  intro idx X
  let supErr : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : ((Fin H × S) × A × Fin n) × Fin l ↦ |X p.1 p.2 - xStar p.1|)
  have hsupErr_nn : 0 ≤ supErr := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun p : ((Fin H × S) × A × Fin n) × Fin l ↦ |X p.1 p.2 - xStar p.1|)
      (Finset.mem_univ (idx, 0)))
  change |scaledGenQOperator M H η f idx X - xStar idx| ≤ β * supErr
  dsimp only [xStar]; rw [← scaledGenQOperator_fixedPoint M H hη hf_max idx]
  rcases idx with ⟨⟨t, s⟩, a, trk⟩; dsimp only [scaledGenQOperator]; rw [add_sub_add_left_eq_sub]
  split_ifs with h
  · rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)).trans_eq
      (by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one' (M.transition t s a), one_mul])
    have hγ_nn : 0 ≤ M.discount t s a s' / η := div_nonneg (hγ t s a s') hη.le
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg hγ_nn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hlip := isNonexpansiveQAgg_scaleQAgg (pow_pos hη ((t : ℕ) + 1)) (hf_lip trk)
      (fun a' i' j' ↦ X ((⟨(t : ℕ) + 1, h⟩, s'), a', i') j')
      (fun a' i' _ ↦ η ^ ((t : ℕ) + 1) * dpValueIterQ M H ((t : ℕ) + 1) s' a')
    exact mul_le_mul (scaledDiscount_le_beta hγ t.isLt hε s a s')
      (hlip.trans (Finset.sup'_le _ _ fun q _ ↦
        Finset.le_sup' (fun p : ((Fin H × S) × A × Fin n) × Fin l ↦
          |X p.1 p.2 - η ^ (p.1.1.1 : ℕ) * dpValueIterQ M H (p.1.1.1 : ℕ) p.1.1.2 p.1.2.1|)
          (Finset.mem_univ (((⟨(t : ℕ) + 1, h⟩, s'), q.1, q.2.1), q.2.2))))
      (abs_nonneg _) (maxDiscountHorizon_div_nonneg hγ H hε)
  · simpa only [sub_self, abs_zero] using
      mul_nonneg (maxDiscountHorizon_div_nonneg hγ H hε) hsupErr_nn

private lemma continuous_of_isNonexpansiveQAgg [Fintype A] [Nonempty A]
    {n l : ℕ} [NeZero n] [NeZero l] {g : QTensor A n l → ℝ} (hg : IsNonexpansiveQAgg g) :
    Continuous g := by
  rw [Metric.continuous_iff]; intro Q ε hε
  refine ⟨ε, hε, fun Q' hdist ↦ ?_⟩; rw [Real.dist_eq]
  refine (hg Q' Q).trans_lt ?_; rw [Finset.sup'_lt_iff]; intro p _
  exact (Real.dist_eq _ _).symm.trans_lt ((dist_le_pi_dist _ _ p.2.2).trans_lt
    ((dist_le_pi_dist _ _ p.2.1).trans_lt ((dist_le_pi_dist _ _ p.1).trans_lt hdist)))

private lemma measurable_scaledGenQOperator [Fintype S] [Fintype A] [Nonempty A]
    {n l : ℕ} [NeZero n] [NeZero l] (M : NVMDP S A) (H : ℕ) {η : ℝ} (hη : 0 < η)
    {f : Fin n → QTensor A n l → ℝ} (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    (idx : (Fin H × S) × A × Fin n) : Measurable (scaledGenQOperator M H η f idx) := by
  rcases idx with ⟨⟨t, s⟩, a, i⟩
  rw [show scaledGenQOperator M H η f ((t, s), a, i) = fun X ↦ η ^ (t : ℕ) * avgReward M t s a +
    if h : (t : ℕ) + 1 < H then ∑ s' : S, (M.transition t s a s').toReal *
      (M.discount t s a s' / η) * scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
        (fun a' i' j' ↦ X ((⟨(t : ℕ) + 1, h⟩, s'), a', i') j') else 0 from
    funext fun _ ↦ scaledGenQOperator_def _ _ _ _ _ _]
  refine measurable_const.add ?_; split_ifs with h
  · refine Finset.measurable_sum _ fun s' _ ↦ measurable_const.mul ?_
    exact ((continuous_of_isNonexpansiveQAgg
      (isNonexpansiveQAgg_scaleQAgg (pow_pos hη ((t : ℕ) + 1)) (hf_lip i))).comp
      (continuous_pi fun a' ↦ continuous_pi fun i' ↦ continuous_pi fun j' ↦
        (continuous_apply j').comp
          (continuous_apply (((⟨(t : ℕ) + 1, h⟩ : Fin H), s'), a', i')))).measurable
  · exact measurable_const

end MDP2Reduction

/-! ### Generalized Q-learning and NVMDP-Q recursions (`Algorithms 3 & 4`) -/

section Algorithms

variable {S A : Type*}

/-- Multi-track lag-buffer Q-table state $\bm{\hat{Q}}_t(s, a) \in \mathbb{R}^{n \times l}$ for
horizon `H` (`j = 0` is the latest estimate $\hat{Q}^{(i, 1)}$). -/
abbrev GenQState (S A : Type*) (n l H : ℕ) := (Fin H × S) → A → Fin n → Fin l → ℝ

/-- Single iteration of Generalized Q-learning in NVMDPs (Algorithm 4). -/
def genQStep [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l]
    (M : NVMDP S A) (f : Fin n → QTensor A n l → ℝ)
    (Q : GenQState S A n l H) (upd : (Fin H × S) × A × Fin n)
    (s' : S) (α : ℝ) : GenQState S A n l H :=
  fun ts a i j ↦
    if (ts, a, i) = upd then
      if (j : ℕ) = 0 then
        let t := upd.1.1; let s := upd.1.2; let act := upd.2.1; let trk := upd.2.2
        let nextVal : ℝ := if h : (t : ℕ) + 1 < H then
          f trk (fun a' i' j' ↦ Q (⟨(t : ℕ) + 1, h⟩, s') a' i' j') else 0
        Q ts a i 0 + α * (M.reward t s act s' + M.discount t s act s' * nextVal - Q ts a i 0)
      else Q ts a i ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
    else Q ts a i j

/-- Definitional unfolding of `genQStep`. -/
theorem genQStep_def [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (Q : GenQState S A n l H) (upd : (Fin H × S) × A × Fin n)
    (s' : S) (α : ℝ) :
    genQStep M f Q upd s' α = fun (ts : Fin H × S) (a : A) (i : Fin n) (j : Fin l) ↦
      if (ts, a, i) = upd then if (j : ℕ) = 0 then
        Q ts a i 0 + α * (M.reward upd.1.1 upd.1.2 upd.2.1 s' +
          M.discount upd.1.1 upd.1.2 upd.2.1 s' *
            (if h : (upd.1.1 : ℕ) + 1 < H then
              f upd.2.2 (fun a' i' j' ↦ Q (⟨(upd.1.1 : ℕ) + 1, h⟩, s') a' i' j') else 0) -
          Q ts a i 0)
      else Q ts a i ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ else Q ts a i j := rfl

/-- Unselected `(t, s, a, i)` coordinates are unchanged by `genQStep`. -/
theorem genQStep_apply_of_ne [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (Q : GenQState S A n l H) (upd : (Fin H × S) × A × Fin n)
    (s' : S) (α : ℝ) {ts : Fin H × S} {a : A} {i : Fin n} (hne : (ts, a, i) ≠ upd) (j : Fin l) :
    genQStep M f Q upd s' α ts a i j = Q ts a i j := by simp [genQStep, hne]

/-- Latest-entry (`j = 0`) TD update at the selected coordinate in `genQStep`. -/
theorem genQStep_apply_zero [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (Q : GenQState S A n l H) (t : Fin H) (s : S) (a : A)
    (i : Fin n) (s' : S) (α : ℝ) :
    genQStep M f Q ((t, s), a, i) s' α (t, s) a i 0 =
      Q (t, s) a i 0 + α * (M.reward t s a s' + M.discount t s a s' * (if h : (t : ℕ) + 1 < H then
        f i (fun a' i' j' ↦ Q (⟨(t : ℕ) + 1, h⟩, s') a' i' j') else 0) - Q (t, s) a i 0) := by
  dsimp only [genQStep]; simp

/-- Buffer-shift update for `0 < j` at the selected coordinate in `genQStep`. -/
theorem genQStep_apply_succ [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (Q : GenQState S A n l H) (t : Fin H) (s : S) (a : A)
    (i : Fin n) (s' : S) (α : ℝ) {j : Fin l} (hj : 0 < (j : ℕ)) :
    genQStep M f Q ((t, s), a, i) s' α (t, s) a i j =
      Q (t, s) a i ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ := by
  dsimp only [genQStep]; simp [Nat.ne_of_gt hj]

/-- Trajectory of Generalized Q-learning in NVMDPs (Algorithm 4), initialized at `0`. -/
def genQTrajectory [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (upd : ℕ → (Fin H × S) × A × Fin n) (nextState : ℕ → S)
    (α : ℕ → ℝ) : ℕ → GenQState S A n l H
  | 0 => 0
  | k + 1 => genQStep M f (genQTrajectory M f upd nextState α k) (upd k) (nextState k) (α k)

/-- At iteration `0`, `genQTrajectory` is identically `0`. -/
@[simp, grind =]
theorem genQTrajectory_zero [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (upd : ℕ → (Fin H × S) × A × Fin n) (nextState : ℕ → S)
    (α : ℕ → ℝ) : genQTrajectory M f upd nextState α 0 = 0 := rfl

/-- One-step recurrence for `genQTrajectory`. -/
@[simp, grind =]
theorem genQTrajectory_succ [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l] (M : NVMDP S A)
    (f : Fin n → QTensor A n l → ℝ) (upd : ℕ → (Fin H × S) × A × Fin n) (nextState : ℕ → S)
    (α : ℕ → ℝ) (k : ℕ) : genQTrajectory M f upd nextState α (k + 1) =
      genQStep M f (genQTrajectory M f upd nextState α k) (upd k) (nextState k) (α k) := rfl

/-- Single-step update of NVMDP-Q-learning (Algorithm 3). -/
def nvmdpQStep [DecidableEq S] [DecidableEq A] [Fintype A] [Nonempty A] {H : ℕ} (M : NVMDP S A)
    (Q : GenQState S A 1 1 H) (tsa : (Fin H × S) × A) (s' : S) (α : ℝ) : GenQState S A 1 1 H :=
  genQStep M (fun _ ↦ classicQAgg) Q (tsa.1, tsa.2, 0) s' α

/-- Trajectory of NVMDP-Q-learning (Algorithm 3). -/
def nvmdpQTrajectory [DecidableEq S] [DecidableEq A] [Fintype A] [Nonempty A] {H : ℕ}
    (M : NVMDP S A) (tsa : ℕ → (Fin H × S) × A) (nextState : ℕ → S) (α : ℕ → ℝ) :
    ℕ → GenQState S A 1 1 H :=
  genQTrajectory M (fun _ ↦ classicQAgg) (fun k ↦ ((tsa k).1, (tsa k).2, 0)) nextState α

/-- `nvmdpQTrajectory` unfolds via `nvmdpQStep` at each step. -/
theorem nvmdpQTrajectory_succ [DecidableEq S] [DecidableEq A] [Fintype A] [Nonempty A] {H : ℕ}
    (M : NVMDP S A) (tsa : ℕ → (Fin H × S) × A) (nextState : ℕ → S) (α : ℕ → ℝ) (k : ℕ) :
    nvmdpQTrajectory M tsa nextState α (k + 1) =
      nvmdpQStep M (nvmdpQTrajectory M tsa nextState α k) (tsa k) (nextState k) (α k) := rfl

end Algorithms

/-! ### Lag-buffer delay reduction, step-size divergence, and Theorem 3.3 -/

section Convergence

variable {S A : Type*}

/-- Historical iteration timestamp `bufferDelay upd k u j ≤ k` at which lag slot `j` of
coordinate `u` was most recently written as its track's latest (`0`-th) entry. -/
def bufferDelay {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) : ℕ → ι → Fin l → ℕ
  | 0, _, _ => 0
  | k + 1, u, j => if upd k = u then if (j : ℕ) = 0 then k + 1
      else bufferDelay upd k u ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
    else bufferDelay upd k u j

/-- Every lag-buffer timestamp satisfies `bufferDelay upd k u j ≤ k`. -/
theorem bufferDelay_le {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) (k : ℕ) (u : ι)
    (j : Fin l) : bufferDelay upd k u j ≤ k := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [bufferDelay]; split_ifs
    · exact le_rfl
    · exact (ih _).trans (Nat.le_succ k)
    · exact (ih j).trans (Nat.le_succ k)

private lemma bufferDelay_antitone_lag {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) (k : ℕ)
    (u : ι) {j₁ j₂ : Fin l} (hj : (j₁ : ℕ) ≤ (j₂ : ℕ)) :
    bufferDelay upd k u j₂ ≤ bufferDelay upd k u j₁ := by
  induction k generalizing j₁ j₂ with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [bufferDelay]; split_ifs with heq h2 h1 h1'
    · exact le_rfl
    · exact absurd (Nat.eq_zero_of_le_zero (h2 ▸ hj)) h1
    · exact (bufferDelay_le upd k u _).trans (Nat.le_succ k)
    · exact ih (Nat.sub_le_sub_right hj 1)
    · exact ih hj

private lemma bufferDelay_monotone_step {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) (u : ι)
    (j : Fin l) : Monotone (fun k ↦ bufferDelay upd k u j) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_; simp only [bufferDelay]; split_ifs
  · exact (bufferDelay_le upd k u j).trans (Nat.le_succ k)
  · exact bufferDelay_antitone_lag upd k u (Nat.sub_le (j : ℕ) 1)
  · exact le_rfl

/-- Every lag-buffer entry of `genQTrajectory` equals the latest (`0`-th) entry at timestamp
`bufferDelay upd k u j`. -/
theorem genQTrajectory_apply_eq_zero [DecidableEq S] [DecidableEq A] {n l H : ℕ} [NeZero l]
    (M : NVMDP S A) (f : Fin n → QTensor A n l → ℝ) (upd : ℕ → (Fin H × S) × A × Fin n)
    (nextState : ℕ → S) (α : ℕ → ℝ) (k : ℕ) (u : (Fin H × S) × A × Fin n) (j : Fin l) :
    genQTrajectory M f upd nextState α k u.1 u.2.1 u.2.2 j =
      genQTrajectory M f upd nextState α (bufferDelay upd k u j) u.1 u.2.1 u.2.2 0 := by
  induction k generalizing j with
  | zero => simp [bufferDelay]
  | succ k ih =>
    by_cases heq : upd k = u
    · by_cases h0 : (j : ℕ) = 0
      · have hj0 : j = 0 := Fin.ext h0; subst hj0; simp [bufferDelay, heq]
      · have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero h0
        have hstep : genQTrajectory M f upd nextState α (k + 1) u.1 u.2.1 u.2.2 j =
            genQTrajectory M f upd nextState α k u.1 u.2.1 u.2.2
              ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ := by
          rcases u with ⟨⟨t, s⟩, a, i⟩; rw [genQTrajectory_succ, ← heq]
          exact genQStep_apply_succ M f _ _ _ _ _ _ _ hpos
        rw [hstep, ih ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩]; simp [bufferDelay, heq, h0]
    · have hne : ((u.1, u.2.1, u.2.2) : (Fin H × S) × A × Fin n) ≠ upd k := fun h ↦ heq h.symm
      have hstep : genQTrajectory M f upd nextState α (k + 1) u.1 u.2.1 u.2.2 j =
          genQTrajectory M f upd nextState α k u.1 u.2.1 u.2.2 j := by
        rw [genQTrajectory_succ]; exact genQStep_apply_of_ne M f _ _ _ _ hne j
      rw [hstep, ih j]; simp [bufferDelay, heq]

/-- If coordinate `u` is updated infinitely often, every lag timestamp `bufferDelay upd k u j`
diverges to `∞` as `k → ∞`. -/
theorem tendsto_bufferDelay_atTop {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) (u : ι)
    (hio : ∀ M : ℕ, ∃ m ≥ M, upd m = u) (j : Fin l) :
    Tendsto (fun k ↦ bufferDelay upd k u j) atTop atTop := by
  refine (bufferDelay_monotone_step upd u j).tendsto_atTop_atTop fun M ↦ ?_
  rcases j with ⟨j_nat, hj⟩; induction j_nat generalizing M with
  | zero =>
    obtain ⟨m, hmM, hmu⟩ := hio M
    exact ⟨m + 1, by simp [bufferDelay, hmu, hmM.trans (Nat.le_succ m)]⟩
  | succ j_nat ih =>
    obtain ⟨K₀, hK₀⟩ := ih M (Nat.lt_of_succ_lt hj); obtain ⟨m, hmK, hmu⟩ := hio K₀
    refine ⟨m + 1, ?_⟩
    have hstep : bufferDelay upd (m + 1) u ⟨j_nat + 1, hj⟩ =
        bufferDelay upd m u ⟨j_nat, Nat.lt_of_succ_lt hj⟩ := by simp [bufferDelay, hmu]
    rw [hstep]; exact hK₀.trans (bufferDelay_monotone_step upd u ⟨j_nat, Nat.lt_of_succ_lt hj⟩ hmK)

@[instance_reducible]
private def stoppedMeasurableSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ) (hτ : ∀ k, MeasurableSet[ℱ k] {ω | τ ω = k}) :
    MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[mΩ] E ∧ ∀ k : ℕ, MeasurableSet[ℱ k] (E ∩ {ω | τ ω = k})
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ by simp⟩
  measurableSet_compl E hE := ⟨hE.1.compl, fun k ↦ by
    have heq : Eᶜ ∩ {ω | τ ω = k} = {ω | τ ω = k} \ (E ∩ {ω | τ ω = k}) := by ext ω; simp; tauto
    rw [heq]; exact (hτ k).diff (hE.2 k)⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun k ↦ by
    rw [Set.iUnion_inter]; exact MeasurableSet.iUnion fun i ↦ (hf i).2 k⟩

private lemma stoppedMeasurableSpace_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : ∀ k, MeasurableSet[ℱ k] {ω | τ₁ ω = k})
    (hτ₂ : ∀ k, MeasurableSet[ℱ k] {ω | τ₂ ω = k}) (hlt : ∀ ω, τ₁ ω < τ₂ ω) :
    stoppedMeasurableSpace ℱ τ₁ hτ₁ ≤ stoppedMeasurableSpace ℱ τ₂ hτ₂ := by
  intro E hE; refine ⟨hE.1, fun k ↦ ?_⟩
  have heq : E ∩ {ω | τ₂ ω = k} =
      (⋃ j ∈ Finset.range k, (E ∩ {ω | τ₁ ω = j})) ∩ {ω | τ₂ ω = k} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    exact ⟨fun ⟨hEω, h2⟩ ↦ ⟨⟨τ₁ ω, h2 ▸ hlt ω, hEω, rfl⟩, h2⟩, fun ⟨⟨_, _, hEω, _⟩, h2⟩ ↦ ⟨hEω, h2⟩⟩
  rw [heq]; exact (Finset.measurableSet_biUnion (Finset.range k) fun j hj ↦
    ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hj)) _ (hE.2 j)).inter (hτ₂ k)

private def stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : ℕ → Ω → ℕ)
    (hτ_meas : ∀ m k, MeasurableSet[ℱ k] {ω | τ m ω = k})
    (hτ_strict : ∀ m ω, τ m ω < τ (m + 1) ω) : Filtration ℕ mΩ where
  seq m := stoppedMeasurableSpace ℱ (τ m) (hτ_meas m)
  mono' m₁ m₂ hm := by
    induction hm with
    | refl => exact le_rfl
    | @step m' _ ih =>
      exact ih.trans (stoppedMeasurableSpace_mono ℱ (hτ_meas m') (hτ_meas (m' + 1)) (hτ_strict m'))
  le' _ _ hE := hE.1

/-- **Track step-size divergence (`NVMDP.tex:2329-2330`)**: if `visitTime m` are strictly
increasing `ℱ`-stopping times for `(t, s, a)` and `ℙ(track k = i | ℱ_k) ≥ p > 0`, then
$\sum_m \alpha_{n_m(t, s, a)} = \infty$ implies
$\sum_k 1_{\mathrm{upd}_k = \mathrm{idx}} \alpha_k = \infty$ almost surely. -/
theorem ae_not_summable_track_stepSize
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ι : Type*} [DecidableEq ι] {n : ℕ}
    {upd : ℕ → Ω → ι} {visitTime : ℕ → Ω → ℕ} {track : ℕ → Ω → Fin n}
    {α : ℕ → Ω → ℝ} {idx : ι} {i : Fin n} {p : ℝ} (hp : 0 < p)
    (hvisit_meas : ∀ m k, MeasurableSet[ℱ k] {ω | visitTime m ω = k})
    (hvisit_strict : ∀ m ω, visitTime m ω < visitTime (m + 1) ω)
    (hvisit_upd : ∀ m ω, track (visitTime m ω) ω = i → upd (visitTime m ω) ω = idx)
    (hα_meas : StronglyAdapted ℱ α) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (htrack_meas : ∀ k (i' : Fin n), MeasurableSet[ℱ (k + 1)] {ω | track k ω = i'})
    (htrack_cond : ∀ k, (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ k]) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime m ω) ω) →
      ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0) := by
  let 𝒢 : Filtration ℕ mΩ := stoppedFiltration ℱ visitTime hvisit_meas hvisit_strict
  let X : ℕ → Ω → ℝ := fun m ω ↦ α (visitTime m ω) ω
  let I : ℕ → Ω → ℝ := fun m ω ↦ if track (visitTime m ω) ω = i then 1 else 0
  have hX_meas : StronglyAdapted 𝒢 X := fun m ↦ Measurable.stronglyMeasurable fun B hB ↦ ⟨by
    have hu : X m ⁻¹' B = ⋃ k : ℕ, ({ω | α k ω ∈ B} ∩ {ω | visitTime m ω = k}) := by ext ω; simp [X]
    rw [hu]; exact MeasurableSet.iUnion fun k ↦
      (ℱ.le k _ ((hα_meas k).measurable hB)).inter (ℱ.le k _ (hvisit_meas m k)), fun k ↦ by
    have hi : X m ⁻¹' B ∩ {ω | visitTime m ω = k} = {ω | α k ω ∈ B} ∩ {ω | visitTime m ω = k} := by
      ext ω; simp only [X, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
    rw [hi]; exact ((hα_meas k).measurable hB).inter (hvisit_meas m k)⟩
  have hI_set : ∀ m, MeasurableSet[𝒢 (m + 1)] {ω | track (visitTime m ω) ω = i} := fun m ↦ ⟨by
    have hu : {ω | track (visitTime m ω) ω = i} =
        ⋃ k : ℕ, ({ω | track k ω = i} ∩ {ω | visitTime m ω = k}) := by ext ω; simp
    rw [hu]; exact MeasurableSet.iUnion fun k ↦
      (ℱ.le (k + 1) _ (htrack_meas k i)).inter (ℱ.le k _ (hvisit_meas m k)), fun k ↦ by
    have hi : {ω | track (visitTime m ω) ω = i} ∩ {ω | visitTime (m + 1) ω = k} =
        (⋃ j ∈ Finset.range k, ({ω | track j ω = i} ∩ {ω | visitTime m ω = j})) ∩
          {ω | visitTime (m + 1) ω = k} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        exists_prop]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨visitTime m ω, h2 ▸ hvisit_strict m ω, h1, rfl⟩, h2⟩,
        fun ⟨⟨_, _, h1, hw⟩, h2⟩ ↦ ⟨hw ▸ h1, h2⟩⟩
    rw [hi]; exact (Finset.measurableSet_biUnion (Finset.range k) fun j hj ↦
      (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) _ (htrack_meas j i)).inter
        (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hj)) _ (hvisit_meas m j))).inter
      (hvisit_meas (m + 1) k)⟩
  have hI_meas : ∀ m, StronglyMeasurable[𝒢 (m + 1)] (I m) := fun m ↦ by
    have heq : I m = ({ω | track (visitTime m ω) ω = i}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [I, Set.indicator_apply]
    rw [heq]; exact stronglyMeasurable_const.indicator (hI_set m)
  have hI_bin : ∀ m ω, I m ω = 0 ∨ I m ω = 1 := fun m ω ↦ by dsimp [I]; split_ifs <;> simp
  have hI_int : ∀ m, Integrable (I m) μ := fun m ↦
    Integrable.of_bound ((hI_meas m).mono (𝒢.le (m + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rcases hI_bin m ω with h | h <;> simp [h])
  have hI_cond : ∀ m, (fun _ ↦ p) ≤ᵐ[μ] μ[I m | 𝒢 m] := by
    intro m; have hp_sm : StronglyMeasurable[𝒢 m] (fun _ : Ω ↦ p) := by
      let _ := 𝒢 m; exact stronglyMeasurable_const
    have hae_trim : (fun _ : Ω ↦ p) ≤ᵐ[μ.trim (𝒢.le m)] μ[I m | 𝒢 m] := by
      have hce_sm : StronglyMeasurable[𝒢 m] (μ[I m | 𝒢 m]) := stronglyMeasurable_condExp
      refine ae_le_of_forall_setIntegral_le (integrable_const p)
        (integrable_condExp.trim (𝒢.le m) hce_sm) fun E hE _ ↦ ?_
      have htrim_const : ∫ x in E, p ∂μ.trim (𝒢.le m) = ∫ x in E, p ∂μ := by
        rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real,
          trim_measurableSet_eq (𝒢.le m) hE]
      rw [((setIntegral_trim (m := 𝒢 m) (𝒢.le m) hce_sm hE).symm).trans
        (setIntegral_condExp (𝒢.le m) (hI_int m) hE), htrim_const]
      let Ek : ℕ → Set Ω := fun k ↦ E ∩ {ω | visitTime m ω = k}
      have hEk_meas : ∀ k, MeasurableSet[ℱ k] (Ek k) := fun k ↦ hE.2 k
      have hEk_disj : Pairwise (fun j k ↦ Disjoint (Ek j) (Ek k)) := fun j k hjk ↦
        Set.disjoint_left.mpr fun ω h1 h2 ↦ hjk (h1.2.symm.trans h2.2)
      have hEk_union : (⋃ k, Ek k) = E := by ext ω; simp [Ek]
      rw [← hEk_union]; refine hasSum_le (fun k ↦ ?_)
        (hasSum_integral_iUnion (fun k ↦ ℱ.le k _ (hEk_meas k)) hEk_disj
          (by rw [hEk_union]; exact (integrable_const p).integrableOn))
        (hasSum_integral_iUnion (fun k ↦ ℱ.le k _ (hEk_meas k)) hEk_disj
          (by rw [hEk_union]; exact (hI_int m).integrableOn))
      let Ik : Ω → ℝ := fun ω ↦ if track k ω = i then 1 else 0
      have hIk_eq : Ik = ({ω | track k ω = i}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Ik, Set.indicator_apply]
      have hIk_int : Integrable Ik μ := Integrable.of_bound
        (hIk_eq ▸ ((stronglyMeasurable_const (b := (1 : ℝ))).indicator (htrack_meas k i)).mono
          (ℱ.le (k + 1))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by dsimp [Ik]; split_ifs <;> simp)
      have hle_ce : ∫ ω in Ek k, p ∂μ ≤ ∫ ω in Ek k, μ[Ik | ℱ k] ω ∂μ :=
        setIntegral_mono_ae (integrable_const p).integrableOn integrable_condExp.integrableOn
          (htrack_cond k)
      rw [setIntegral_condExp (ℱ.le k) hIk_int (hEk_meas k)] at hle_ce
      exact hle_ce.trans_eq (setIntegral_congr_fun (ℱ.le k _ (hEk_meas k)) fun ω hω ↦ by
        have hvk : visitTime m ω = k := hω.2; simp [I, Ik, hvk])
    rw [EventuallyLE, ae_iff] at hae_trim ⊢
    have hnull_set : MeasurableSet[𝒢 m] {ω | ¬ p ≤ μ[I m | 𝒢 m] ω} :=
      (hp_sm.measurableSet_le (stronglyMeasurable_condExp (m := 𝒢 m))).compl
    rwa [trim_measurableSet_eq (𝒢.le m) hnull_set] at hae_trim
  filter_upwards [ProbabilityTheory.ae_not_summable_indicator_mul_of_cond_lower
    zero_le_one hp hX_meas (fun m ω ↦ hα_bnd _ ω) hI_meas hI_bin hI_cond] with ω hω hX_div
  intro hsum_all; apply hω hX_div
  have hinj : Function.Injective (fun m ↦ visitTime m ω) :=
    (strictMono_nat_of_lt_succ fun m ↦ hvisit_strict m ω).injective
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (hsum_all.comp_injective hinj)
  · dsimp [I, X]; split_ifs <;> linarith [(hα_bnd (visitTime m ω) ω).1]
  · dsimp [I, X]; split_ifs with htr hupd
    · simp
    · exact absurd (hvisit_upd m ω htr) hupd
    · simpa using (hα_bnd (visitTime m ω) ω).1
    · simp

private noncomputable def genQBoundSeq (M : NVMDP S A) (H : ℕ) (R_B : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => genQBoundSeq M H R_B k + R_B + maxDiscountHorizon M H * genQBoundSeq M H R_B k

private lemma genQBoundSeq_nonneg {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 ≤ R_B) (H : ℕ) (k : ℕ) : 0 ≤ genQBoundSeq M H R_B k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => dsimp [genQBoundSeq]; have := maxDiscountHorizon_nonneg hγ H; positivity

private lemma genQTrajectory_bound [Finite S] [Fintype A] [Nonempty A] [DecidableEq S]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hR : 0 ≤ R_B) (hr : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) (upd : ℕ → (Fin H × S) × A × Fin n)
    (nextState : ℕ → S) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (k : ℕ) :
    ∀ ts a i j, |genQTrajectory M f upd nextState α k ts a i j| ≤ genQBoundSeq M H R_B k := by
  induction k with
  | zero => intro _ _ _ _; simp [genQBoundSeq]
  | succ k ih =>
    let C := genQBoundSeq M H R_B k; have hC : 0 ≤ C := genQBoundSeq_nonneg hγ hR H k
    let ΓH : ℝ := maxDiscountHorizon M H; have hΓH : 0 ≤ ΓH := maxDiscountHorizon_nonneg hγ H
    intro ts a i j
    change |genQStep M f (genQTrajectory M f upd nextState α k) (upd k) (nextState k) (α k)
      ts a i j| ≤ C + R_B + ΓH * C
    by_cases hne : (ts, a, i) = upd k
    · rcases hupd : upd k with ⟨ts', a', i'⟩; rw [hupd] at hne; cases hne; rcases ts with ⟨t, s⟩
      by_cases h0 : (j : ℕ) = 0
      · have hj0 : j = 0 := Fin.ext h0; subst hj0; rw [genQStep_apply_zero]
        have hα0 : 0 ≤ α k := (hα k).1; have h1mα : 0 ≤ 1 - α k := by linarith [(hα k).2]
        set Qk := genQTrajectory M f upd nextState α k
        set vNext : ℝ := if h : (t : ℕ) + 1 < H then
          f i (fun a' i' j' ↦ Qk (⟨(t : ℕ) + 1, h⟩, nextState k) a' i' j') else 0
        have hnext : |vNext| ≤ C := by
          dsimp [vNext]; split_ifs with h
          · refine (abs_qAgg_le (hf_max i) (hf_lip i) _).trans ?_
            rw [tensorMaxAbs_le_iff]; intro a' i' j'; exact ih _ a' i' j'
          · simpa using hC
        have hγ_le : |M.discount t s a (nextState k)| ≤ ΓH :=
          (abs_of_nonneg (hγ t s a (nextState k))).trans_le
            (discount_le_maxDiscountHorizon M t.isLt s a (nextState k))
        have htd : |M.reward t s a (nextState k) + M.discount t s a (nextState k) * vNext| ≤
            R_B + ΓH * C := (abs_add_le _ _).trans (add_le_add (hr _ _ _ _)
          (by rw [abs_mul]; exact mul_le_mul hγ_le hnext (abs_nonneg _) hΓH))
        calc |Qk (t, s) a i 0 + α k * (M.reward t s a (nextState k) +
              M.discount t s a (nextState k) * vNext - Qk (t, s) a i 0)|
            = |(1 - α k) * Qk (t, s) a i 0 + α k * (M.reward t s a (nextState k) +
                M.discount t s a (nextState k) * vNext)| := by ring_nf
          _ ≤ (1 - α k) * |Qk (t, s) a i 0| + α k * |M.reward t s a (nextState k) +
                M.discount t s a (nextState k) * vNext| :=
              (abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul, abs_of_nonneg h1mα]) (by rw [abs_mul, abs_of_nonneg hα0]))
          _ ≤ (1 - α k) * (C + R_B + ΓH * C) + α k * (C + R_B + ΓH * C) :=
              add_le_add (mul_le_mul_of_nonneg_left
                ((ih (t, s) a i 0).trans (by linarith [hR, mul_nonneg hΓH hC])) h1mα)
                (mul_le_mul_of_nonneg_left (htd.trans (by linarith)) hα0)
          _ = C + R_B + ΓH * C := by ring
      · rw [genQStep_apply_succ M f _ _ _ _ _ _ _ (Nat.pos_of_ne_zero h0)]
        exact (ih (t, s) a i _).trans (by linarith [mul_nonneg hΓH hC])
    · rw [genQStep_apply_of_ne M f _ _ _ _ hne j]
      exact (ih ts a i j).trans (by linarith [mul_nonneg hΓH hC])

private lemma stronglyMeasurable_genQTrajectory [Finite S] [DecidableEq S] [Fintype A]
    [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] (M : NVMDP S A)
    {f : Fin n → QTensor A n l → ℝ} (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (k : ℕ) ts a i j :
    StronglyMeasurable[ℱ k] (fun ω ↦ genQTrajectory M f (fun m ↦ upd m ω)
      (fun m ↦ nextState m ω) (fun m ↦ α m ω) k ts a i j) := by
  let _ : Fintype S := Fintype.ofFinite S
  induction k generalizing ts a i j with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hstep : ∀ u s', StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ genQStep M f
        (genQTrajectory M f (fun m ↦ upd m ω) (fun m ↦ nextState m ω) (fun m ↦ α m ω) k)
        u s' (α k ω) ts a i j) := by
      intro u s'; dsimp only [genQStep]; split_ifs with heq h0 h
      · have hten : Measurable[ℱ (k + 1)] (fun ω : Ω ↦ (fun a' i' j' ↦ genQTrajectory M f
            (fun m ↦ upd m ω) (fun m ↦ nextState m ω) (fun m ↦ α m ω) k
            (⟨(u.1.1 : ℕ) + 1, h⟩, s') a' i' j' : QTensor A n l)) := by
          let _ := ℱ (k + 1)
          exact Measurable.of_eval fun a' ↦ Measurable.of_eval fun i' ↦ Measurable.of_eval fun j' ↦
            ((ih _ a' i' j').mono (ℱ.mono (Nat.le_succ k))).measurable
        have hval := ((continuous_of_isNonexpansiveQAgg (hf_lip u.2.2)).measurable.comp
          hten).stronglyMeasurable
        exact ((ih ts a i 0).mono (ℱ.mono (Nat.le_succ k))).add
          (((hα_meas k).mono (ℱ.mono (Nat.le_succ k))).mul
            ((stronglyMeasurable_const.add (stronglyMeasurable_const.mul hval)).sub
              ((ih ts a i 0).mono (ℱ.mono (Nat.le_succ k)))))
      · exact ((ih ts a i 0).mono (ℱ.mono (Nat.le_succ k))).add
          (((hα_meas k).mono (ℱ.mono (Nat.le_succ k))).mul
            (stronglyMeasurable_const.sub ((ih ts a i 0).mono (ℱ.mono (Nat.le_succ k)))))
      · exact (ih ts a i _).mono (ℱ.mono (Nat.le_succ k))
      · exact (ih ts a i j).mono (ℱ.mono (Nat.le_succ k))
    have hdecomp : (fun ω ↦ genQTrajectory M f (fun m ↦ upd m ω) (fun m ↦ nextState m ω)
          (fun m ↦ α m ω) (k + 1) ts a i j) =
        ∑ u : (Fin H × S) × A × Fin n, ∑ s' : S,
          ({ω' | upd k ω' = u ∧ nextState k ω' = s'}).indicator (fun ω' ↦ genQStep M f
            (genQTrajectory M f (fun m ↦ upd m ω') (fun m ↦ nextState m ω')
              (fun m ↦ α m ω') k) u s' (α k ω') ts a i j) := by
      ext ω; simp only [Finset.sum_apply, genQTrajectory_succ]
      rw [Finset.sum_eq_single_of_mem (upd k ω) (Finset.mem_univ _) (fun u _ hne ↦
        Finset.sum_eq_zero fun s' _ ↦ by simp [Set.indicator_of_notMem, hne.symm]),
        Finset.sum_eq_single_of_mem (nextState k ω) (Finset.mem_univ _) (fun s' _ hne ↦ by
          simp [Set.indicator_of_notMem, hne.symm])]; simp
    rw [hdecomp]; exact Finset.stronglyMeasurable_sum _ fun u _ ↦ Finset.stronglyMeasurable_sum _
      fun s' _ ↦ (hstep u s').indicator
        ((ℱ.mono (Nat.le_succ k) _ (hupd_meas k u)).inter (hnext_meas k s'))

private noncomputable def scaledGenQNoise [Fintype S]
    {n l H : ℕ} (M : NVMDP S A) (η : ℝ) (f : Fin n → QTensor A n l → ℝ)
    (Q : GenQState S A n l H) (idx : (Fin H × S) × A × Fin n) (s' : S) : ℝ :=
  let t := idx.1.1; let s := idx.1.2; let a := idx.2.1; let i := idx.2.2
  η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a) +
    if h : (t : ℕ) + 1 < H then
      (M.discount t s a s' / η) * scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
        (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s') a' i' j') -
      ∑ s'' : S, (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
        scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')
    else 0

private lemma sum_transition_scaledGenQNoise [Fintype S]
    {n l H : ℕ} (M : NVMDP S A) (η : ℝ) (f : Fin n → QTensor A n l → ℝ)
    (Q : GenQState S A n l H) (idx : (Fin H × S) × A × Fin n) :
    ∑ s' : S,
      (M.transition idx.1.1 idx.1.2 idx.2.1 s').toReal * scaledGenQNoise M η f Q idx s' = 0 := by
  rcases idx with ⟨⟨t, s⟩, a, i⟩; dsimp [scaledGenQNoise]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ s' : S, (M.transition t s a s').toReal *
      (η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a)) = 0 := by
    have hrew : ∀ s' : S, (M.transition t s a s').toReal *
        (η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a)) =
        η ^ (t : ℕ) * ((M.transition t s a s').toReal * M.reward t s a s') -
          η ^ (t : ℕ) * avgReward M t s a * (M.transition t s a s').toReal := fun s' ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← avgReward_eq_sum,
      pmf_sum_toReal_eq_one', mul_one, sub_self]
  rw [hsum1, zero_add]; split_ifs with h
  · simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [← Finset.sum_mul, pmf_sum_toReal_eq_one', one_mul, sub_self]
  · simp

private lemma scaledGenQNoise_sq_le [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hr_le : ∀ t s a s', |M.reward t s a s'| ≤ R_B) {η : ℝ} (hη : 0 < η) (hη_ge1 : 1 ≤ η)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) (Q : GenQState S A n l H)
    (idx : (Fin H × S) × A × Fin n) (s' : S) :
    scaledGenQNoise M η f Q idx s' ^ 2 ≤
      2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * (maxDiscountHorizon M H / η)) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty
          (fun p : ((Fin H × S) × A × Fin n) × Fin l ↦
            (η ^ (p.1.1.1 : ℕ) * Q p.1.1 p.1.2.1 p.1.2.2 p.2) ^ 2) := by
  rcases idx with ⟨⟨t, s⟩, a, i⟩; let β : ℝ := maxDiscountHorizon M H / η
  have hβ_nn : 0 ≤ β := div_nonneg (maxDiscountHorizon_nonneg hγ H) hη.le
  let fSq := fun p : ((Fin H × S) × A × Fin n) × Fin l ↦
    (η ^ (p.1.1.1 : ℕ) * Q p.1.1 p.1.2.1 p.1.2.2 p.2) ^ 2
  let supQ : ℝ := Finset.univ.sup' Finset.univ_nonempty fSq
  have hsupQ_nn : 0 ≤ supQ := (sq_nonneg _).trans
    (Finset.le_sup' fSq (Finset.mem_univ (((t, s), a, i), 0)))
  have hr_avg : |avgReward M t s a| ≤ R_B := by
    rw [avgReward_eq_sum]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s'' _ ↦ ?_)).trans_eq
      (by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one' (M.transition t s a), one_mul])
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hr_le _ _ _ _) ENNReal.toReal_nonneg
  have hw1 : |η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a)| ≤ 2 * η ^ (H - 1) * R_B := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hη.le _)]
    have hdiff : |M.reward t s a s' - avgReward M t s a| ≤ 2 * R_B :=
      (abs_sub _ _).trans (by linarith [hr_le t s a s'])
    exact (mul_le_mul (pow_le_pow_right₀ hη_ge1 (Nat.le_sub_one_of_lt t.isLt)) hdiff
      (abs_nonneg _) (pow_nonneg hη.le _)).trans_eq (by ring)
  have hw1_sq : (η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a)) ^ 2 ≤
      (2 * η ^ (H - 1) * R_B) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
  dsimp [scaledGenQNoise]; split_ifs with h
  · let fAbs := fun p : ((Fin H × S) × A × Fin n) × Fin l ↦
      |η ^ (p.1.1.1 : ℕ) * Q p.1.1 p.1.2.1 p.1.2.2 p.2|
    let M_abs : ℝ := Finset.univ.sup' Finset.univ_nonempty fAbs
    have hM_sq : M_abs ^ 2 ≤ supQ := by
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fAbs
      dsimp [M_abs]; rw [hp₀, sq_abs]; exact Finset.le_sup' fSq (Finset.mem_univ p₀)
    have hterm_le : ∀ s'' : S, |(M.discount t s a s'' / η) * scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')| ≤ β * M_abs := by
      intro s''; rw [abs_mul, abs_of_nonneg (div_nonneg (hγ t s a s'') hη.le)]
      refine mul_le_mul (div_le_div_of_nonneg_right
        (discount_le_maxDiscountHorizon M t.isLt s a s'') hη.le) ?_ (abs_nonneg _) hβ_nn
      refine (abs_scaleQAgg_le (pow_pos hη ((t : ℕ) + 1)) (hf_max i) (hf_lip i) _).trans ?_
      rw [tensorMaxAbs_le_iff]; intro a' i' j'
      exact Finset.le_sup' fAbs (Finset.mem_univ (((⟨(t : ℕ) + 1, h⟩, s''), a', i'), j'))
    set T1 : ℝ := η ^ (t : ℕ) * (M.reward t s a s' - avgReward M t s a)
    set T2 : ℝ := (M.discount t s a s' / η) * scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
        (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s') a' i' j') -
      ∑ s'' : S, (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
        scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')
    have hsum_le : |∑ s'' : S, (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
        scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')| ≤ β * M_abs := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s'' _ ↦ ?_)).trans_eq
        (by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one' (M.transition t s a), one_mul])
      rw [mul_assoc, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hterm_le s'') ENNReal.toReal_nonneg
    have hT2_sq : T2 ^ 2 ≤ (2 * β) ^ 2 * supQ := by
      have hT2_abs : |T2| ≤ 2 * β * M_abs :=
        ((abs_sub _ _).trans (add_le_add (hterm_le s') hsum_le)).trans_eq (by ring)
      exact (sq_abs T2).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hT2_abs 2).trans
        ((by ring : (2 * β * M_abs) ^ 2 = (2 * β) ^ 2 * M_abs ^ 2).trans_le
          (mul_le_mul_of_nonneg_left hM_sq (sq_nonneg _))))
    have htot : (T1 + T2) ^ 2 ≤ 2 * T1 ^ 2 + 2 * T2 ^ 2 := by nlinarith [sq_nonneg (T1 - T2)]
    change (T1 + T2) ^ 2 ≤ 2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * β) ^ 2 * supQ; nlinarith
  · rw [add_zero]; have hB_nn : 0 ≤ 2 * (2 * β) ^ 2 * supQ := by positivity
    nlinarith

private lemma stronglyMeasurable_scaledGenQNoise [Fintype S] [Fintype A] [Nonempty A]
    {n l H : ℕ} [NeZero n] [NeZero l] (M : NVMDP S A) {η : ℝ} (hη : 0 < η)
    {f : Fin n → QTensor A n l → ℝ} (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    {Ω : Type*} {_mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω} {Q : Ω → GenQState S A n l H}
    (hQ_meas : ∀ ts a i j, StronglyMeasurable[m] (fun ω ↦ Q ω ts a i j))
    (idx : (Fin H × S) × A × Fin n) (s' : S) :
    StronglyMeasurable[m] (fun ω ↦ scaledGenQNoise M η f (Q ω) idx s') := by
  rcases idx with ⟨⟨t, s⟩, a, i⟩; dsimp [scaledGenQNoise]; refine stronglyMeasurable_const.add ?_
  split_ifs with h
  · have hcont := continuous_of_isNonexpansiveQAgg
      (isNonexpansiveQAgg_scaleQAgg (pow_pos hη ((t : ℕ) + 1)) (hf_lip i))
    have hval : ∀ s'' : S, StronglyMeasurable[m] (fun ω ↦ scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q ω (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')) := fun s'' ↦
      (hcont.measurable.comp (Measurable.of_eval fun a' ↦ Measurable.of_eval fun i' ↦
        Measurable.of_eval fun j' ↦
          (measurable_const.mul (hQ_meas _ a' i' j').measurable))).stronglyMeasurable
    have heq : (fun ω ↦ ∑ s'' : S, (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
        scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q ω (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')) =
        ∑ s'' : S, fun ω ↦ (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
          scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
            (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) * Q ω (⟨(t : ℕ) + 1, h⟩, s'') a' i' j') := by
      ext ω; simp [Finset.sum_apply]
    exact (stronglyMeasurable_const.mul (hval s')).sub
      (heq ▸ Finset.stronglyMeasurable_sum Finset.univ fun s'' _ ↦
        stronglyMeasurable_const.mul (hval s''))
  · exact stronglyMeasurable_const

private lemma condExp_eval_nextState {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} [Fintype S] {H n : ℕ} {M : NVMDP S A}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S}
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal)
    (k : ℕ) (Φ : Ω → S → ℝ) (hΦ_meas : ∀ s', StronglyMeasurable[ℱ k] (fun ω ↦ Φ ω s'))
    (hΦ_bdd : ∀ s', ∃ C : ℝ, ∀ ω, |Φ ω s'| ≤ C) :
    μ[fun ω ↦ Φ ω (nextState k ω) | ℱ k] =ᵐ[μ] fun ω ↦ ∑ s' : S,
      (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal * Φ ω s' := by
  classical
  let term : S → Ω → ℝ :=
    fun s' ↦ (fun ω ↦ Φ ω s') * ({ω' | nextState k ω' = s'}.indicator (fun _ ↦ (1 : ℝ)))
  have hsum_eq : (fun ω ↦ Φ ω (nextState k ω)) = ∑ s' : S, term s' := by
    ext ω; simp only [Finset.sum_apply, Pi.mul_apply, term]
    rw [Finset.sum_eq_single_of_mem (nextState k ω) (Finset.mem_univ _)
      (fun s' _ hne ↦ by simp [Set.indicator_of_notMem, hne.symm])]
    simp
  have hterm_int : ∀ s' : S, Integrable (term s') μ := fun s' ↦ by
    obtain ⟨C, hC⟩ := hΦ_bdd s'
    refine Integrable.of_bound ((((hΦ_meas s').mono (ℱ.mono (Nat.le_succ k))).mul
        (stronglyMeasurable_const.indicator (hnext_meas k s'))).mono
        (ℱ.le (k + 1))).aestronglyMeasurable (max C 0) (ae_of_all _ fun ω ↦ by
      dsimp [term]; rw [abs_mul, Set.indicator_apply]
      by_cases h : nextState k ω = s' <;> simp [h, (hC ω).trans (le_max_left C 0)])
  have hterm_ce : ∀ s' : S, μ[term s' | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal * Φ ω s' := by
    intro s'
    have hind_int : Integrable ({ω' | nextState k ω' = s'}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      Integrable.of_bound ((stronglyMeasurable_const.indicator (hnext_meas k s')).mono
        (ℱ.le (k + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Set.indicator_apply]; by_cases h : nextState k ω = s' <;> simp [h])
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hΦ_meas s') (hterm_int s') hind_int,
      hnext_cond k s'] with ω hp hc
    dsimp only [term]; rw [hp, Pi.mul_apply, hc, mul_comm]
  rw [hsum_eq]; filter_upwards [condExp_finsetSum (fun s' _ ↦ hterm_int s') (ℱ k),
    ae_all_iff.mpr hterm_ce] with ω hsum hterms
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun s' _ ↦ hterms s'

private lemma genQ_scaled_rec [Fintype S] [DecidableEq S] [DecidableEq A]
    {n l H : ℕ} [NeZero l] (M : NVMDP S A) {η : ℝ} (hη : 0 < η)
    (f : Fin n → QTensor A n l → ℝ) (upd : ℕ → (Fin H × S) × A × Fin n) (nextState : ℕ → S)
    (α : ℕ → ℝ) (k : ℕ) (idx : (Fin H × S) × A × Fin n) :
    η ^ (idx.1.1 : ℕ) * genQTrajectory M f upd nextState α (k + 1) idx.1 idx.2.1 idx.2.2 0 =
      η ^ (idx.1.1 : ℕ) * genQTrajectory M f upd nextState α k idx.1 idx.2.1 idx.2.2 0 +
        (if upd k = idx then α k else 0) * (scaledGenQOperator M H η f idx
          (ProbabilityTheory.delayedAsyncMatrix
            (fun m u ↦ η ^ (u.1.1 : ℕ) * genQTrajectory M f upd nextState α m u.1 u.2.1 u.2.2 0)
            (fun _ u j ↦ bufferDelay upd k u j) idx) -
          η ^ (idx.1.1 : ℕ) * genQTrajectory M f upd nextState α k idx.1 idx.2.1 idx.2.2 0 +
          (if upd k = idx then
            scaledGenQNoise M η f (genQTrajectory M f upd nextState α k) idx (nextState k)
          else 0)) := by
  split_ifs with heq
  · subst heq; rcases hupd : upd k with ⟨⟨t, s⟩, a, i⟩; dsimp only
    rw [genQTrajectory_succ, hupd, genQStep_apply_zero]
    have hnoise_eq : ∀ (h : (t : ℕ) + 1 < H) (s' : S), scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ η ^ ((t : ℕ) + 1) *
            genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, s') a' i' j') =
        η ^ ((t : ℕ) + 1) * f i (fun a' i' j' ↦
          genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, s') a' i' j') := by
      intro h s'; rw [scaleQAgg_apply]; congr 2; ext a' i' j'
      simp [inv_mul_cancel_left₀ (pow_pos hη ((t : ℕ) + 1)).ne']
    have hmat_eq : ∀ (h : (t : ℕ) + 1 < H) (s' : S), scaleQAgg (η ^ ((t : ℕ) + 1)) (f i)
          (fun a' i' j' ↦ ProbabilityTheory.delayedAsyncMatrix
            (fun m u ↦ η ^ (u.1.1 : ℕ) * genQTrajectory M f upd nextState α m u.1 u.2.1 u.2.2 0)
            (fun _ u j ↦ bufferDelay upd k u j)
            ((t, s), a, i) ((⟨(t : ℕ) + 1, h⟩, s'), a', i') j') =
        η ^ ((t : ℕ) + 1) * f i (fun a' i' j' ↦
          genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, s') a' i' j') := by
      intro h s'; rw [← hnoise_eq h s']; congr 2; ext a' i' j'
      simp only [ProbabilityTheory.delayedAsyncMatrix_apply]
      have hq := genQTrajectory_apply_eq_zero M f upd nextState α k
        ((⟨(t : ℕ) + 1, h⟩, s'), a', i') j'
      dsimp only at hq; rw [← hq]
    dsimp only [scaledGenQOperator, scaledGenQNoise]; split_ifs with h
    · simp_rw [hmat_eq h, hnoise_eq h]
      have hterm : ∀ s'' : S, (M.transition t s a s'').toReal * (M.discount t s a s'' / η) *
            (η ^ ((t : ℕ) + 1) * f i (fun a' i' j' ↦
              genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, s'') a' i' j')) =
          η ^ (t : ℕ) * ((M.transition t s a s'').toReal * (M.discount t s a s'' *
            f i (fun a' i' j' ↦
              genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, s'') a' i' j'))) := by
        intro s''; rw [pow_succ]; field_simp [hη.ne']
      have hterm0 : (M.discount t s a (nextState k) / η) *
            (η ^ ((t : ℕ) + 1) * f i (fun a' i' j' ↦
              genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, nextState k) a' i' j')) =
          η ^ (t : ℕ) * (M.discount t s a (nextState k) * f i (fun a' i' j' ↦
            genQTrajectory M f upd nextState α k (⟨(t : ℕ) + 1, h⟩, nextState k) a' i' j')) := by
        rw [pow_succ]; field_simp [hη.ne']
      simp_rw [hterm, ← Finset.mul_sum]; rw [hterm0]; ring
    · ring
  · rw [genQTrajectory_succ, genQStep_apply_of_ne M f _ _ _ _ (Ne.symm heq) 0]; ring

private lemma bufferDelay_succ {ι : Type*} [DecidableEq ι] {l : ℕ} (upd : ℕ → ι) (k : ℕ) (u : ι)
    (j : Fin l) : bufferDelay upd (k + 1) u j = if upd k = u then if (j : ℕ) = 0 then k + 1
      else bufferDelay upd k u ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
    else bufferDelay upd k u j := by simp [bufferDelay]

private lemma measurable_bufferDelay {ι : Type*} [DecidableEq ι] {l : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {upd : ℕ → Ω → ι}
    (hupd_meas : ∀ k u, MeasurableSet[ℱ k] {ω | upd k ω = u}) (k : ℕ) (u : ι) (j : Fin l) :
    Measurable[ℱ k] (fun ω ↦ bufferDelay (fun m ↦ upd m ω) k u j) := by
  induction k generalizing j with
  | zero => exact @measurable_const _ _ _ (ℱ 0) _
  | succ k ih =>
    intro B hB
    change MeasurableSet[ℱ (k + 1)] {ω | bufferDelay (fun m ↦ upd m ω) (k + 1) u j ∈ B}
    let prev : Ω → ℕ := if (j : ℕ) = 0 then fun _ ↦ k + 1
      else fun ω ↦ bufferDelay (fun m ↦ upd m ω) k u ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩
    have hprev : MeasurableSet[ℱ (k + 1)] {ω | prev ω ∈ B} := by
      dsimp [prev]; split_ifs with h0
      · exact MeasurableSet.const _
      · exact ℱ.mono (Nat.le_succ k) _ (ih ⟨(j : ℕ) - 1, Nat.sub_lt_of_lt j.isLt⟩ hB)
    have hd : {ω | bufferDelay (fun m ↦ upd m ω) (k + 1) u j ∈ B} =
        ({ω | upd k ω = u} ∩ {ω | prev ω ∈ B}) ∪
          ({ω | upd k ω ≠ u} ∩ {ω | bufferDelay (fun m ↦ upd m ω) k u j ∈ B}) := by
      ext ω; simp only [bufferDelay_succ, prev, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_inter_iff, ne_eq]; split_ifs <;> tauto
    rw [hd]; exact ((ℱ.mono (Nat.le_succ k) _ (hupd_meas k u)).inter hprev).union
      ((ℱ.mono (Nat.le_succ k) _ (hupd_meas k u)).compl.inter
        (ℱ.mono (Nat.le_succ k) _ (ih j hB)))

private lemma scaledGenQNoise_det_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A} (hγ : HasNonnegDiscount M)
    {R_B : ℝ} (hr_le : ∀ t s a s', |M.reward t s a s'| ≤ R_B) {η : ℝ} (hη : 0 < η) (hη_ge1 : 1 ≤ η)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) {Ω : Type*} {Q : Ω → GenQState S A n l H}
    (hQ_bnd : ∃ C : ℝ, ∀ ω ts a i j, |Q ω ts a i j| ≤ C)
    (idx : (Fin H × S) × A × Fin n) (s' : S) :
    ∃ C : ℝ, ∀ ω, |scaledGenQNoise M η f (Q ω) idx s'| ≤ C := by
  obtain ⟨C_Q, hCQ⟩ := hQ_bnd
  let β : ℝ := maxDiscountHorizon M H / η; let M_x : ℝ := max 1 (η ^ (H - 1) * max C_Q 0)
  refine ⟨Real.sqrt (2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * β) ^ 2 * M_x ^ 2) + 1, fun ω ↦ ?_⟩
  have hsq := scaledGenQNoise_sq_le hγ hr_le hη hη_ge1 hf_max hf_lip (Q ω) idx s'
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun p : ((Fin H × S) × A × Fin n) × Fin l ↦
      (η ^ (p.1.1.1 : ℕ) * Q ω p.1.1 p.1.2.1 p.1.2.2 p.2) ^ 2) ≤ M_x ^ 2 := by
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have h1 : |η ^ (p.1.1.1 : ℕ) * Q ω p.1.1 p.1.2.1 p.1.2.2 p.2| ≤ M_x := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hη.le _)]
      exact (mul_le_mul (pow_le_pow_right₀ hη_ge1 (Nat.le_sub_one_of_lt p.1.1.1.isLt))
        ((hCQ ω _ _ _ _).trans (le_max_left _ _)) (abs_nonneg _) (pow_nonneg hη.le _)).trans
        (le_max_right _ _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq' : scaledGenQNoise M η f (Q ω) idx s' ^ 2 ≤
      2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * β) ^ 2 * M_x ^ 2 := by
    have hB_nn : 0 ≤ 2 * (2 * β) ^ 2 := by positivity
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]; linarith [Real.sqrt_le_sqrt hsq']

private lemma stronglyMeasurable_w_eff [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] (M : NVMDP S A) {η : ℝ} (hη : 0 < η)
    {f : Fin n → QTensor A n l → ℝ} (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {upd : ℕ → Ω → (Fin H × S) × A × Fin n} {nextState : ℕ → Ω → S}
    {Q : ℕ → Ω → GenQState S A n l H}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hQ_meas : ∀ k ts a i j, StronglyMeasurable[ℱ k] (fun ω ↦ Q k ω ts a i j))
    (k : ℕ) (idx : (Fin H × S) × A × Fin n) : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ if upd k ω = idx then scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) := by
  have heq : (fun ω ↦ if upd k ω = idx then
        scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) =
      ∑ s' : S, ({ω' | upd k ω' = idx ∧ nextState k ω' = s'}).indicator
        (fun ω' ↦ scaledGenQNoise M η f (Q k ω') idx s') := by
    ext ω; simp only [Finset.sum_apply]; by_cases hupd : upd k ω = idx
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hupd h, Finset.sum_eq_single_of_mem (nextState k ω)
        (Finset.mem_univ _) (fun s' _ hne ↦ by simp [Set.indicator_of_notMem, hne.symm])]
      simp [hupd]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hupd]
      exact (Finset.sum_eq_zero fun s' _ ↦ by simp [Set.indicator_of_notMem, hupd]).symm
  rw [heq]; exact Finset.stronglyMeasurable_sum _ fun s' _ ↦
    ((stronglyMeasurable_scaledGenQNoise (_mΩ := mΩ) M hη hf_lip (hQ_meas k) idx s').mono
      (ℱ.mono (Nat.le_succ k))).indicator
      ((ℱ.mono (Nat.le_succ k) _ (hupd_meas k idx)).inter (hnext_meas k s'))

private lemma scaledGenQNoise_sq_le_history [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) {R_B : ℝ}
    (hr_le : ∀ t s a s', |M.reward t s a s'| ≤ R_B) {η : ℝ} (hη : 0 < η) (hη_ge1 : 1 ≤ η)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) {upd : ℕ → (Fin H × S) × A × Fin n}
    {Q : ℕ → GenQState S A n l H} (hQ_lag : ∀ k (u : (Fin H × S) × A × Fin n) (j : Fin l),
      Q k u.1 u.2.1 u.2.2 j = Q (bufferDelay upd k u j) u.1 u.2.1 u.2.2 0)
    (k : ℕ) (idx : (Fin H × S) × A × Fin n) (s' : S) :
    scaledGenQNoise M η f (Q k) idx s' ^ 2 ≤
      2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * (maxDiscountHorizon M H / η)) ^ 2 *
        (Finset.Iic k).sup' Finset.nonempty_Iic
          (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty
            (fun u : (Fin H × S) × A × Fin n ↦
              |η ^ (u.1.1 : ℕ) * Q m u.1 u.2.1 u.2.2 0|)) ^ 2) := by
  let g_u (m : ℕ) (u : (Fin H × S) × A × Fin n) : ℝ := |η ^ (u.1.1 : ℕ) * Q m u.1 u.2.1 u.2.2 0|
  let g_m (m : ℕ) : ℝ := (Finset.univ.sup' Finset.univ_nonempty (g_u m)) ^ 2
  refine (scaledGenQNoise_sq_le hγ hr_le hη hη_ge1 hf_max hf_lip (Q k) idx s').trans ?_
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun p _ ↦ ?_)
    (by positivity)) _
  have hsq : (η ^ (p.1.1.1 : ℕ) * Q k p.1.1 p.1.2.1 p.1.2.2 p.2) ^ 2 =
      g_u (bufferDelay upd k p.1 p.2) p.1 ^ 2 := by dsimp [g_u]; rw [sq_abs, hQ_lag k p.1 p.2]
  rw [hsq]; exact (pow_le_pow_left₀ (abs_nonneg _)
    (Finset.le_sup' (g_u (bufferDelay upd k p.1 p.2)) (Finset.mem_univ p.1)) 2).trans
    (Finset.le_sup' g_m (Finset.mem_Iic.mpr (bufferDelay_le upd k p.1 p.2)))

private lemma w_eff_martingale_props [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
    [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) {R_B : ℝ} (hr_le : ∀ t s a s', |M.reward t s a s'| ≤ R_B)
    {η : ℝ} (hη : 0 < η) (hη_ge1 : 1 ≤ η) {f : Fin n → QTensor A n l → ℝ}
    (hf_max : ∀ i, IsMaxQPreserving (f i)) (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {upd : ℕ → Ω → (Fin H × S) × A × Fin n}
    {nextState : ℕ → Ω → S} {Q : ℕ → Ω → GenQState S A n l H}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hQ_meas : ∀ k ts a i j, StronglyMeasurable[ℱ k] (fun ω ↦ Q k ω ts a i j))
    (hQ_bnd : ∀ k, ∃ C : ℝ, ∀ ω ts a i j, |Q k ω ts a i j| ≤ C)
    (hQ_lag : ∀ k ω (u : (Fin H × S) × A × Fin n) (j : Fin l),
      Q k ω u.1 u.2.1 u.2.2 j = Q (bufferDelay (fun r ↦ upd r ω) k u j) ω u.1 u.2.1 u.2.2 0)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal)
    (k : ℕ) (idx : (Fin H × S) × A × Fin n) :
    MemLp (fun ω ↦ if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) 2 μ ∧
    (μ[fun ω ↦ if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0 | ℱ k] =ᵐ[μ] 0) ∧
    (μ[fun ω ↦ (if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
        2 * (2 * η ^ (H - 1) * R_B) ^ 2 + 2 * (2 * (maxDiscountHorizon M H / η)) ^ 2 *
          (Finset.Iic k).sup' Finset.nonempty_Iic
            (fun m ↦ (Finset.univ.sup' Finset.univ_nonempty
              (fun u : (Fin H × S) × A × Fin n ↦
                |η ^ (u.1.1 : ℕ) * Q m ω u.1 u.2.1 u.2.2 0|)) ^ 2)) := by
  choose C_s hCs using scaledGenQNoise_det_bound hγ hr_le hη hη_ge1 hf_max hf_lip (hQ_bnd k) idx
  let C := Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ max (C_s s') 0)
  have hC_nn : 0 ≤ C := (le_max_right _ _).trans
    (Finset.le_sup' (fun s' ↦ max (C_s s') 0) (Finset.mem_univ (Classical.arbitrary S)))
  have hw_sm := stronglyMeasurable_w_eff M hη hf_lip hupd_meas hnext_meas hQ_meas k idx
  have hwat_bnd : ∀ ω, |scaledGenQNoise M η f (Q k ω) idx (nextState k ω)| ≤ C := fun ω ↦
    (hCs _ ω).trans ((le_max_left _ _).trans
      (Finset.le_sup' (fun s'' ↦ max (C_s s'') 0) (Finset.mem_univ _)))
  have hmem : MemLp (fun ω ↦ if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) 2 μ :=
    MemLp.of_bound (hw_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; split_ifs
      · exact hwat_bnd ω
      · simpa using hC_nn)
  have hwat_sm : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ scaledGenQNoise M η f (Q k ω) idx (nextState k ω)) := by
    have heq : (fun ω ↦ scaledGenQNoise M η f (Q k ω) idx (nextState k ω)) =
        ∑ s' : S, ({ω' | nextState k ω' = s'}).indicator
          (fun ω' ↦ scaledGenQNoise M η f (Q k ω') idx s') := by
      ext ω; simp only [Finset.sum_apply]; rw [Finset.sum_eq_single_of_mem (nextState k ω)
        (Finset.mem_univ _) (fun s' _ hne ↦ by simp [Set.indicator_of_notMem, hne.symm])]
      simp
    rw [heq]; exact Finset.stronglyMeasurable_sum _ fun s' _ ↦
      ((stronglyMeasurable_scaledGenQNoise (_mΩ := mΩ) M hη hf_lip (hQ_meas k) idx s').mono
        (ℱ.mono (Nat.le_succ k))).indicator (hnext_meas k s')
  have hwat_int : Integrable (fun ω ↦ scaledGenQNoise M η f (Q k ω) idx (nextState k ω)) μ :=
    Integrable.of_bound (hwat_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hwat_bnd ω)
  have heq_ind : (fun ω ↦ if upd k ω = idx then
        scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) =
      ({ω' | upd k ω' = idx}.indicator (fun _ ↦ (1 : ℝ))) *
        (fun ω ↦ scaledGenQNoise M η f (Q k ω) idx (nextState k ω)) := by
    ext ω; simp [Set.indicator_apply]
  have hce0 : μ[fun ω ↦ if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0 | ℱ k] =ᵐ[μ] 0 := by
    have hw_int := (hmem.integrable one_le_two).congr (ae_of_all _ fun ω ↦ congrFun heq_ind ω)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.indicator (hupd_meas k idx)) hw_int hwat_int
    have hce_at := condExp_eval_nextState hnext_meas hnext_cond k
      (fun ω s' ↦ scaledGenQNoise M η f (Q k ω) idx s')
      (stronglyMeasurable_scaledGenQNoise (_mΩ := mΩ) M hη hf_lip (hQ_meas k) idx)
      (scaledGenQNoise_det_bound hγ hr_le hη hη_ge1 hf_max hf_lip (hQ_bnd k) idx)
    filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun heq_ind ω),
      hpull, hce_at] with ω h1 h2 h3
    rw [Pi.zero_apply, h1, h2, Pi.mul_apply, h3, Set.indicator_apply]
    split_ifs with hupd
    · rw [one_mul, hupd]; exact sum_transition_scaledGenQNoise M η f _ idx
    · simp
  have hsq_le : ∀ ω, (if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) ^ 2 ≤
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) ^ 2 := fun ω ↦ by
    by_cases h : upd k ω = idx <;> simp [h, sq_nonneg]
  have hsq_int : Integrable (fun ω ↦ scaledGenQNoise M η f (Q k ω) idx (nextState k ω) ^ 2) μ :=
    Integrable.of_bound ((hwat_sm.pow 2).mono (ℱ.le (k + 1))).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hwat_bnd ω) 2)
  have hw_sq_int : Integrable (fun ω ↦ (if upd k ω = idx then
      scaledGenQNoise M η f (Q k ω) idx (nextState k ω) else 0) ^ 2) μ :=
    hsq_int.mono' ((hw_sm.pow 2).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_sq]; exact hsq_le ω)
  have hce_sq := condExp_eval_nextState hnext_meas hnext_cond k
    (fun ω s' ↦ scaledGenQNoise M η f (Q k ω) idx s' ^ 2)
    (fun s' ↦ (stronglyMeasurable_scaledGenQNoise (_mΩ := mΩ) M hη hf_lip (hQ_meas k) idx s').pow 2)
    (fun s' ↦ ⟨C ^ 2, fun ω ↦ by
      rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((hCs s' ω).trans ((le_max_left _ _).trans
          (Finset.le_sup' (fun s'' ↦ max (C_s s'') 0) (Finset.mem_univ s')))) 2⟩)
  refine ⟨hmem, hce0, ?_⟩
  filter_upwards [condExp_mono hw_sq_int hsq_int (ae_of_all _ hsq_le), hce_sq] with ω hm hc
  refine hm.trans (hc.le.trans ?_)
  calc ∑ s' : S, (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal *
        scaledGenQNoise M η f (Q k ω) idx s' ^ 2
      ≤ ∑ s' : S, (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal * _ :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (scaledGenQNoise_sq_le_history hγ hr_le hη hη_ge1 hf_max hf_lip
            (fun r u j ↦ hQ_lag r ω u j) k idx s') ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one', one_mul]

/-- **Theorem 3.3**: Almost-sure convergence of Generalized
Q-learning in NVMDPs (Algorithm 4) to $\hat{Q}^*_t(s, a)$. -/
theorem genQLearning_ae_tendsto [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
    [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) {f : Fin n → QTensor A n l → ℝ}
    (hf_max : ∀ i, IsMaxQPreserving (f i)) (hf_lip : ∀ i, IsNonexpansiveQAgg (f i))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {upd : ℕ → Ω → (Fin H × S) × A × Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    (hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0))
    (hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2))
    (hupd_io : ∀ idx, ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ k ≥ K, upd k ω = idx)
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (upd k ω).1.1 (upd k ω).1.2 (upd k ω).2.1 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M f (fun m ↦ upd m ω) (fun m ↦ nextState m ω)
        (fun m ↦ α m ω) k (t, s) a i j) atTop (𝓝 (dpValueIterQ M H t s a)) := by
  let η : ℝ := maxDiscountHorizon M H + 1
  have hη : 0 < η := maxDiscountHorizon_add_pos hγ H zero_lt_one
  have hη_ge1 : 1 ≤ η := by dsimp [η]; linarith [maxDiscountHorizon_nonneg hγ H]
  obtain ⟨R_B, hR_pos, hr_le⟩ := hr
  let Q : ℕ → Ω → GenQState S A n l H := fun k ω ↦
    genQTrajectory M f (fun m ↦ upd m ω) (fun m ↦ nextState m ω) (fun m ↦ α m ω) k
  have hQ_meas : ∀ k ts a i j, StronglyMeasurable[ℱ k] (fun ω ↦ Q k ω ts a i j) :=
    stronglyMeasurable_genQTrajectory M hf_lip hupd_meas hnext_meas hα_meas
  have hQ_bnd : ∀ k, ∃ C : ℝ, ∀ ω ts a i j, |Q k ω ts a i j| ≤ C := fun k ↦
    ⟨genQBoundSeq M H R_B k, fun ω ↦
      genQTrajectory_bound hγ hR_pos.le hr_le hf_max hf_lip _ _ (fun m ↦ hα_bnd m ω) k⟩
  have hw_props := w_eff_martingale_props hγ hr_le hη hη_ge1 hf_max hf_lip hupd_meas hnext_meas
    hQ_meas hQ_bnd (fun k ω u j ↦ genQTrajectory_apply_eq_zero M f _ _ _ k u j) hnext_cond
  have hmain := ProbabilityTheory.ae_tendsto_delayedAsync
    (isMaxContraction_scaledGenQOperator hγ zero_lt_one hf_max hf_lip)
    (fun k ω idx ↦ genQ_scaled_rec M hη f (fun m ↦ upd m ω) (fun m ↦ nextState m ω)
      (fun m ↦ α m ω) k idx) (fun k ω _ u j ↦ bufferDelay_le _ k u j)
    (fun _ u j ↦ by
      filter_upwards [hupd_io u] with ω hio; exact tendsto_bufferDelay_atTop _ u hio j)
    (fun k ω idx ↦ by by_cases h : upd k ω = idx <;> simp [h, hα_bnd k ω]) hα_div hα_sq
    (fun idx ↦ by
      have h0 : (fun ω : Ω ↦ η ^ (idx.1.1 : ℕ) * Q 0 ω idx.1 idx.2.1 idx.2.2 0) = fun _ ↦ 0 := by
        ext ω; simp [Q, genQTrajectory_zero]
      rw [h0]; exact stronglyMeasurable_const)
    (stronglyMeasurable_w_eff M hη hf_lip hupd_meas hnext_meas hQ_meas)
    (fun k idx ↦ by
      have heq : (fun ω ↦ if upd k ω = idx then α k ω else 0) =
          ({ω' | upd k ω' = idx}).indicator (α k) := by ext ω; simp [Set.indicator_apply]
      rw [heq]; exact (hα_meas k).indicator (hupd_meas k idx))
    (fun k _ u j ↦ measurable_bufferDelay hupd_meas k u j)
    (fun idx ↦ measurable_scaledGenQOperator M H hη hf_lip idx)
    (fun k idx ↦ (hw_props k idx).1) (fun k idx ↦ (hw_props k idx).2.1)
    (by positivity) (by positivity) (fun k idx ↦ (hw_props k idx).2.2)
  filter_upwards [hmain, ae_all_iff.mpr hupd_io] with ω hω hioω i j t s a
  have hdelay := tendsto_bufferDelay_atTop (fun m ↦ upd m ω) ((t, s), a, i) (hioω ((t, s), a, i)) j
  have hinv := (((tendsto_pi_nhds.mp hω) ((t, s), a, i)).comp hdelay).const_mul ((η ^ (t : ℕ))⁻¹)
  have hηt_ne : η ^ (t : ℕ) ≠ 0 := (pow_pos hη (t : ℕ)).ne'
  rw [inv_mul_cancel_left₀ hηt_ne] at hinv; refine hinv.congr fun k ↦ ?_
  dsimp only [Function.comp_apply, Q]; rw [← genQTrajectory_apply_eq_zero M f (fun m ↦ upd m ω)
    (fun m ↦ nextState m ω) (fun m ↦ α m ω) k ((t, s), a, i) j, inv_mul_cancel_left₀ hηt_ne]

private lemma frequently_upd_of_not_summable {ι : Type*} [DecidableEq ι] {upd : ℕ → ι} {α : ℕ → ℝ}
    {idx : ι} (hdiv : ¬ Summable (fun k ↦ if upd k = idx then α k else 0)) :
    ∀ K : ℕ, ∃ k ≥ K, upd k = idx := by
  by_contra hnot; push Not at hnot; obtain ⟨K, hK⟩ := hnot; apply hdiv
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (hK k hk)

/-- **Theorem 3.3 in visit-indexed form**: when each
`(t, s, a)` is visited at $\mathcal{F}_{\mathrm{pre}}$-stopping times $n_m(t, s, a)$ with
Robbins–Monro step sizes, pre- and post-track filtrations satisfying
$\mathcal{F}_{\mathrm{pre}, k} \le \mathcal{F}_k \le \mathcal{F}_{\mathrm{pre}, k+1}$, and
$\mathbb{P}(\mathrm{track}_k = i \mid \mathcal{F}_{\mathrm{pre}, k}) \ge p > 0$, every
track-lag entry $\hat{Q}^{(i, j)}_k(t, s, a)$ converges almost surely to $\hat{Q}^*_t(s, a)$. -/
theorem genQLearning_ae_tendsto_of_visitTimes [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A] {n l H : ℕ} [NeZero n] [NeZero l] [NeZero H]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    {f : Fin n → QTensor A n l → ℝ} (hf_max : ∀ i, IsMaxQPreserving (f i))
    (hf_lip : ∀ i, IsNonexpansiveQAgg (f i)) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ_pre ℱ : Filtration ℕ mΩ}
    (hpre_le : ∀ k, ℱ_pre k ≤ ℱ k) (hstep_le : ∀ k, ℱ k ≤ ℱ_pre (k + 1))
    {tsa : ℕ → Ω → (Fin H × S) × A} {track : ℕ → Ω → Fin n}
    {nextState : ℕ → Ω → S} {α : ℕ → Ω → ℝ}
    {visitTime : (Fin H × S) → A → ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p)
    (htsa_meas : ∀ k x, MeasurableSet[ℱ_pre k] {ω | tsa k ω = x})
    (htrack_meas : ∀ k i, MeasurableSet[ℱ k] {ω | track k ω = i})
    (hnext_meas : ∀ k s', MeasurableSet[ℱ (k + 1)] {ω | nextState k ω = s'})
    (hα_meas : ∀ k, StronglyMeasurable[ℱ_pre k] (α k)) (hα_bnd : ∀ k ω, 0 ≤ α k ω ∧ α k ω ≤ 1)
    (hvisit_meas : ∀ ts a m k, MeasurableSet[ℱ_pre k] {ω | visitTime ts a m ω = k})
    (hvisit_strict : ∀ ts a m ω, visitTime ts a m ω < visitTime ts a (m + 1) ω)
    (hvisit_hit : ∀ ts a m ω, tsa (visitTime ts a m ω) ω = (ts, a))
    (hvisit_only : ∀ ts a k ω, tsa k ω = (ts, a) → ∃ m, visitTime ts a m ω = k)
    (hα_visit_div : ∀ ts a, ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ α (visitTime ts a m ω) ω))
    (hα_visit_sq : ∀ ts a, ∀ᵐ ω ∂μ, Summable (fun m ↦ α (visitTime ts a m ω) ω ^ 2))
    (htrack_cond : ∀ k i,
      (fun _ ↦ p) ≤ᵐ[μ] μ[fun ω ↦ if track k ω = i then (1 : ℝ) else 0 | ℱ_pre k])
    (hnext_cond : ∀ k s', μ[{ω | nextState k ω = s'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
      fun ω ↦ (M.transition (tsa k ω).1.1 (tsa k ω).1.2 (tsa k ω).2 s').toReal) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin l) (t : Fin H) (s : S) (a : A),
      Tendsto (fun k ↦ genQTrajectory M f (fun m ↦ ((tsa m ω).1, (tsa m ω).2, track m ω))
        (fun m ↦ nextState m ω) (fun m ↦ α m ω) k (t, s) a i j)
        atTop (𝓝 (dpValueIterQ M H t s a)) := by
  let upd : ℕ → Ω → (Fin H × S) × A × Fin n := fun k ω ↦ ((tsa k ω).1, (tsa k ω).2, track k ω)
  have hupd_meas : ∀ k idx, MeasurableSet[ℱ k] {ω | upd k ω = idx} := by
    intro k ⟨ts, a, i⟩
    have heq : {ω | upd k ω = (ts, a, i)} = {ω | tsa k ω = (ts, a)} ∩ {ω | track k ω = i} := by
      ext ω; simp [upd, Prod.ext_iff, and_assoc]
    rw [heq]; exact (hpre_le k _ (htsa_meas k (ts, a))).inter (htrack_meas k i)
  have hα_div : ∀ idx, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ if upd k ω = idx then α k ω else 0) := by
    intro ⟨ts, a, i⟩
    have htrk := ae_not_summable_track_stepSize (ℱ := ℱ_pre) (upd := upd)
      (visitTime := visitTime ts a) (idx := (ts, a, i)) (i := i) hp (hvisit_meas ts a)
      (hvisit_strict ts a) (fun m ω htr ↦ by simp [upd, hvisit_hit ts a m ω, htr])
      hα_meas hα_bnd (fun k i' ↦ hstep_le k _ (htrack_meas k i')) (fun k ↦ htrack_cond k i)
    filter_upwards [htrk, hα_visit_div ts a] with ω hω hdiv; exact hω hdiv
  have hα_sq : ∀ idx, ∀ᵐ ω ∂μ, Summable (fun k ↦ (if upd k ω = idx then α k ω else 0) ^ 2) := by
    intro ⟨ts, a, i⟩; filter_upwards [hα_visit_sq ts a] with ω hsq
    have hinj : Function.Injective (fun m ↦ visitTime ts a m ω) :=
      (strictMono_nat_of_lt_succ fun m ↦ hvisit_strict ts a m ω).injective
    have hdom : Summable (fun m ↦ (if upd (visitTime ts a m ω) ω = (ts, a, i) then
        α (visitTime ts a m ω) ω else 0) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hsq
      by_cases h : upd (visitTime ts a m ω) ω = (ts, a, i) <;> simp [h, sq_nonneg]
    rw [← hinj.summable_iff]; · exact hdom
    · intro k hk
      have hne_tsa : tsa k ω ≠ (ts, a) := fun h ↦ let ⟨m, hm⟩ := hvisit_only ts a k ω h; hk ⟨m, hm⟩
      have hne_upd : upd k ω ≠ (ts, a, i) := fun h ↦
        hne_tsa (congrArg (fun x : (Fin H × S) × A × Fin n ↦ (x.1, x.2.1)) h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_upd, zero_pow two_ne_zero]
  exact genQLearning_ae_tendsto (ℱ := ℱ) hγ hr hf_max hf_lip hupd_meas hnext_meas
    (fun k ↦ (hα_meas k).mono (hpre_le k)) hα_bnd hα_div hα_sq
    (fun idx ↦ by
      filter_upwards [hα_div idx] with ω hdiv; exact frequently_upd_of_not_summable hdiv)
    hnext_cond

end Convergence

end Papers.arxiv_2511_17598
