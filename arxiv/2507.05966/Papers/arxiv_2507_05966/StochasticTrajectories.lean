module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2507_05966.Defs

import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Stochastic Adam Trajectories and Regularity Estimates (`arXiv:2507.05966v1`)

Stochastic trajectory definitions (`adamStateSeq`, `adamIterate`, `adamFirstMoment`,
`adamSecondMoment`, `adamIterateRatio`), uniform step-size and deterministic-ball regularity
estimates, gradient continuity, and trajectory `MemLp` / `Integrable` properties under generalized
$(L_0, L_1, q)$-smoothness (`arXiv:2507.05966v1`, Appendix B.3).

## Main declarations

- `Papers.arxiv_2507_05966.adamStateSeq`
- `Papers.arxiv_2507_05966.adamIterate`
- `Papers.arxiv_2507_05966.adamFirstMoment`
- `Papers.arxiv_2507_05966.adamSecondMoment`
- `Papers.arxiv_2507_05966.adamIterateRatio`
- `Papers.arxiv_2507_05966.adamIterate_sub_eq`
- `Papers.arxiv_2507_05966.adamIterateRatio_le`
- `Papers.arxiv_2507_05966.adamIterate_sub_norm_le`
- `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.continuous_gradient`
- `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.memLp_gradient_adamIterate`
- `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.integrable_adamIterate`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`,
Section 2.2 and Appendix B.3, lines 834–855).

## Formalization Notes

None.
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Stochastic Adam trajectories and step-size bounds -/

section StochasticTrajectories

/-- State sequence of uncorrected Adam driven by `g : ℕ → Ω → EuclideanSpace ℝ (Fin d)`
starting from `AdamState.init (WithLp.ofLp x₀)`. -/
@[expose]
noncomputable def adamStateSeq {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : AdamState (Fin d) :=
  Nat.rec (AdamState.init (WithLp.ofLp x₀)) (fun k st ↦ adamUncorrectedStep cfg st (g k ω)) t

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamStateSeq`. -/
theorem adamStateSeq_def {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamStateSeq cfg x₀ g t ω = Nat.rec (AdamState.init (WithLp.ofLp x₀))
      (fun k st ↦ adamUncorrectedStep cfg st (g k ω)) t := rfl

@[simp, grind =] theorem adamStateSeq_zero {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adamStateSeq cfg x₀ g 0 ω = AdamState.init (WithLp.ofLp x₀) := rfl

@[simp, grind =] theorem adamStateSeq_succ {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamStateSeq cfg x₀ g (t + 1) ω =
      adamUncorrectedStep cfg (adamStateSeq cfg x₀ g t ω) (g t ω) := rfl

@[simp, grind =] theorem adamStateSeq_step {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    (adamStateSeq cfg x₀ g t ω).step = t := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- Parameter iterate `x_t(ω) ∈ EuclideanSpace ℝ (Fin d)` of uncorrected Adam after `t` steps. -/
@[expose]
noncomputable def adamIterate {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (adamStateSeq cfg x₀ g t ω).params

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamIterate`. -/
theorem adamIterate_def {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamIterate cfg x₀ g t ω = WithLp.toLp 2 (adamStateSeq cfg x₀ g t ω).params := rfl

@[simp, grind =] theorem adamIterate_zero {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adamIterate cfg x₀ g 0 ω = x₀ := by
  rw [adamIterate_def, adamStateSeq_zero, AdamState.init_params, WithLp.toLp_ofLp]

@[simp, grind =] theorem adamIterate_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) :
    adamIterate cfg x₀ g t ω j = (adamStateSeq cfg x₀ g t ω).params j := rfl

/-- First-moment vector `m_t(ω) ∈ EuclideanSpace ℝ (Fin d)` at step `t` of uncorrected Adam. -/
@[expose]
noncomputable def adamFirstMoment {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (adamStateSeq cfg x₀ g (t + 1) ω).firstMoment

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamFirstMoment`. -/
theorem adamFirstMoment_def {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamFirstMoment cfg x₀ g t ω =
      WithLp.toLp 2 (adamStateSeq cfg x₀ g (t + 1) ω).firstMoment := rfl

@[simp, grind =] theorem adamFirstMoment_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) :
    adamFirstMoment cfg x₀ g t ω j = (adamStateSeq cfg x₀ g (t + 1) ω).firstMoment j := rfl

@[simp, grind =] theorem adamFirstMoment_zero {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adamFirstMoment cfg x₀ g 0 ω = (1 - cfg.beta1) • g 0 ω := by ext j; simp

@[simp, grind =] theorem adamFirstMoment_succ {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamFirstMoment cfg x₀ g (t + 1) ω =
      cfg.beta1 • adamFirstMoment cfg x₀ g t ω + (1 - cfg.beta1) • g (t + 1) ω := by ext j; simp

/-- Second-moment vector `v_t(ω) ∈ EuclideanSpace ℝ (Fin d)` at step `t` of uncorrected Adam. -/
@[expose]
noncomputable def adamSecondMoment {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (adamStateSeq cfg x₀ g (t + 1) ω).secondMoment

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamSecondMoment`. -/
theorem adamSecondMoment_def {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamSecondMoment cfg x₀ g t ω =
      WithLp.toLp 2 (adamStateSeq cfg x₀ g (t + 1) ω).secondMoment := rfl

@[simp, grind =] theorem adamSecondMoment_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) :
    adamSecondMoment cfg x₀ g t ω j = (adamStateSeq cfg x₀ g (t + 1) ω).secondMoment j := rfl

/-- Initial coordinatewise second moment `v_0^{(j)}(ω) = (1 - β₂) (g_0^{(j)}(ω))²`. -/
@[grind =] theorem adamSecondMoment_zero_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (j : Fin d) :
    adamSecondMoment cfg x₀ g 0 ω j = (1 - cfg.beta2) * (g 0 ω j) ^ 2 := by simp

@[simp, grind =] theorem adamSecondMoment_succ_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) :
    adamSecondMoment cfg x₀ g (t + 1) ω j =
      cfg.beta2 * adamSecondMoment cfg x₀ g t ω j + (1 - cfg.beta2) * (g (t + 1) ω j) ^ 2 := by simp

/-- Coordinatewise sign-like update ratio `u_t^{(j)}(ω) = |m_t^{(j)}(ω)| / (√(v_t^{(j)}(ω)) + ε)`
at step `t` along the stochastic trajectory. -/
@[expose]
noncomputable def adamIterateRatio {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) : ℝ :=
  adamUpdateRatio cfg (adamStateSeq cfg x₀ g (t + 1) ω) j

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamIterateRatio`. -/
theorem adamIterateRatio_def {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (j : Fin d) :
    adamIterateRatio cfg x₀ g t ω j =
      adamUpdateRatio cfg (adamStateSeq cfg x₀ g (t + 1) ω) j := rfl

@[simp, grind =] theorem adamIterateRatio_apply {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) : adamIterateRatio cfg x₀ g t ω j =
      |adamFirstMoment cfg x₀ g t ω j| /
        (Real.sqrt (adamSecondMoment cfg x₀ g t ω j) + cfg.eps) := by
  rw [adamIterateRatio_def, adamUpdateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply]

/-- Nonnegativity of `adamIterateRatio` when `0 ≤ cfg.eps`. -/
theorem adamIterateRatio_nonneg {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) (hε : 0 ≤ cfg.eps) :
    0 ≤ adamIterateRatio cfg x₀ g t ω j := adamUpdateRatio_nonneg cfg _ j hε

private lemma ema_recurrence_sum (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    Nat.rec ((1 - β) * a 0) (fun k prev ↦ β * prev + (1 - β) * a (k + 1)) t =
      (1 - β) * ∑ k ∈ Finset.range (t + 1), β ^ (t - k) * a k := by
  induction t with
  | zero => simp
  | succ t ih =>
    change β * Nat.rec ((1 - β) * a 0) (fun k prev ↦ β * prev + (1 - β) * a (k + 1)) t +
      (1 - β) * a (t + 1) = _
    have htail : β * ((1 - β) * ∑ k ∈ Finset.range (t + 1), β ^ (t - k) * a k) =
        (1 - β) * ∑ k ∈ Finset.range (t + 1), β ^ (t + 1 - k) * a k := by
      rw [mul_left_comm, Finset.mul_sum]; refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [← mul_assoc, ← pow_succ', show t - k + 1 = t + 1 - k by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega]
    rw [ih, htail, Finset.sum_range_succ (fun k ↦ β ^ (t + 1 - k) * a k) (t + 1),
      Nat.sub_self, pow_zero, one_mul, mul_add]

/-- Closed-form weighted sum representation of `adamFirstMoment`. -/
theorem adamFirstMoment_eq_sum {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adamFirstMoment cfg x₀ g t ω =
      (1 - cfg.beta1) • ∑ k ∈ Finset.range (t + 1), (cfg.beta1 ^ (t - k)) • g k ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adamFirstMoment_succ, ih, smul_comm cfg.beta1 (1 - cfg.beta1), Finset.smul_sum, ← smul_add,
      Finset.sum_range_succ (fun k ↦ (cfg.beta1 ^ (t + 1 - k)) • g k ω) (t + 1),
      Nat.sub_self, pow_zero, one_smul]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_smul, ← pow_succ', show t - k + 1 = t + 1 - k by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega]

private lemma adamFirstMoment_apply_eq_sum {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) : adamFirstMoment cfg x₀ g t ω j =
      (1 - cfg.beta1) * ∑ k ∈ Finset.range (t + 1), cfg.beta1 ^ (t - k) * g k ω j :=
  ema_recurrence_sum cfg.beta1 (fun k ↦ g k ω j) t ▸ by
    induction t with | zero => simp | succ t ih =>
      rw [adamFirstMoment_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, ih]

private lemma adamSecondMoment_apply_eq_sum {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (j : Fin d) : adamSecondMoment cfg x₀ g t ω j =
      (1 - cfg.beta2) * ∑ k ∈ Finset.range (t + 1), cfg.beta2 ^ (t - k) * (g k ω j) ^ 2 :=
  ema_recurrence_sum cfg.beta2 (fun k ↦ (g k ω j) ^ 2) t ▸ by
    induction t with | zero => simp | succ t ih => rw [adamSecondMoment_succ_apply, ih]

/-- Coordinatewise sign-like step identity:
`x_{t+1}^{(j)}(ω) - x_t^{(j)}(ω) = -γ * u_t^{(j)}(ω) * Real.sign (m_t^{(j)}(ω))`. -/
theorem adamIterate_sub_eq {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (j : Fin d) :
    adamIterate cfg x₀ g (t + 1) ω j - adamIterate cfg x₀ g t ω j =
      -cfg.lr * (adamIterateRatio cfg x₀ g t ω j * Real.sign (adamFirstMoment cfg x₀ g t ω j)) := by
  rw [adamIterate_apply, adamIterate_apply, adamStateSeq_succ, adamUncorrectedStep_params,
    sub_sub_cancel_left, adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply,
    adamStateSeq_succ, adamUncorrectedStep_firstMoment, adamUncorrectedStep_secondMoment]
  set m : ℝ := cfg.beta1 * (adamStateSeq cfg x₀ g t ω).firstMoment j + (1 - cfg.beta1) * g t ω j
  rcases lt_trichotomy m 0 with hm | hm | hm
  · rw [abs_of_neg hm, Real.sign_of_neg hm]; ring
  · rw [hm]; simp
  · rw [abs_of_pos hm, Real.sign_of_pos hm]; ring

/-- Uniform coordinatewise upper bound `adamIterateRatio cfg x₀ g t ω j ≤ adamRatioBound cfg`
when `0 ≤ cfg.beta1`, `0 < cfg.beta2 < 1`, `cfg.beta1 ^ 2 < cfg.beta2`, and `0 ≤ cfg.eps`. -/
theorem adamIterateRatio_le {d : ℕ} {Ω : Type*} (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (j : Fin d) (hβ₁ : 0 ≤ cfg.beta1)
    (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2)
    (hε : 0 ≤ cfg.eps) : adamIterateRatio cfg x₀ g t ω j ≤ adamRatioBound cfg := by
  rw [adamIterateRatio_apply, adamRatioBound_apply, adamFirstMoment_apply_eq_sum,
    adamSecondMoment_apply_eq_sum]
  simp_rw [show ∀ k, t - k = t + 1 - 1 - k from fun k ↦ by omega]
  exact ema_abs_div_sqrt_add_eps_le hβ₁ hβ₂0 hβ₂1 hβ hε

private lemma abs_real_sign_le_one (z : ℝ) : |Real.sign z| ≤ 1 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

/-- Uniform Euclidean step-size bound
`‖adamIterate cfg x₀ g (t + 1) ω - adamIterate cfg x₀ g t ω‖ ≤ cfg.lr * adamRatioBound cfg * √d`. -/
theorem adamIterate_sub_norm_le {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω)
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) :
    ‖adamIterate cfg x₀ g (t + 1) ω - adamIterate cfg x₀ g t ω‖ ≤
      cfg.lr * adamRatioBound cfg * Real.sqrt d := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  have hR_nn : 0 ≤ adamRatioBound cfg := (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le
  have hsq : ‖adamIterate cfg x₀ g (t + 1) ω - adamIterate cfg x₀ g t ω‖ ^ 2 ≤
      (cfg.lr * adamRatioBound cfg * Real.sqrt d) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ j : Fin d,
        ‖adamIterate cfg x₀ g (t + 1) ω j - adamIterate cfg x₀ g t ω j‖ ^ 2 ≤
          (cfg.lr * adamRatioBound cfg) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, adamIterate_sub_eq, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg hlr, abs_of_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε)]
      have hprod_nn : 0 ≤ cfg.lr * (adamIterateRatio cfg x₀ g t ω j *
          |Real.sign (adamFirstMoment cfg x₀ g t ω j)|) :=
        mul_nonneg hlr (mul_nonneg (adamIterateRatio_nonneg cfg x₀ g t ω j hε) (abs_nonneg _))
      have habs_le : cfg.lr * (adamIterateRatio cfg x₀ g t ω j *
          |Real.sign (adamFirstMoment cfg x₀ g t ω j)|) ≤ cfg.lr * adamRatioBound cfg :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (abs_real_sign_le_one _)
          (adamIterateRatio_nonneg cfg x₀ g t ω j hε)).trans_eq (mul_one _) |>.trans
          (adamIterateRatio_le cfg x₀ g t ω j hβ₁ hβ₂0 hβ₂1 hβ hε)) hlr
      exact sq_le_sq' (by linarith [mul_nonneg hlr hR_nn]) habs_le
    exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hlr hR_nn) (Real.sqrt_nonneg d))

private lemma norm_adamIterate_sub_initial_le {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω)
    (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) :
    ‖adamIterate cfg x₀ g t ω - x₀‖ ≤ (t : ℝ) * (cfg.lr * adamRatioBound cfg * Real.sqrt d) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := adamIterate_sub_norm_le cfg x₀ g t ω hlr hβ₁ hβ₂0 hβ₂1 hβ hε
    calc ‖adamIterate cfg x₀ g (t + 1) ω - x₀‖
        = ‖(adamIterate cfg x₀ g (t + 1) ω - adamIterate cfg x₀ g t ω) +
            (adamIterate cfg x₀ g t ω - x₀)‖ := by congr 1; abel
      _ ≤ cfg.lr * adamRatioBound cfg * Real.sqrt d +
            (t : ℝ) * (cfg.lr * adamRatioBound cfg * Real.sqrt d) :=
          (norm_add_le _ _).trans (add_le_add hstep ih)
      _ = ((t + 1 : ℕ) : ℝ) * (cfg.lr * adamRatioBound cfg * Real.sqrt d) := by push_cast; ring

private lemma sum_ofLp_fin_apply {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, ih]

private lemma stateSeq_meas_aux {d : ℕ} {Ω : Type*} (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (P : ℕ → (Ω → ℝ) → Prop) (hconst : ∀ t c, P t (fun _ ↦ c))
    (hmono : ∀ t f, P t f → P (t + 1) f)
    (hadd : ∀ t f₁ f₂, P t f₁ → P t f₂ → P t (fun ω ↦ f₁ ω + f₂ ω))
    (hmul : ∀ t c f, P t f → P t (fun ω ↦ c * f ω)) (hsq : ∀ t f, P t f → P t (fun ω ↦ f ω ^ 2))
    (hstep : ∀ t p f₁ f₂, P t p → P t f₁ → P t f₂ →
      P t (fun ω ↦ p ω - cfg.lr * (f₁ ω / (Real.sqrt (f₂ ω) + cfg.eps))))
    (hg : ∀ k j, P (k + 1) (fun ω ↦ g k ω j)) (t : ℕ) :
    (∀ j, P t (fun ω ↦ (adamStateSeq cfg x₀ g t ω).params j)) ∧
      (∀ j, P t (fun ω ↦ (adamStateSeq cfg x₀ g t ω).firstMoment j)) ∧
      (∀ j, P t (fun ω ↦ (adamStateSeq cfg x₀ g t ω).secondMoment j)) := by
  induction t with
  | zero =>
    simp only [adamStateSeq_zero, AdamState.init_params, AdamState.init_firstMoment,
      AdamState.init_secondMoment, Pi.zero_apply]
    exact ⟨fun _ ↦ hconst 0 _, fun _ ↦ hconst 0 _, fun _ ↦ hconst 0 _⟩
  | succ t ih =>
    obtain ⟨ih_p, ih_m, ih_v⟩ := ih
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [adamStateSeq_succ, adamUncorrectedStep_params]
      exact hstep (t + 1) _ _ _ (hmono t _ (ih_p j))
        (hadd _ _ _ (hmul _ _ _ (hmono t _ (ih_m j))) (hmul _ _ _ (hg t j)))
        (hadd _ _ _ (hmul _ _ _ (hmono t _ (ih_v j))) (hmul _ _ _ (hsq _ _ (hg t j))))
    · simp only [adamStateSeq_succ, adamUncorrectedStep_firstMoment]
      exact hadd _ _ _ (hmul _ _ _ (hmono t _ (ih_m j))) (hmul _ _ _ (hg t j))
    · simp only [adamStateSeq_succ, adamUncorrectedStep_secondMoment]
      exact hadd _ _ _ (hmul _ _ _ (hmono t _ (ih_v j))) (hmul _ _ _ (hsq _ _ (hg t j)))

private lemma stronglyMeasurable_euclideanSpace_iff {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[m] X ↔ ∀ j : Fin d, StronglyMeasurable[m] (fun ω ↦ X ω j) := by
  refine ⟨fun hX j ↦ (EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hX, fun hcoord ↦ ?_⟩
  rw [show X = fun ω ↦ ∑ j : Fin d, X ω j • EuclideanSpace.single j (1 : ℝ) from by
    ext ω i; rw [sum_ofLp_fin_apply]; simp [smul_eq_mul]]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (hcoord j).smul_const (EuclideanSpace.single j (1 : ℝ))

/-- Adaptedness of `adamIterate` when `g k` is strongly `ℱ (k + 1)`-measurable for every `k`. -/
theorem stronglyAdapted_adamIterate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ℱ : Filtration ℕ mΩ)
    (hg : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    StronglyAdapted ℱ (adamIterate cfg x₀ g) :=
  fun t ↦ (stronglyMeasurable_euclideanSpace_iff (adamIterate cfg x₀ g t)).mpr
    (stateSeq_meas_aux cfg x₀ g (fun t f ↦ StronglyMeasurable[ℱ t] f)
      (fun _ _ ↦ stronglyMeasurable_const) (fun t _ hf ↦ hf.mono (ℱ.mono (Nat.le_succ t)))
      (fun _ _ _ h1 h2 ↦ h1.add h2) (fun _ c _ hf ↦ hf.const_mul c) (fun _ _ hf ↦ hf.pow 2)
      (fun _ _ _ _ hp h1 h2 ↦ hp.sub ((h1.div ((Real.continuous_sqrt.comp_stronglyMeasurable h2).add
        stronglyMeasurable_const)).const_mul cfg.lr))
      (fun k j ↦ (stronglyMeasurable_euclideanSpace_iff (g k)).mp (hg k) j) t).1

private lemma aemeasurable_euclideanSpace_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Ω → EuclideanSpace ℝ (Fin d)) :
    AEMeasurable X μ ↔ ∀ j : Fin d, AEMeasurable (fun ω ↦ X ω j) μ := by
  refine ⟨fun hX j ↦ (EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable hX,
    fun hcoord ↦ ?_⟩
  rw [show X = fun ω ↦ ∑ j : Fin d, X ω j • EuclideanSpace.single j (1 : ℝ) from by
    ext ω i; rw [sum_ofLp_fin_apply]; simp [smul_eq_mul]]
  exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    (hcoord j).smul_const (EuclideanSpace.single j (1 : ℝ))

private lemma aemeasurable_adamStateSeq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ k : ℕ, AEMeasurable (g k) μ) (t : ℕ) :
    (∀ j : Fin d, AEMeasurable (fun ω ↦ (adamStateSeq cfg x₀ g t ω).params j) μ) ∧
      (∀ j : Fin d, AEMeasurable (fun ω ↦ (adamStateSeq cfg x₀ g t ω).firstMoment j) μ) ∧
      (∀ j : Fin d, AEMeasurable (fun ω ↦ (adamStateSeq cfg x₀ g t ω).secondMoment j) μ) :=
  stateSeq_meas_aux cfg x₀ g (fun _ f ↦ AEMeasurable f μ)
    (fun _ _ ↦ aemeasurable_const) (fun _ _ hf ↦ hf) (fun _ _ _ h1 h2 ↦ h1.add h2)
    (fun _ c _ hf ↦ hf.const_mul c) (fun _ _ hf ↦ hf.pow_const 2) (fun _ _ _ _ hp h1 h2 ↦
      hp.sub ((h1.div ((Real.continuous_sqrt.measurable.comp_aemeasurable h2).add
        aemeasurable_const)).const_mul cfg.lr))
    (fun k j ↦ (aemeasurable_euclideanSpace_iff (g k)).mp (hg k) j) t

/-- Almost-everywhere measurability of `adamIterate` from a.e.-measurable gradients. -/
theorem aemeasurable_adamIterate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ k : ℕ, AEMeasurable (g k) μ) (t : ℕ) : AEMeasurable (adamIterate cfg x₀ g t) μ :=
  (aemeasurable_euclideanSpace_iff (adamIterate cfg x₀ g t)).mpr
    (aemeasurable_adamStateSeq cfg x₀ g hg t).1

/-- Almost-everywhere measurability of `adamIterateRatio` from a.e.-measurable gradients. -/
theorem aemeasurable_adamIterateRatio {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ k : ℕ, AEMeasurable (g k) μ) (t : ℕ) (j : Fin d) :
    AEMeasurable (fun ω ↦ adamIterateRatio cfg x₀ g t ω j) μ := by
  simp_rw [adamIterateRatio_apply]
  exact (continuous_abs.measurable.comp_aemeasurable
    ((aemeasurable_adamStateSeq cfg x₀ g hg (t + 1)).2.1 j)).div
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      ((aemeasurable_adamStateSeq cfg x₀ g hg (t + 1)).2.2 j)).add aemeasurable_const)

end StochasticTrajectories

/-! ### Gradient continuity and trajectory integrability under generalized smoothness -/

section RegularityAndIntegrability

/-- Any objective `F : EuclideanSpace ℝ (Fin d) → ℝ` satisfying generalized `(L₀, L₁, q)`-smoothness
has continuous gradient everywhere. -/
theorem IsGeneralizedPowerSmooth.continuous_gradient {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    Continuous (gradient F) := by
  rw [Metric.continuous_iff]; intro x ε hε
  set K : ℝ := L₀ + L₁ * ‖gradient F x‖ ^ q
  have hK1_pos : 0 < K + 1 := by
    linarith [add_nonneg hF.nonneg_left
      (mul_nonneg hF.nonneg_right (Real.rpow_nonneg (norm_nonneg (gradient F x)) q))]
  refine ⟨ε / (K + 1), div_pos hε hK1_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hlip := hF.norm_gradient_sub_le x y; rw [norm_sub_rev x y] at hlip
  calc
    ‖gradient F y - gradient F x‖ ≤ K * ‖y - x‖ := hlip
    _ ≤ (K + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy hK1_pos
    _ = ε := mul_div_cancel₀ ε hK1_pos.ne'

/-- Uniform bound on any continuous function along the deterministic Adam ball at step `t`. -/
theorem norm_bound_on_adamBall {d : ℕ} {Ω : Type*} {E : Type*} [NormedAddCommGroup E]
    (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (hlr : 0 ≤ cfg.lr) (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (Φ : EuclideanSpace ℝ (Fin d) → E)
    (hΦ : Continuous Φ) : ∃ C : ℝ, ∀ ω : Ω, ‖Φ (adamIterate cfg x₀ g t ω)‖ ≤ C := by
  have hβ₁_lt : cfg.beta1 < 1 := by nlinarith
  set R_ball : ℝ := (t : ℝ) * (cfg.lr * adamRatioBound cfg * Real.sqrt d)
  have hR_nn : 0 ≤ R_ball := mul_nonneg (Nat.cast_nonneg t)
    (mul_nonneg (mul_nonneg hlr (adamRatioBound_pos hβ₁_lt hβ₂0 hβ₂1 hβ).le) (Real.sqrt_nonneg d))
  obtain ⟨y_max, _, hy_max⟩ := (isCompact_closedBall x₀ R_ball).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self hR_nn⟩ hΦ.norm.continuousOn
  refine ⟨‖Φ y_max‖, fun ω ↦ hy_max ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_adamIterate_sub_initial_le cfg x₀ g t ω hlr hβ₁ hβ₂0 hβ₂1 hβ hε

/-- Because `adamIterate cfg x₀ g t ω` remains inside a deterministic ball around `x₀`,
`ω ↦ gradient F (adamIterate cfg x₀ g t ω)` is bounded in `ω` and hence in `L^r(ℙ)` for every
`r : ℝ≥0∞` without any extra integrability hypotheses. -/
theorem IsGeneralizedPowerSmooth.memLp_gradient_adamIterate {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsGeneralizedPowerSmooth L₀ L₁ q F) (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hlr : 0 ≤ cfg.lr)
    (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hg : ∀ k : ℕ, AEMeasurable (g k) ℙ)
    (t : ℕ) (r : ℝ≥0∞) : MemLp (fun ω ↦ gradient F (adamIterate cfg x₀ g t ω)) r ℙ := by
  obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g t hlr hβ₁ hβ₂0 hβ₂1 hβ hε
    (gradient F) hF.continuous_gradient
  exact MemLp.of_bound (hF.continuous_gradient.measurable.comp_aemeasurable
    (aemeasurable_adamIterate cfg x₀ g hg t)).aestronglyMeasurable C (ae_of_all ℙ hC)

/-- Because `adamIterate cfg x₀ g t ω` remains inside a deterministic ball around `x₀`,
`ω ↦ F (adamIterate cfg x₀ g t ω)` is bounded in `ω` and hence `ℙ`-integrable without any extra
integrability hypotheses. -/
theorem IsGeneralizedPowerSmooth.integrable_adamIterate {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsGeneralizedPowerSmooth L₀ L₁ q F) (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hlr : 0 ≤ cfg.lr)
    (hβ₁ : 0 ≤ cfg.beta1) (hβ₂0 : 0 < cfg.beta2) (hβ₂1 : cfg.beta2 < 1)
    (hβ : cfg.beta1 ^ 2 < cfg.beta2) (hε : 0 ≤ cfg.eps) (hg : ∀ k : ℕ, AEMeasurable (g k) ℙ)
    (t : ℕ) : Integrable (fun ω ↦ F (adamIterate cfg x₀ g t ω)) ℙ := by
  obtain ⟨C, hC⟩ := norm_bound_on_adamBall cfg x₀ g t hlr hβ₁ hβ₂0 hβ₂1 hβ hε
    F hF.differentiable.continuous
  exact Integrable.of_bound (hF.differentiable.continuous.measurable.comp_aemeasurable
    (aemeasurable_adamIterate cfg x₀ g hg t)).aestronglyMeasurable C (ae_of_all ℙ hC)

end RegularityAndIntegrability

end Papers.arxiv_2507_05966
