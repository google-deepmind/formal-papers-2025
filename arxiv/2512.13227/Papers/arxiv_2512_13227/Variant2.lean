module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Abdurakhmon Sadiev, Yury
   Demidovich, Peter Richtárik, "Better LMO-based Momentum Methods with Second-Order
   Information", arXiv:2512.13227 (v1), https://arxiv.org/abs/2512.13227. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13227.Core

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Endpoint Hessian-Corrected LMO Momentum (`arXiv:2512.13227v1`)

## Main declarations

* `variant2BetaState`, `variant2State`, `variant2Iterates`, `variant2Momentum`,
  `variant2BetaState_one_sub`, `isLmoStep_variant2Iterates`, `norm_variant2Iterates_sub_le`.
* `variant2_convergence`: `O((K + 1)^{-1/3})` convergence under relaxed gradient and Hessian
  smoothness in an arbitrary norm.
* `variant2_logisticWelsch_witness`: `ℓ₂` and `ℓ_∞` instantiation on the Welsch-logistic witness.

## Source correspondence

* Algorithm 1 (`L356`, Variant 2): `variant2BetaState`, `variant2State`.
* Theorem 2 (`L396`): `variant2_convergence`.

## Formalization notes

Minor proof constant typo on `L1137` (`1 / (5 L₁)` instead of `1 / (3 L₁)` used in the theorem
statement `L402` and proof `L1122`); the stated theorem holds verbatim.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_13227

open Filter MeasureTheory NonsmoothOptimization Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Endpoint Hessian-Corrected LMO Momentum Definitions -/

section Algorithm

variable {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Endpoint Hessian-corrected LMO momentum joint `(x_k, m_k)` state sequence with scaling `β`. -/
@[nolint defsWithUnderscore]
def variant2BetaState (f_ξ : Ξ → E → ℝ) (_η α β : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := variant2BetaState f_ξ _η α β lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
        TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
      α • gradient (f_ξ (ξ k ω)) x_next)

/-- Definitional unfolding of `variant2BetaState` at step `0`. -/
theorem variant2BetaState_zero_def (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant2BetaState f_ξ η α β lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by
  rfl

/-- Pointwise evaluation of `variant2BetaState` at step `0`. -/
@[simp, grind =]
theorem variant2BetaState_zero_apply (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant2BetaState f_ξ η α β lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by
  rfl

/-- Definitional unfolding of `variant2BetaState` at step `k + 1`. -/
theorem variant2BetaState_succ_def (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2BetaState f_ξ η α β lmo ξ x₀ m₀ (k + 1) ω =
      let st := variant2BetaState f_ξ η α β lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
          TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by
  rfl

/-- Pointwise evaluation of `variant2BetaState` at step `k + 1`. -/
@[simp, grind =]
theorem variant2BetaState_succ_apply (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2BetaState f_ξ η α β lmo ξ x₀ m₀ (k + 1) ω =
      let st := variant2BetaState f_ξ η α β lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
          TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by
  rfl

/-- Endpoint Hessian-corrected LMO momentum `(x_k, m_k)` state sequence for `β = 1 - α`. -/
@[nolint defsWithUnderscore]
def variant2State (f_ξ : Ξ → E → ℝ) (_η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := variant2State f_ξ _η α lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • (st.2 +
        TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
      α • gradient (f_ξ (ξ k ω)) x_next)

/-- Definitional unfolding of `variant2State` at step `0`. -/
theorem variant2State_zero_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant2State f_ξ η α lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by
  rfl

/-- Pointwise evaluation of `variant2State` at step `0`. -/
@[simp, grind =]
theorem variant2State_zero_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant2State f_ξ η α lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by
  rfl

/-- Definitional unfolding of `variant2State` at step `k + 1`. -/
theorem variant2State_succ_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2State f_ξ η α lmo ξ x₀ m₀ (k + 1) ω =
      let st := variant2State f_ξ η α lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 +
          TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by
  rfl

/-- Pointwise evaluation of `variant2State` at step `k + 1`. -/
@[simp, grind =]
theorem variant2State_succ_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2State f_ξ η α lmo ξ x₀ m₀ (k + 1) ω =
      let st := variant2State f_ξ η α lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 +
          TauCeti.hessianOperator (f_ξ (ξ k ω)) x_next (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by
  rfl

/-- Iterate sequence `x_k` of endpoint Hessian-corrected LMO momentum (`β = 1 - α`). -/
@[nolint defsWithUnderscore]
def variant2Iterates (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).1

/-- Definitional unfolding of `variant2Iterates`. -/
theorem variant2Iterates_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    variant2Iterates f_ξ η α lmo ξ x₀ m₀ =
      fun k ω ↦ (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).1 := by
  rfl

/-- Pointwise evaluation of `variant2Iterates`. -/
@[simp, grind =]
theorem variant2Iterates_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2Iterates f_ξ η α lmo ξ x₀ m₀ k ω =
      (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).1 := by
  rfl

/-- Momentum sequence `m_k` of endpoint Hessian-corrected LMO momentum (`β = 1 - α`). -/
@[nolint defsWithUnderscore]
def variant2Momentum (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).2

/-- Definitional unfolding of `variant2Momentum`. -/
theorem variant2Momentum_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    variant2Momentum f_ξ η α lmo ξ x₀ m₀ =
      fun k ω ↦ (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).2 := by
  rfl

/-- Pointwise evaluation of `variant2Momentum`. -/
@[simp, grind =]
theorem variant2Momentum_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2Momentum f_ξ η α lmo ξ x₀ m₀ k ω =
      (variant2State f_ξ η α lmo ξ x₀ m₀ k ω).2 := by
  rfl

/-- Whenever `α ≠ 1` and `β = 1 - α`, `variant2BetaState` coincides with `variant2State`. -/
theorem variant2BetaState_one_sub (f_ξ : Ξ → E → ℝ) (η : ℝ) {α : ℝ} (hα : α ≠ 1)
    (lmo : E → E) (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant2BetaState f_ξ η α (1 - α) lmo ξ x₀ m₀ k ω =
      variant2State f_ξ η α lmo ξ x₀ m₀ k ω := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [variant2BetaState_succ_apply, variant2State_succ_apply, ih, div_self h1α,
      one_smul]

/-- Each step of `variant2Iterates` satisfies `IsLmoStep e η`. -/
theorem isLmoStep_variant2Iterates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (α : ℝ) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    IsLmoStep e η (variant2Iterates f_ξ η α lmo ξ x₀ m₀ k ω)
      (variant2Momentum f_ξ η α lmo ξ x₀ m₀ k ω)
      (variant2Iterates f_ξ η α lmo ξ x₀ m₀ (k + 1) ω) := by
  simpa only [variant2Iterates_apply, variant2Momentum_apply, variant2State_succ_apply] using
    hlmo.isLmoStep _ _

/-- Deterministic `e`-norm step bound `‖e (x_{k+1} - x_k)‖ ≤ η` for `variant2Iterates`. -/
theorem norm_variant2Iterates_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (α : ℝ) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    ‖e (variant2Iterates f_ξ η α lmo ξ x₀ m₀ (k + 1) ω -
      variant2Iterates f_ξ η α lmo ξ x₀ m₀ k ω)‖ ≤ η :=
  (isLmoStep_variant2Iterates hlmo f_ξ α ξ x₀ m₀ k ω).norm_sub_le

end Algorithm

/-! ### Section 2: Analytic, Carathéodory, and Martingale Helpers for Theorem 2 -/

section Helpers

private lemma exp_one_third_lt : Real.exp ((1 : ℝ) / 3) < 7 / 5 := by
  have hpow : (Real.exp ((1 : ℝ) / 3)) ^ 3 < (7 / 5 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow

private lemma variant2_vartheta_ge_half {L₁ M₁ : ℝ} (hL₁ : 0 < L₁) (hM₁ : 0 < M₁)
    (K : ℕ) :
    let hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ (Real.sqrt M₁)⁻¹
    let α := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    0 < hat_eta ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η ∧ η ≤ hat_eta ∧
      L₁ * hat_eta ≤ 1 / 3 ∧ L₁ * η ≤ 1 / 3 ∧
      M₁ * hat_eta ^ 2 ≤ 1 / 9 ∧ M₁ * η ^ 2 / α ≤ 1 / 9 ∧
      (1 / 2 : ℝ) ≤ descentCoeff L₁ η -
        (M₁ + 2 / 3 * M₁ * L₁ * η * Real.exp (L₁ * η)) * (η ^ 2 / α) := by
  intro hat_eta α η
  have hsM₁ : 0 < Real.sqrt M₁ := Real.sqrt_pos.mpr hM₁
  have hhat_pos : 0 < hat_eta :=
    mul_pos (by norm_num) (lt_min (inv_pos.mpr hL₁) (inv_pos.mpr hsM₁))
  have hN1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hpow_ge : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hN1 (by norm_num)
  have hα0 : 0 < α := div_pos zero_lt_one (zero_lt_one.trans_le hpow_ge)
  have hα1 : α ≤ 1 := div_le_one_of_le₀ hpow_ge (by positivity)
  have hη_eq : η = hat_eta * α := by simp only [η, α, div_eq_mul_inv, one_mul]
  have hη0 : 0 < η := hη_eq ▸ mul_pos hhat_pos hα0
  have hη_le : η ≤ hat_eta := hη_eq ▸ mul_le_of_le_one_right hhat_pos.le hα1
  have hL1_hat : L₁ * hat_eta ≤ 1 / 3 := by
    calc L₁ * hat_eta ≤ L₁ * ((1 / 3 : ℝ) * L₁⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
            hL₁.le
      _ = 1 / 3 := by field_simp [hL₁.ne']
  have hL1_eta : L₁ * η ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hη_le hL₁.le).trans hL1_hat
  have hhat_le_M : hat_eta ≤ (1 / 3 : ℝ) * (Real.sqrt M₁)⁻¹ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hM1_hat : M₁ * hat_eta ^ 2 ≤ 1 / 9 := by
    have hsq : hat_eta ^ 2 ≤ ((1 / 3 : ℝ) * (Real.sqrt M₁)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hhat_pos.le hhat_le_M 2
    calc M₁ * hat_eta ^ 2 ≤ M₁ * ((1 / 3 : ℝ) * (Real.sqrt M₁)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hM₁.le
      _ = M₁ * ((1 / 9 : ℝ) * ((Real.sqrt M₁) ^ 2)⁻¹) := by ring_nf
      _ = 1 / 9 := by rw [Real.sq_sqrt hM₁.le]; field_simp [hM₁.ne']
  have hM1_eta : M₁ * η ^ 2 / α ≤ 1 / 9 := by
    rw [show M₁ * η ^ 2 / α = α * (M₁ * hat_eta ^ 2) by rw [hη_eq]; field_simp [hα0.ne']]
    exact (mul_le_of_le_one_left (mul_nonneg hM₁.le (sq_nonneg _)) hα1).trans hM1_hat
  have hexp_le : Real.exp (L₁ * η) ≤ 7 / 5 :=
    (Real.exp_le_exp.mpr hL1_eta).trans exp_one_third_lt.le
  have hLη_nn : 0 ≤ L₁ * η := mul_nonneg hL₁.le hη0.le
  have hterm1 : Real.exp (L₁ * η) * (L₁ * η / 2) ≤ 7 / 30 := by
    have h1 : Real.exp (L₁ * η) * (L₁ * η / 2) ≤ (7 / 5 : ℝ) * ((1 / 3 : ℝ) / 2) :=
      mul_le_mul hexp_le (div_le_div_of_nonneg_right hL1_eta (by norm_num))
        (div_nonneg hLη_nn (by norm_num)) (by norm_num)
    linarith
  have hprod : L₁ * η * Real.exp (L₁ * η) ≤ 7 / 15 :=
    (mul_le_mul hL1_eta hexp_le (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hterm2 : (M₁ + 2 / 3 * M₁ * L₁ * η * Real.exp (L₁ * η)) * (η ^ 2 / α) ≤ 59 / 405 := by
    rw [show (M₁ + 2 / 3 * M₁ * L₁ * η * Real.exp (L₁ * η)) * (η ^ 2 / α) =
        (M₁ * η ^ 2 / α) * (1 + 2 / 3 * (L₁ * η * Real.exp (L₁ * η))) by ring]
    have hmul : (M₁ * η ^ 2 / α) * (1 + 2 / 3 * (L₁ * η * Real.exp (L₁ * η))) ≤
        (1 / 9 : ℝ) * (1 + 2 / 3 * (7 / 15 : ℝ)) :=
      mul_le_mul hM1_eta (by linarith) (by positivity) (by norm_num)
    linarith
  refine ⟨hhat_pos, hα0, hα1, hη0, hη_le, hL1_hat, hL1_eta, hM1_hat, hM1_eta, ?_⟩
  rw [descentCoeff_apply]
  linarith

private lemma continuous_hessianOperator_of_isRelaxedHessianLipschitz
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : E ≃L[ℝ] F} {M₀ M₁ : ℝ} {f : E → ℝ}
    (hh : IsRelaxedHessianLipschitz e M₀ M₁ f) :
    Continuous (TauCeti.hessianOperator f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let φ : E → ℝ := fun u ↦ ‖dualOfInner e (gradient f u)‖
  have hφ_cont : Continuous φ :=
    ((NonsmoothOptimization.continuous_dualOfInner e).comp hh.continuous_gradient).norm
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt 1 zero_lt_one
  let C : ℝ := ‖(e : E →L[ℝ] F)‖ ^ 3 * (M₀ + M₁ * (φ x₀ + 1))
  have hC_nn : 0 ≤ C := by
    have := hh.nonneg_left; have := hh.nonneg_right; positivity
  refine ⟨min δ (ε / (C + 1)), lt_min hδ (div_pos hε (by positivity)), fun {x} hx ↦ ?_⟩
  have hxδ : x ∈ Metric.ball x₀ δ := hx.trans_le (min_le_left _ _)
  have hxε : dist x x₀ < ε / (C + 1) := hx.trans_le (min_le_right _ _)
  have hsSup_le : sSup (φ '' segment ℝ x x₀) ≤ φ x₀ + 1 := by
    refine csSup_le ⟨φ x₀, x₀, right_mem_segment ℝ x x₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_ball : u ∈ Metric.ball x₀ δ :=
      (convex_ball x₀ δ).segment_subset hxδ (Metric.mem_ball_self hδ) hu
    have hdu := hδ_lt hu_ball
    rw [Real.dist_eq] at hdu
    linarith [(le_abs_self (φ u - φ x₀)).trans_lt hdu]
  have hM_nn : 0 ≤ M₀ + M₁ * (φ x₀ + 1) := by
    have := hh.nonneg_left; have := hh.nonneg_right; positivity
  have hdual_op : ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀)‖ ≤
      (M₀ + M₁ * (φ x₀ + 1)) * ‖e (x - x₀)‖ :=
    (hh.norm_dualOpCLM_sub_le x x₀).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsSup_le hh.nonneg_right))
      (norm_nonneg _))
  have hop : ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀‖ ≤ C * ‖x - x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_nn (norm_nonneg _)) fun v ↦ ?_
    have h1 : ‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀)‖ ≤
        (M₀ + M₁ * (φ x₀ + 1)) * (‖(e : E →L[ℝ] F)‖ * ‖x - x₀‖) :=
      hdual_op.trans (mul_le_mul_of_nonneg_left ((e : E →L[ℝ] F).le_opNorm _) hM_nn)
    have h2 : ‖e v‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖v‖ := (e : E →L[ℝ] F).le_opNorm v
    calc ‖(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) v‖
        ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e
            ((TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) v)‖ :=
          norm_le_opNorm_mul_dualOfInner e _
      _ ≤ ‖(e : E →L[ℝ] F)‖ *
            (‖dualOpCLM e (TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀)‖ *
              ‖e v‖) := by
          gcongr; exact norm_dualOfInner_apply_le_dualOpCLM e _ _
      _ ≤ ‖(e : E →L[ℝ] F)‖ * (((M₀ + M₁ * (φ x₀ + 1)) * (‖(e : E →L[ℝ] F)‖ * ‖x - x₀‖)) *
            (‖(e : E →L[ℝ] F)‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg hM_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (norm_nonneg _)
      _ = C * ‖x - x₀‖ * ‖v‖ := by simp only [C]; ring
  rw [dist_eq_norm] at hxε ⊢
  have hlt : C * ‖x - x₀‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hxε.le hC_nn
  have hlt2 : C * (ε / (C + 1)) < ε := by
    rw [show C * (ε / (C + 1)) = (C / (C + 1)) * ε by ring]
    exact mul_lt_of_lt_one_left hε ((div_lt_one (by positivity)).mpr (by linarith))
  exact hop.trans_lt (hlt.trans_lt hlt2)

private lemma exists_variant2_surrogate
    {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {e : E ≃L[ℝ] F} {f : E → ℝ} {f_ξ : Ξ → E → ℝ}
    {σ_g σ_H M₀ M₁ ρ_low ρ_high θ_low θ_high η : ℝ}
    {ξ : ℕ → Ω → Ξ} {lmo : E → E}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (hlmo : IsMeasurableLmo e η lmo) (α : ℝ) (x₀ : E) (m₀ : Ω → E)
    (hm₀ : Measurable[ℱ 0] m₀) :
    ∃ xTilde mTilde εH εg : ℕ → Ω → E,
      (∀ k, Measurable[ℱ k] (xTilde k)) ∧
      (∀ k, Measurable[ℱ k] (mTilde k)) ∧
      (∀ k, xTilde k =ᵐ[P] variant2Iterates f_ξ η α lmo ξ x₀ m₀ k) ∧
      (∀ k, mTilde k =ᵐ[P] variant2Momentum f_ξ η α lmo ξ x₀ m₀ k) ∧
      (∀ ω, xTilde 0 ω = x₀) ∧ (∀ ω, mTilde 0 ω = m₀ ω) ∧
      (∀ k ω, xTilde (k + 1) ω = xTilde k ω + lmo (mTilde k ω)) ∧
      IsMartingaleDifference εH ℱ P ∧ (∀ k, MemLp (εH k) 2 P) ∧
      (∀ k, ∫ ω, ‖εH k ω‖ ^ 2 ∂P ≤ (σ_H * η / θ_low) ^ 2) ∧
      IsMartingaleDifference εg ℱ P ∧ (∀ k, MemLp (εg k) 2 P) ∧
      (∀ k, ∫ ω, ‖εg k ω‖ ^ 2 ∂P ≤ σ_g ^ 2) ∧
      (∀ k, (fun ω ↦ mTilde k ω - gradient f (xTilde k ω)) =ᵐ[P]
        (fun ω ↦ (1 - α) ^ k • (m₀ ω - gradient f x₀) +
          ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
            secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω) +
          ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • εH t ω +
          ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • εg t ω)) := by
  have hHf_cont : Continuous (TauCeti.hessianOperator f) :=
    continuous_hessianOperator_of_isRelaxedHessianLipschitz hhess_lip
  have hgf_cont : Continuous (gradient f) := hhess_lip.continuous_gradient
  let g_g : Ξ → E → E := fun z u ↦ gradient (f_ξ z) u - gradient f u
  let g_H : Ξ → E × E → E := fun z p ↦
    (TauCeti.hessianOperator (f_ξ z) p.1 - TauCeti.hessianOperator f p.1) p.2
  have hg_cont : ∀ z, Continuous (g_g z) := fun z ↦ (hgrad_var.continuous_grad z).sub hgf_cont
  have hg_meas : ∀ u, AEStronglyMeasurable (fun z ↦ g_g z u) μD := fun u ↦
    (hgrad_var.aestronglyMeasurable u).sub aestronglyMeasurable_const
  have hH_cont : ∀ z, Continuous (g_H z) := fun z ↦
    (((hhess_var.continuous_hessian z).comp continuous_fst).sub
      (hHf_cont.comp continuous_fst)).clm_apply continuous_snd
  have hH_meas : ∀ p : E × E, AEStronglyMeasurable (fun z ↦ g_H z p) μD := fun p ↦
    (hhess_var.integrable p.1 p.2).aestronglyMeasurable.sub aestronglyMeasurable_const
  obtain ⟨Φ_g, hΦg_sm, hΦg_ae⟩ := caratheodory_stronglyMeasurable_ae_eq hg_cont hg_meas
  obtain ⟨Φ_H, hΦH_sm, hΦH_ae⟩ := caratheodory_stronglyMeasurable_ae_eq hH_cont hH_meas
  let st_surr : ℕ → Ω → E × E := Nat.rec (fun ω ↦ (x₀, m₀ ω)) fun k prev ω ↦
    let p := prev ω
    let x_next := p.1 + lmo p.2
    (x_next, (1 - α) • (p.2 + Φ_H ((x_next, x_next - p.1), ξ k ω) +
        TauCeti.hessianOperator f x_next (x_next - p.1)) +
      α • (Φ_g (x_next, ξ k ω) + gradient f x_next))
  let xTilde : ℕ → Ω → E := fun k ω ↦ (st_surr k ω).1
  let mTilde : ℕ → Ω → E := fun k ω ↦ (st_surr k ω).2
  have hst_meas : ∀ k, Measurable[ℱ k] (st_surr k) := by
    intro k
    induction k with
    | zero => exact measurable_const.prodMk hm₀
    | succ k ih =>
      have hx_k : Measurable[ℱ k] (xTilde k) := ih.fst
      have hm_k : Measurable[ℱ k] (mTilde k) := ih.snd
      have hx_next : Measurable[ℱ k] (fun ω ↦ xTilde k ω + lmo (mTilde k ω)) :=
        hx_k.add (hlmo.measurable.comp hm_k)
      have hd_k : Measurable[ℱ k] (fun ω ↦ (xTilde k ω + lmo (mTilde k ω)) - xTilde k ω) :=
        hx_next.sub hx_k
      have hx_next1 : Measurable[ℱ (k + 1)] (fun ω ↦ xTilde k ω + lmo (mTilde k ω)) :=
        hx_next.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hd_k1 : Measurable[ℱ (k + 1)]
          (fun ω ↦ (xTilde k ω + lmo (mTilde k ω)) - xTilde k ω) :=
        hd_k.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hm_k1 : Measurable[ℱ (k + 1)] (mTilde k) :=
        hm_k.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hH_eval : Measurable[ℱ (k + 1)] (fun ω ↦
          TauCeti.hessianOperator f (xTilde k ω + lmo (mTilde k ω))
            ((xTilde k ω + lmo (mTilde k ω)) - xTilde k ω)) :=
        ((hHf_cont.comp continuous_fst).clm_apply continuous_snd).measurable.comp
          (hx_next1.prodMk hd_k1)
      have hΦH_eval : Measurable[ℱ (k + 1)] (fun ω ↦
          Φ_H ((xTilde k ω + lmo (mTilde k ω),
            (xTilde k ω + lmo (mTilde k ω)) - xTilde k ω), ξ k ω)) :=
        hΦH_sm.measurable.comp ((hx_next1.prodMk hd_k1).prodMk (hξ.measurable_succ k))
      have hΦg_eval : Measurable[ℱ (k + 1)] (fun ω ↦
          Φ_g (xTilde k ω + lmo (mTilde k ω), ξ k ω)) :=
        hΦg_sm.measurable.comp (hx_next1.prodMk (hξ.measurable_succ k))
      have hgf_eval : Measurable[ℱ (k + 1)]
          (fun ω ↦ gradient f (xTilde k ω + lmo (mTilde k ω))) :=
        hgf_cont.measurable.comp hx_next1
      exact hx_next1.prodMk ((((hm_k1.add hΦH_eval).add hH_eval).const_smul (1 - α)).add
        ((hΦg_eval.add hgf_eval).const_smul α))
  have hx_meas : ∀ k, Measurable[ℱ k] (xTilde k) := fun k ↦ (hst_meas k).fst
  have hm_meas : ∀ k, Measurable[ℱ k] (mTilde k) := fun k ↦ (hst_meas k).snd
  have hx_succ_meas : ∀ k, Measurable[ℱ k] (xTilde (k + 1)) := fun k ↦
    (hx_meas k).add (hlmo.measurable.comp (hm_meas k))
  obtain ⟨Ng, hNg_sub, hNg_meas, hNg_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hΦg_ae)
  obtain ⟨NH, hNH_sub, hNH_meas, hNH_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hΦH_ae)
  have hae_g_ω : ∀ k, ∀ᵐ ω ∂P, ∀ u : E, g_g (ξ k ω) u = Φ_g (u, ξ k ω) := fun k ↦ by
    have hP0 : P ((ξ k) ⁻¹' Ng) = 0 := by
      rw [← Measure.map_apply (hξ.measurable k) hNg_meas, hξ.map_eq k, hNg_zero]
    have hNc : ((ξ k) ⁻¹' Ng)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
    filter_upwards [hNc] with ω hω u
    exact not_not.mp fun hne ↦ hω (hNg_sub fun hall ↦ hne (hall u))
  have hae_H_ω : ∀ k, ∀ᵐ ω ∂P, ∀ p : E × E, g_H (ξ k ω) p = Φ_H (p, ξ k ω) := fun k ↦ by
    have hP0 : P ((ξ k) ⁻¹' NH) = 0 := by
      rw [← Measure.map_apply (hξ.measurable k) hNH_meas, hξ.map_eq k, hNH_zero]
    have hNc : ((ξ k) ⁻¹' NH)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
    filter_upwards [hNc] with ω hω p
    exact not_not.mp fun hne ↦ hω (hNH_sub fun hall ↦ hne (hall p))
  have hae_state : ∀ᵐ ω ∂P, ∀ k : ℕ, st_surr k ω = variant2State f_ξ η α lmo ξ x₀ m₀ k ω := by
    filter_upwards [ae_all_iff.mpr hae_g_ω, ae_all_iff.mpr hae_H_ω] with ω hωg hωH k
    induction k with
    | zero => rfl
    | succ k ih =>
      set st := variant2State f_ξ η α lmo ξ x₀ m₀ k ω
      set x_next := st.1 + lmo st.2
      have h_step : st_surr (k + 1) ω =
          let p := st_surr k ω
          let xn := p.1 + lmo p.2
          (xn, (1 - α) • (p.2 + Φ_H ((xn, xn - p.1), ξ k ω) +
              TauCeti.hessianOperator f xn (xn - p.1)) +
            α • (Φ_g (xn, ξ k ω) + gradient f xn)) := rfl
      rw [h_step, ih, variant2State_succ_apply]
      dsimp only
      have hH_pt := hωH k (x_next, x_next - st.1)
      have hg_pt := hωg k x_next
      simp only [g_H, g_g, sub_apply] at hH_pt hg_pt
      congr 1
      rw [← hH_pt, ← hg_pt]
      dsimp only [x_next, st]
      rw [add_sub_cancel_left]
      module
  have hae_x : ∀ k, xTilde k =ᵐ[P] variant2Iterates f_ξ η α lmo ξ x₀ m₀ k := fun k ↦
    hae_state.mono fun ω hω ↦ by simp [xTilde, hω k]
  have hae_m : ∀ k, mTilde k =ᵐ[P] variant2Momentum f_ξ η α lmo ξ x₀ m₀ k := fun k ↦
    hae_state.mono fun ω hω ↦ by simp [mTilde, hω k]
  have hfreeze_g : ∀ k : ℕ, ∃ Φ : E × Ξ → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ a : E, g_g (ξ k ω) a = Φ (a, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ (xTilde (k + 1) ω, ξ k ω)) 2 P ∧
      P[fun ω ↦ Φ (xTilde (k + 1) ω, ξ k ω) | ℱ k] =ᵐ[P]
        (fun ω ↦ ∫ z, g_g z (xTilde (k + 1) ω) ∂μD) ∧
      ∫ ω, ‖Φ (xTilde (k + 1) ω, ξ k ω)‖ ^ 2 ∂P ≤ ∫ ω, σ_g ^ 2 ∂P := fun k ↦ by
    obtain ⟨Φ, hΦ, hae, hmem, hce, _, hint⟩ := caratheodory_freezing_L2 hξ (hx_succ_meas k)
      hg_cont hg_meas hgrad_var.integrable_sq_sub (integrable_const (σ_g ^ 2)) hgrad_var.var_le
    exact ⟨Φ, hΦ, hae, hmem, hce, hint⟩
  choose Φg_k hΦgk_sm hΦgk_ae hΦgk_L2 hΦgk_ce hΦgk_int using hfreeze_g
  let εg : ℕ → Ω → E := fun k ω ↦ Φg_k k (xTilde (k + 1) ω, ξ k ω)
  have hεg_md : IsMartingaleDifference εg ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hΦgk_sm k).comp_measurable
        (((hx_succ_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hξ.measurable_succ k)),
      fun k ↦ (hΦgk_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    filter_upwards [hΦgk_ce k] with ω hω
    rw [Pi.zero_apply, hω]
    have hint_g := hgrad_var.integrable (xTilde (k + 1) ω)
    change ∫ z, gradient (f_ξ z) (xTilde (k + 1) ω) - gradient f (xTilde (k + 1) ω) ∂μD = 0
    rw [integral_sub hint_g (integrable_const _), hgrad_var.unbiased, integral_const,
      probReal_univ, one_smul, sub_self]
  have hεg_var : ∀ k, ∫ ω, ‖εg k ω‖ ^ 2 ∂P ≤ σ_g ^ 2 := fun k ↦
    (hΦgk_int k).trans_eq (by simp)
  have hεg_ae : ∀ k, εg k =ᵐ[P] fun ω ↦ Φ_g (xTilde (k + 1) ω, ξ k ω) := fun k ↦ by
    filter_upwards [hΦgk_ae k, hae_g_ω k] with ω h1 h2
    exact (h1 (xTilde (k + 1) ω)).symm.trans (h2 (xTilde (k + 1) ω))
  have hfreeze_H : ∀ k : ℕ, ∃ Φ : (E × E) × Ξ → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ p : E × E, g_H (ξ k ω) p = Φ (p, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ ((xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω), ξ k ω)) 2 P ∧
      P[fun ω ↦ Φ ((xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω), ξ k ω) | ℱ k] =ᵐ[P]
        (fun ω ↦ ∫ z, g_H z (xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω) ∂μD) ∧
      ∫ ω, ‖Φ ((xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω), ξ k ω)‖ ^ 2 ∂P ≤
        ∫ ω, σ_H ^ 2 * ‖xTilde (k + 1) ω - xTilde k ω‖ ^ 2 ∂P := fun k ↦ by
    let X : Ω → E × E := fun ω ↦ (xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω)
    have hX_meas : Measurable[ℱ k] X :=
      (hx_succ_meas k).prodMk ((hx_succ_meas k).sub (hx_meas k))
    have hd_meas : Measurable (fun ω ↦ (X ω).2) :=
      ((hx_succ_meas k).sub (hx_meas k)).mono (ℱ.le k) le_rfl
    have hψ_int : Integrable (fun ω ↦ σ_H ^ 2 * ‖(X ω).2‖ ^ 2) P := by
      refine Integrable.of_bound
        ((hd_meas.norm.pow_const 2).const_mul _).aestronglyMeasurable
        ((σ_H * η / θ_low) ^ 2) (.of_forall fun ω ↦ ?_)
      have hstep : ‖e (xTilde (k + 1) ω - xTilde k ω)‖ ≤ η := by
        change ‖e ((xTilde k ω + lmo (mTilde k ω)) - xTilde k ω)‖ ≤ η
        exact (hlmo.isLmoStep (xTilde k ω) (mTilde k ω)).norm_sub_le
      have hnorm_d : ‖(X ω).2‖ ≤ η / θ_low := (hnc.norm_le_primal_div _).trans
        (div_le_div_of_nonneg_right hstep hnc.theta_low_pos.le)
      have hsq : σ_H ^ 2 * ‖(X ω).2‖ ^ 2 ≤ (σ_H * η / θ_low) ^ 2 := by
        rw [show (σ_H * η / θ_low) ^ 2 = σ_H ^ 2 * (η / θ_low) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_d 2) (sq_nonneg _)
      rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    obtain ⟨Φ, hΦ, hae, hmem, hce, _, hint⟩ := caratheodory_freezing_L2 hξ hX_meas
      hH_cont hH_meas (fun p ↦ hhess_var.integrable_sq_sub p.1 p.2) hψ_int
      (fun p ↦ hhess_var.var_le p.1 p.2)
    exact ⟨Φ, hΦ, hae, hmem, hce, hint⟩
  choose ΦH_k hΦHk_sm hΦHk_ae hΦHk_L2 hΦHk_ce hΦHk_int using hfreeze_H
  let εH : ℕ → Ω → E := fun k ω ↦
    ΦH_k k ((xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω), ξ k ω)
  have hεH_md : IsMartingaleDifference εH ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hΦHk_sm k).comp_measurable
        ((((hx_succ_meas k).prodMk ((hx_succ_meas k).sub (hx_meas k))).mono
          (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hξ.measurable_succ k)),
      fun k ↦ (hΦHk_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    filter_upwards [hΦHk_ce k] with ω hω
    rw [Pi.zero_apply, hω]
    have hint_H := hhess_var.integrable (xTilde (k + 1) ω) (xTilde (k + 1) ω - xTilde k ω)
    change ∫ z, TauCeti.hessianOperator (f_ξ z) (xTilde (k + 1) ω)
        (xTilde (k + 1) ω - xTilde k ω) -
      TauCeti.hessianOperator f (xTilde (k + 1) ω) (xTilde (k + 1) ω - xTilde k ω) ∂μD = 0
    rw [integral_sub hint_H (integrable_const _), hhess_var.unbiased, integral_const,
      probReal_univ, one_smul, sub_self]
  have hεH_var : ∀ k, ∫ ω, ‖εH k ω‖ ^ 2 ∂P ≤ (σ_H * η / θ_low) ^ 2 := fun k ↦ by
    refine (hΦHk_int k).trans ?_
    have hpt : ∀ ω, σ_H ^ 2 * ‖xTilde (k + 1) ω - xTilde k ω‖ ^ 2 ≤
        (σ_H * η / θ_low) ^ 2 := fun ω ↦ by
      have hstep : ‖e (xTilde (k + 1) ω - xTilde k ω)‖ ≤ η := by
        change ‖e ((xTilde k ω + lmo (mTilde k ω)) - xTilde k ω)‖ ≤ η
        exact (hlmo.isLmoStep (xTilde k ω) (mTilde k ω)).norm_sub_le
      have hnorm_d : ‖xTilde (k + 1) ω - xTilde k ω‖ ≤ η / θ_low :=
        (hnc.norm_le_primal_div _).trans
          (div_le_div_of_nonneg_right hstep hnc.theta_low_pos.le)
      rw [show (σ_H * η / θ_low) ^ 2 = σ_H ^ 2 * (η / θ_low) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_d 2) (sq_nonneg _)
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (integrable_const _) (.of_forall hpt)).trans_eq (by simp)
  have hεH_ae : ∀ k, εH k =ᵐ[P] fun ω ↦
      Φ_H ((xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω), ξ k ω) := fun k ↦ by
    filter_upwards [hΦHk_ae k, hae_H_ω k] with ω h1 h2
    exact (h1 (xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω)).symm.trans
      (h2 (xTilde (k + 1) ω, xTilde (k + 1) ω - xTilde k ω))
  have hunroll_pt : ∀ (ω : Ω) (k : ℕ),
      mTilde k ω - gradient f (xTilde k ω) =
        (1 - α) ^ k • (m₀ ω - gradient f x₀) +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
          secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω) +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
          Φ_H ((xTilde (t + 1) ω, xTilde (t + 1) ω - xTilde t ω), ξ t ω) +
        ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) •
          Φ_g (xTilde (t + 1) ω, ξ t ω) := fun ω k ↦ by
    let e_seq : ℕ → E := fun j ↦ mTilde j ω - gradient f (xTilde j ω)
    let r_seq : ℕ → E := fun j ↦
      (1 - α) • secondOrderTaylorErr f (xTilde j ω) (xTilde (j + 1) ω) +
      (1 - α) • Φ_H ((xTilde (j + 1) ω, xTilde (j + 1) ω - xTilde j ω), ξ j ω) +
      α • Φ_g (xTilde (j + 1) ω, ξ j ω)
    have hrec : ∀ j : ℕ, e_seq (j + 1) = (1 - α) • e_seq j + r_seq j := fun j ↦ by
      dsimp only [e_seq, r_seq]
      have hm_succ : mTilde (j + 1) ω = (1 - α) • (mTilde j ω +
            Φ_H ((xTilde (j + 1) ω, xTilde (j + 1) ω - xTilde j ω), ξ j ω) +
            TauCeti.hessianOperator f (xTilde (j + 1) ω) (xTilde (j + 1) ω - xTilde j ω)) +
          α • (Φ_g (xTilde (j + 1) ω, ξ j ω) + gradient f (xTilde (j + 1) ω)) := rfl
      have hT : secondOrderTaylorErr f (xTilde j ω) (xTilde (j + 1) ω) =
          gradient f (xTilde j ω) - gradient f (xTilde (j + 1) ω) +
            TauCeti.hessianOperator f (xTilde (j + 1) ω) (xTilde (j + 1) ω - xTilde j ω) := by
        rw [secondOrderTaylorErr_def, ← neg_sub (xTilde (j + 1) ω) (xTilde j ω), map_neg,
          sub_neg_eq_add]
      rw [hm_succ, hT]
      module
    have hu := error_unroll (fun _ ↦ α) e_seq r_seq hrec k
    rw [prodOneSub_const, Nat.sub_zero] at hu
    change e_seq k = _
    rw [hu]
    have hsum_split : ∑ t ∈ Finset.range k, prodOneSub (fun _ ↦ α) (t + 1) k • r_seq t =
        (∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
          secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)) +
        (∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
          Φ_H ((xTilde (t + 1) ω, xTilde (t + 1) ω - xTilde t ω), ξ t ω)) +
        (∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) •
          Φ_g (xTilde (t + 1) ω, ξ t ω)) := by
      simp only [prodOneSub_const, r_seq, smul_add, smul_smul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htk := Finset.mem_range.mp ht
        rw [show k - (t + 1) = k - 1 - t by omega,
          show (1 - α) ^ (k - 1 - t) * (1 - α) = (1 - α) ^ (k - t) by
            rw [← pow_succ]; congr 1; omega]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htk := Finset.mem_range.mp ht
        rw [show k - (t + 1) = k - 1 - t by omega,
          show (1 - α) ^ (k - 1 - t) * (1 - α) = (1 - α) ^ (k - t) by
            rw [← pow_succ]; congr 1; omega]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htk := Finset.mem_range.mp ht
        rw [show k - (t + 1) = k - 1 - t by omega]
    rw [hsum_split]
    dsimp only [e_seq, xTilde, mTilde]
    change (1 - α) ^ k • (m₀ ω - gradient f x₀) + _ = _
    abel
  have hunroll_ae : ∀ k, (fun ω ↦ mTilde k ω - gradient f (xTilde k ω)) =ᵐ[P]
      (fun ω ↦ (1 - α) ^ k • (m₀ ω - gradient f x₀) +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
          secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω) +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • εH t ω +
        ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • εg t ω) := fun k ↦ by
    have hH_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range k,
        εH t ω = Φ_H ((xTilde (t + 1) ω, xTilde (t + 1) ω - xTilde t ω), ξ t ω) :=
      (ae_ball_iff (Finset.range k).countable_toSet).mpr fun t _ ↦ hεH_ae t
    have hg_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range k,
        εg t ω = Φ_g (xTilde (t + 1) ω, ξ t ω) :=
      (ae_ball_iff (Finset.range k).countable_toSet).mpr fun t _ ↦ hεg_ae t
    filter_upwards [hH_all, hg_all] with ω hHω hgω
    rw [hunroll_pt ω k]
    have hsH : ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
        Φ_H ((xTilde (t + 1) ω, xTilde (t + 1) ω - xTilde t ω), ξ t ω) =
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • εH t ω :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hHω t ht]
    have hsg : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) •
        Φ_g (xTilde (t + 1) ω, ξ t ω) =
        ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • εg t ω :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hgω t ht]
    rw [hsH, hsg]
  exact ⟨xTilde, mTilde, εH, εg, hx_meas, hm_meas, hae_x, hae_m, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ ↦ rfl, hεH_md, hΦHk_L2, hεH_var, hεg_md, hΦgk_L2, hεg_var, hunroll_ae⟩

private lemma sum_one_sub_pow_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) ≤ 1 / α := by
  have h1 : ∀ t ∈ Finset.range k, (1 - α) ^ (k - t) ≤ (1 - α) ^ (k - 1 - t) := fun t ht ↦ by
    have htk := Finset.mem_range.mp ht
    rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα1) _) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_range_reflect (fun j ↦ (1 - α) ^ j) k]
  exact sum_one_sub_pow_le hα0 hα1 k

private lemma variant2_avg_bound
    {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {e : E ≃L[ℝ] F} {f : E → ℝ} {f_ξ : Ξ → E → ℝ}
    {σ_g σ_H f_inf L₀ L₁ M₀ M₁ ρ_low ρ_high θ_low θ_high α η : ℝ}
    {ξ : ℕ → Ω → Ξ} {lmo : E → E}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H)
    (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (hlmo : IsMeasurableLmo e η lmo)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hη0 : 0 < η)
    (hϑ : (1 / 2 : ℝ) ≤ descentCoeff L₁ η -
      (M₁ + 2 / 3 * M₁ * L₁ * η * Real.exp (L₁ * η)) * (η ^ 2 / α))
    (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    minExpectedGradNorm P e f (variant2Iterates f_ξ η α lmo ξ x₀ m₀) K ≤
      (f x₀ - f_inf) / ((η / 2) * ((K : ℝ) + 1)) +
      (2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
        2 * ((K : ℝ) + 1) * η * (ρ_high * Real.sqrt α * σ_g)) / ((η / 2) * ((K : ℝ) + 1)) +
      ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 / ((η / 2) * ((K : ℝ) + 1)) +
      2 * ((K : ℝ) + 1) * η *
        ((M₀ / 2 + M₁ / 3 * L₀ * η * Real.exp (L₁ * η)) * η ^ 2 / α) /
        ((η / 2) * ((K : ℝ) + 1)) +
      2 * ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H) /
        ((η / 2) * ((K : ℝ) + 1)) := by
  obtain ⟨xTilde, mTilde, εH, εg, hx_meas, _, hae_x, _, hx0, hm0, hx_succ,
      hεH_md, hεH_L2, hεH_var, hεg_md, hεg_L2, hεg_var, hunroll_ae⟩ :=
    exists_variant2_surrogate hgrad_var hhess_var hhess_lip hnc hξ hlmo α x₀ m₀ hm₀_meas
  have hL0_nn : 0 ≤ L₀ := hgrad_lip.nonneg_left
  have hL1_nn : 0 ≤ L₁ := hgrad_lip.nonneg_right
  have hM0_nn : 0 ≤ M₀ := hhess_lip.nonneg_left
  have hM1_nn : 0 ≤ M₁ := hhess_lip.nonneg_right
  have hgf_cont : Continuous (gradient f) := hhess_lip.continuous_gradient
  have hHf_cont : Continuous (TauCeti.hessianOperator f) :=
    continuous_hessianOperator_of_isRelaxedHessianLipschitz hhess_lip
  have hstep_tilde : ∀ k ω,
      IsLmoStep e η (xTilde k ω) (mTilde k ω) (xTilde (k + 1) ω) := fun k ω ↦ by
    rw [hx_succ k ω]
    exact hlmo.isLmoStep (xTilde k ω) (mTilde k ω)
  have hstep_norm : ∀ k ω, ‖e (xTilde (k + 1) ω - xTilde k ω)‖ ≤ η := fun k ω ↦
    (hstep_tilde k ω).norm_sub_le
  let gNorm : ℕ → Ω → ℝ := fun k ω ↦ ‖dualOfInner e (gradient f (xTilde k ω))‖
  let Bg : ℕ → ℝ := fun k ↦ ‖dualOfInner e (gradient f x₀)‖ +
    (L₀ + L₁ * ‖dualOfInner e (gradient f x₀)‖) * Real.exp (L₁ * ((k : ℝ) * η)) * ((k : ℝ) * η)
  have hgNorm_le : ∀ k ω, gNorm k ω ≤ Bg k := fun k ω ↦ by
    have hb := norm_dualOfInner_gradient_iterate_le hgrad_lip (x := fun j ↦ xTilde j ω)
      (fun j ↦ hstep_norm j ω) k
    rwa [hx0 ω] at hb
  have hgNorm_int : ∀ k, Integrable (gNorm k) P := fun k ↦ by
    have hmeas : Measurable (gNorm k) :=
      ((continuous_norm.comp ((NonsmoothOptimization.continuous_dualOfInner e).comp
        hgf_cont)).measurable).comp ((hx_meas k).mono (ℱ.le k) le_rfl)
    exact Integrable.of_bound hmeas.aestronglyMeasurable (Bg k) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hgNorm_le k ω)
  let G : ℕ → ℝ := fun k ↦ ∫ ω, gNorm k ω ∂P
  have hG_nn : ∀ k, 0 ≤ G k := fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _
  let C₀ : ℝ := (M₀ / 2 + M₁ / 3 * L₀ * η * Real.exp (L₁ * η)) * η ^ 2
  let C₁ : ℝ := (M₁ / 2 + M₁ / 3 * L₁ * η * Real.exp (L₁ * η)) * η ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have htaylor_pt : ∀ t ω,
      ‖dualOfInner e (secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω))‖ ≤
        C₀ + C₁ * gNorm (t + 1) ω := fun t ω ↦ by
    have hst := norm_dualOfInner_secondOrderTaylorErr_le hgrad_lip hhess_lip
      (xTilde t ω) (xTilde (t + 1) ω)
    have hdiff : ‖e (xTilde t ω - xTilde (t + 1) ω)‖ ≤ η := by
      rw [← neg_sub (xTilde (t + 1) ω) (xTilde t ω), map_neg, norm_neg]
      exact hstep_norm t ω
    have hc1 : 0 ≤ M₀ + M₁ * gNorm (t + 1) ω := by positivity
    have hc2 : 0 ≤ L₀ + L₁ * gNorm (t + 1) ω := by positivity
    have h1 : ((M₀ + M₁ * gNorm (t + 1) ω) / 2) *
          ‖e (xTilde t ω - xTilde (t + 1) ω)‖ ^ 2 ≤
        ((M₀ + M₁ * gNorm (t + 1) ω) / 2) * η ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (by positivity)
    have h2 : (M₁ / 3) * (L₀ + L₁ * gNorm (t + 1) ω) *
          Real.exp (L₁ * ‖e (xTilde t ω - xTilde (t + 1) ω)‖) *
          ‖e (xTilde t ω - xTilde (t + 1) ω)‖ ^ 3 ≤
        (M₁ / 3) * (L₀ + L₁ * gNorm (t + 1) ω) * Real.exp (L₁ * η) * η ^ 3 := by
      gcongr
    refine hst.trans ((add_le_add h1 h2).trans_eq ?_)
    simp only [C₀, C₁, gNorm]
    ring
  have htaylor_int : ∀ t,
      Integrable (fun ω ↦ secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)) P := fun t ↦ by
    have hmeas : Measurable (fun ω ↦ secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)) := by
      have hx_t : Measurable (xTilde t) := (hx_meas t).mono (ℱ.le t) le_rfl
      have hx_s : Measurable (xTilde (t + 1)) := (hx_meas (t + 1)).mono (ℱ.le (t + 1)) le_rfl
      have h1 : Measurable (fun ω ↦ gradient f (xTilde t ω)) := hgf_cont.measurable.comp hx_t
      have h2 : Measurable (fun ω ↦ gradient f (xTilde (t + 1) ω)) :=
        hgf_cont.measurable.comp hx_s
      have h3 : Measurable (fun ω ↦
          TauCeti.hessianOperator f (xTilde (t + 1) ω) (xTilde t ω - xTilde (t + 1) ω)) :=
        ((hHf_cont.comp continuous_fst).clm_apply continuous_snd).measurable.comp
          (hx_s.prodMk (hx_t.sub hx_s))
      simp_rw [secondOrderTaylorErr_def]
      exact (h1.sub h2).sub h3
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (‖(e : E →L[ℝ] F)‖ * (C₀ + C₁ * Bg (t + 1))) (.of_forall fun ω ↦ ?_)
    calc ‖secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)‖
        ≤ ‖(e : E →L[ℝ] F)‖ *
            ‖dualOfInner e (secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω))‖ :=
          norm_le_opNorm_mul_dualOfInner e _
      _ ≤ ‖(e : E →L[ℝ] F)‖ * (C₀ + C₁ * gNorm (t + 1) ω) :=
          mul_le_mul_of_nonneg_left (htaylor_pt t ω) (norm_nonneg _)
      _ ≤ ‖(e : E →L[ℝ] F)‖ * (C₀ + C₁ * Bg (t + 1)) := by
          gcongr; exact hgNorm_le (t + 1) ω
  have herr_int : ∀ k,
      Integrable (fun ω ↦ ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖) P := fun k ↦ by
    have hm₀_diff_int : Integrable (fun ω ↦ m₀ ω - gradient f x₀) P :=
      (hm₀_int.div_const ρ_low).mono'
        ((hm₀_meas.mono (ℱ.le 0) le_rfl).sub measurable_const).aestronglyMeasurable
        (.of_forall fun ω ↦ hnc.norm_le_dual_div _)
    let rhs : Ω → E := fun ω ↦ (1 - α) ^ k • (m₀ ω - gradient f x₀) +
      ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
        secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω) +
      ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • εH t ω +
      ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • εg t ω
    have hrhs_int : Integrable rhs P :=
      (((hm₀_diff_int.smul _).add (integrable_finsetSum _ fun t _ ↦
          (htaylor_int t).smul _)).add
        (integrable_finsetSum _ fun t _ ↦ ((hεH_L2 t).integrable one_le_two).smul _)).add
        (integrable_finsetSum _ fun t _ ↦ ((hεg_L2 t).integrable one_le_two).smul _)
    have hdual_int : Integrable (fun ω ↦ ‖dualOfInner e (rhs ω)‖) P := by
      simpa only [dualOfInnerCLM_apply] using ((dualOfInnerCLM e).integrable_comp hrhs_int).norm
    refine hdual_int.congr ?_
    filter_upwards [hunroll_ae k] with ω hω
    dsimp only [rhs]
    rw [hω]
  have herr_exp_le : ∀ k,
      ∫ ω, ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖ ∂P ≤
        (1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
        C₀ / α +
        C₁ * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G (t + 1) +
        (ρ_high / θ_low) * (η / Real.sqrt α) * σ_H +
        ρ_high * Real.sqrt α * σ_g := fun k ↦ by
    let t0 : Ω → E := fun ω ↦ (1 - α) ^ k • (m₀ ω - gradient f x₀)
    let TZ : Ω → E := fun ω ↦ ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
      secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)
    let TH : Ω → E := fun ω ↦ ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • εH t ω
    let Tg : Ω → E := fun ω ↦ ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • εg t ω
    have hZ_int : Integrable (fun ω ↦
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω)) P :=
      integrable_finsetSum _ fun t _ ↦ ((integrable_const C₀).add
        ((hgNorm_int (t + 1)).const_mul C₁)).const_mul _
    have hTH_int : Integrable (fun ω ↦ ρ_high * ‖TH ω‖) P :=
      ((integrable_finsetSum _ fun t _ ↦
        ((hεH_L2 t).integrable one_le_two).smul _).norm).const_mul _
    have hTg_int : Integrable (fun ω ↦ ρ_high * ‖Tg ω‖) P :=
      ((integrable_finsetSum _ fun t _ ↦
        ((hεg_L2 t).integrable one_le_two).smul _).norm).const_mul _
    have hpt_ae : (fun ω ↦ ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖) ≤ᵐ[P]
        fun ω ↦ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
          (∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω)) +
          ρ_high * ‖TH ω‖ + ρ_high * ‖Tg ω‖ := by
      filter_upwards [hunroll_ae k] with ω hω
      have hlin : dualOfInner e (mTilde k ω - gradient f (xTilde k ω)) =
          dualOfInner e (t0 ω) + dualOfInner e (TZ ω) + dualOfInner e (TH ω) +
          dualOfInner e (Tg ω) := by
        rw [hω]
        simp only [← dualOfInnerCLM_apply, map_add]
        rfl
      have h0 : ‖dualOfInner e (t0 ω)‖ =
          (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ := by
        simp only [t0, dualOfInner_smul, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _)]
      have hZ : ‖dualOfInner e (TZ ω)‖ ≤
          ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω) := by
        have hsum_eq : dualOfInner e (TZ ω) =
            ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) •
              dualOfInner e (secondOrderTaylorErr f (xTilde t ω) (xTilde (t + 1) ω)) := by
          simp only [TZ, ← dualOfInnerCLM_apply, map_sum, map_smul]
        rw [hsum_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _)]
        exact mul_le_mul_of_nonneg_left (htaylor_pt t ω)
          (pow_nonneg (sub_nonneg.mpr hα1) _)
      have hH : ‖dualOfInner e (TH ω)‖ ≤ ρ_high * ‖TH ω‖ := hnc.dual_le_rho_high_mul _
      have hg : ‖dualOfInner e (Tg ω)‖ ≤ ρ_high * ‖Tg ω‖ := hnc.dual_le_rho_high_mul _
      calc ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖
          = ‖dualOfInner e (t0 ω) + dualOfInner e (TZ ω) + dualOfInner e (TH ω) +
              dualOfInner e (Tg ω)‖ := by rw [hlin]
        _ ≤ ‖dualOfInner e (t0 ω)‖ + ‖dualOfInner e (TZ ω)‖ + ‖dualOfInner e (TH ω)‖ +
              ‖dualOfInner e (Tg ω)‖ := by
            linarith [norm_add_le
                (dualOfInner e (t0 ω) + dualOfInner e (TZ ω) + dualOfInner e (TH ω))
                (dualOfInner e (Tg ω)),
              norm_add_le (dualOfInner e (t0 ω) + dualOfInner e (TZ ω)) (dualOfInner e (TH ω)),
              norm_add_le (dualOfInner e (t0 ω)) (dualOfInner e (TZ ω))]
        _ ≤ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
              (∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω)) +
              ρ_high * ‖TH ω‖ + ρ_high * ‖Tg ω‖ := by linarith
    have hc_int : Integrable
        (fun ω : Ω ↦ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P :=
      hm₀_int.const_mul _
    have hint_rhs := ((hc_int.add hZ_int).add hTH_int).add hTg_int
    have hint_mono := integral_mono_ae (herr_int k) hint_rhs hpt_ae
    have hint_add1 := integral_add ((hc_int.add hZ_int).add hTH_int) hTg_int
    have hint_add2 := integral_add (hc_int.add hZ_int) hTH_int
    have hint_add3 := integral_add hc_int hZ_int
    simp only [Pi.add_apply] at hint_add1 hint_add2 hint_add3 hint_mono
    rw [hint_add1, hint_add2, hint_add3, integral_const_mul] at hint_mono
    have hEZ : ∫ ω, (∑ t ∈ Finset.range k,
          (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω)) ∂P ≤
        C₀ / α + C₁ * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G (t + 1) := by
      have hterm_int : ∀ t ∈ Finset.range k,
          Integrable (fun ω ↦ (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω)) P := fun t _ ↦
        ((integrable_const C₀).add ((hgNorm_int (t + 1)).const_mul C₁)).const_mul _
      rw [integral_finsetSum _ hterm_int]
      have hterm_eq : ∀ t ∈ Finset.range k,
          ∫ ω, (1 - α) ^ (k - t) * (C₀ + C₁ * gNorm (t + 1) ω) ∂P =
            (1 - α) ^ (k - t) * C₀ + C₁ * ((1 - α) ^ (k - t) * G (t + 1)) := fun t _ ↦ by
        rw [integral_const_mul,
          integral_add (integrable_const C₀) ((hgNorm_int (t + 1)).const_mul C₁),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        dsimp only [G]; ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      have hC0_bd : (∑ t ∈ Finset.range k, (1 - α) ^ (k - t)) * C₀ ≤ (1 / α) * C₀ :=
        mul_le_mul_of_nonneg_right (sum_one_sub_pow_sub_le hα0 hα1 k) hC₀_nn
      linarith [show (1 / α) * C₀ = C₀ / α by ring]
    have hETH : ∫ ω, ρ_high * ‖TH ω‖ ∂P ≤ (ρ_high / θ_low) * (η / Real.sqrt α) * σ_H := by
      rw [integral_const_mul]
      have hm := expected_norm_weighted_mds_le hεH_md hεH_L2
        (fun t ↦ (1 - α) ^ (k - t)) (fun _ ↦ (σ_H * η / θ_low) ^ 2) hεH_var k
      have hsq_bd : Real.sqrt (∑ t ∈ Finset.range k,
            ((1 - α) ^ (k - t)) ^ 2 * (σ_H * η / θ_low) ^ 2) ≤
          (η / Real.sqrt α) * σ_H / θ_low := by
        have hsum_le : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 * (σ_H * η / θ_low) ^ 2 ≤
            (1 / α) * (σ_H * η / θ_low) ^ 2 := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          simpa only [← pow_mul, mul_comm _ 2] using sum_one_sub_sq_pow_shift_le hα0 hα1 k
        refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
        have hσ_nn : 0 ≤ σ_H := hhess_var.nonneg
        rw [Real.sqrt_mul (div_nonneg zero_le_one hα0.le),
          Real.sqrt_sq (div_nonneg (mul_nonneg hσ_nn hη0.le) hnc.theta_low_pos.le),
          Real.sqrt_div zero_le_one, Real.sqrt_one]
        ring
      calc ρ_high * ∫ ω, ‖TH ω‖ ∂P
          ≤ ρ_high * ((η / Real.sqrt α) * σ_H / θ_low) :=
            mul_le_mul_of_nonneg_left (hm.trans hsq_bd) hnc.rho_high_pos.le
        _ = (ρ_high / θ_low) * (η / Real.sqrt α) * σ_H := by ring
    have hETg : ∫ ω, ρ_high * ‖Tg ω‖ ∂P ≤ ρ_high * Real.sqrt α * σ_g := by
      rw [integral_const_mul]
      have hm := expected_norm_weighted_mds_le hεg_md hεg_L2
        (fun t ↦ (1 - α) ^ (k - 1 - t) * α) (fun _ ↦ σ_g ^ 2) hεg_var k
      have hsq_bd : Real.sqrt (∑ t ∈ Finset.range k,
            ((1 - α) ^ (k - 1 - t) * α) ^ 2 * σ_g ^ 2) ≤ Real.sqrt α * σ_g := by
        have hsum_le : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) ^ 2 * σ_g ^ 2 ≤
            α * σ_g ^ 2 := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          simpa only [mul_pow, ← pow_mul, mul_comm _ 2] using
            sum_one_sub_sq_pow_mul_sq_le hα0 hα1 k
        refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
        rw [Real.sqrt_mul hα0.le, Real.sqrt_sq hgrad_var.nonneg]
      calc ρ_high * ∫ ω, ‖Tg ω‖ ∂P
          ≤ ρ_high * (Real.sqrt α * σ_g) :=
            mul_le_mul_of_nonneg_left (hm.trans hsq_bd) hnc.rho_high_pos.le
        _ = ρ_high * Real.sqrt α * σ_g := by ring
    linarith
  have hstep1 := lmo_expected_sum_descent_le hgrad_lip hbdd (fun _ ↦ hη0.le) hstep_tilde K
    (by simp_rw [hx0]; exact integrable_const _) (fun k _ ↦ hgNorm_int k) (fun k _ ↦ herr_int k)
  have hf0_eq : ∫ ω, (f (xTilde 0 ω) - f_inf) ∂P = f x₀ - f_inf := by
    simp_rw [hx0, integral_const, probReal_univ, one_smul]
  have hsum_L0 : (L₀ / 2) * ∑ k ∈ Finset.range (K + 1), Real.exp (L₁ * η) * η ^ 2 =
      ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsum_err : ∑ k ∈ Finset.range (K + 1),
        η * ∫ ω, ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖ ∂P ≤
      (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      ((K : ℝ) + 1) * η * (C₀ / α) +
      (η * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k +
      ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H +
        ρ_high * Real.sqrt α * σ_g) := by
    have hsum1 : ∑ k ∈ Finset.range (K + 1),
          η * ∫ ω, ‖dualOfInner e (mTilde k ω - gradient f (xTilde k ω))‖ ∂P ≤
        ∑ k ∈ Finset.range (K + 1),
          η * ((1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
            C₀ / α + C₁ * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G (t + 1) +
            (ρ_high / θ_low) * (η / Real.sqrt α) * σ_H + ρ_high * Real.sqrt α * σ_g) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (herr_exp_le k) hη0.le
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hsum1
    have h1 : ∑ k ∈ Finset.range (K + 1),
          η * ((1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P)) ≤
        (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hb := mul_le_mul_of_nonneg_right (sum_one_sub_pow_le hα0 hα1 (K + 1))
        (integral_nonneg (μ := P) fun ω ↦ norm_nonneg (dualOfInner e (m₀ ω - gradient f x₀)))
      calc η * ((∑ k ∈ Finset.range (K + 1), (1 - α) ^ k) *
              (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P))
          ≤ η * ((1 / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P)) :=
            mul_le_mul_of_nonneg_left hb hη0.le
        _ = (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) := by ring
    have h2 : ∑ k ∈ Finset.range (K + 1),
          η * (C₁ * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G (t + 1)) ≤
        (η * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hd := double_sum_one_sub_pow_succ_le hα0 hα1 hG_nn K
      calc η * (C₁ * ∑ k ∈ Finset.range (K + 1),
              ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G (t + 1))
          ≤ η * (C₁ * ((1 / α) * ∑ k ∈ Finset.range (K + 1), G k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC₁_nn) hη0.le
        _ = (η * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k := by ring
    have h3 : ((K : ℝ) + 1) * (η * (C₀ / α)) = ((K : ℝ) + 1) * η * (C₀ / α) := by ring
    have h4 : ((K : ℝ) + 1) * (η * (ρ_high / θ_low * (η / Real.sqrt α) * σ_H)) +
          ((K : ℝ) + 1) * (η * (ρ_high * Real.sqrt α * σ_g)) =
        ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H +
          ρ_high * Real.sqrt α * σ_g) := by ring
    linarith
  rw [hf0_eq, hsum_L0, ← Finset.mul_sum] at hstep1
  have hcomb : (η / 2) * ∑ k ∈ Finset.range (K + 1), G k ≤
      (f x₀ - f_inf) + 2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 +
      2 * ((K : ℝ) + 1) * η * (C₀ / α) +
      2 * ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H +
        ρ_high * Real.sqrt α * σ_g) := by
    have hcoeff_eq : descentCoeff L₁ η - 2 * C₁ / α =
        descentCoeff L₁ η - (M₁ + 2 / 3 * M₁ * L₁ * η * Real.exp (L₁ * η)) * (η ^ 2 / α) := by
      simp only [C₁]; ring
    have hG_sum_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1), G k := Finset.sum_nonneg fun k _ ↦ hG_nn k
    have hlhs_le : (η / 2) * ∑ k ∈ Finset.range (K + 1), G k ≤
        η * (descentCoeff L₁ η - 2 * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k := by
      have hhalf : 1 / 2 ≤ descentCoeff L₁ η - 2 * C₁ / α := hcoeff_eq ▸ hϑ
      nlinarith [mul_le_mul_of_nonneg_left hhalf hη0.le]
    have hlhs_eq : η * (descentCoeff L₁ η - 2 * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k =
        η * descentCoeff L₁ η * ∑ k ∈ Finset.range (K + 1), G k -
          2 * ((η * C₁ / α) * ∑ k ∈ Finset.range (K + 1), G k) := by ring
    change η * descentCoeff L₁ η * ∑ k ∈ Finset.range (K + 1), G k ≤ _ at hstep1
    linarith
  have hN_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden_pos : 0 < (η / 2) * ((K : ℝ) + 1) := by positivity
  have havg_le : ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), G k ≤
      ((f x₀ - f_inf) + 2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
        ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 +
        2 * ((K : ℝ) + 1) * η * (C₀ / α) +
        2 * ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H +
          ρ_high * Real.sqrt α * σ_g)) / ((η / 2) * ((K : ℝ) + 1)) := by
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hcomb hden_pos.le)
    field_simp [hη0.ne', hN_pos.ne']
  have hmin_eq : minExpectedGradNorm P e f (variant2Iterates f_ξ η α lmo ξ x₀ m₀) K =
      minExpectedGradNorm P e f xTilde K := by
    simp only [minExpectedGradNorm_apply]
    refine Finset.inf'_congr Finset.nonempty_range_add_one rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards [hae_x k] with ω hω
    rw [hω]
  have hmin_le := hmin_eq ▸ (minExpectedGradNorm_le_avg P e f xTilde K).trans havg_le
  refine hmin_le.trans_eq ?_
  dsimp only [C₀]
  ring

end Helpers

/-! ### Section 3: Convergence Guarantee and Nonconvex Concrete Witness -/

section MainTheorem

/-- Convergence of endpoint Hessian-corrected LMO momentum under symmetric `(L₀, L₁)`-gradient
and `(M₀, M₁)`-Hessian relaxed smoothness in an arbitrary norm. -/
theorem variant2_convergence
    {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {e : E ≃L[ℝ] F} {f : E → ℝ} {f_ξ : Ξ → E → ℝ}
    {σ_g σ_H f_inf L₀ L₁ M₀ M₁ ρ_low ρ_high θ_low θ_high : ℝ}
    {ξ : ℕ → Ω → Ξ} {lmo : E → E}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H)
    (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f) (hM₁ : 0 < M₁)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ (Real.sqrt M₁)⁻¹
    let α := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    IsMeasurableLmo e η lmo →
    minExpectedGradNorm P e f (variant2Iterates f_ξ η α lmo ξ x₀ m₀) K ≤
      2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
      4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
        ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
      2 * hat_eta ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) *
        (M₀ + 2 / 3 * M₁ * hat_eta * L₀ * Real.exp (L₁ * hat_eta)) +
      4 * (ρ_high / θ_low) * (hat_eta * σ_H / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  dsimp only
  intro hlmo
  set hat_eta : ℝ := (1 / 3 : ℝ) * min L₁⁻¹ (Real.sqrt M₁)⁻¹
  set α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
  set η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
  obtain ⟨hhat_pos, hα0, hα1, hη0, hη_le, _, _, _, _, hϑ⟩ :=
    variant2_vartheta_ge_half hL₁ hM₁ K
  have havg := variant2_avg_bound hgrad_var hhess_var hbdd hgrad_lip hhess_lip hnc hξ hlmo
    hα0 hα1 hη0 hϑ x₀ m₀ hm₀_meas hm₀_int K
  have hL0_nn : 0 ≤ L₀ := hgrad_lip.nonneg_left
  have hM0_nn : 0 ≤ M₀ := hhess_lip.nonneg_left
  have hM1_nn : 0 ≤ M₁ := hhess_lip.nonneg_right
  have hN_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hN13_pos : (0 : ℝ) < ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
  have hN23_pos : (0 : ℝ) < ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
  have hN_split :
      ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) = (K : ℝ) + 1 := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hN23_sq : ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) = (((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num
  have hsqrt_α : Real.sqrt α = 1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [show α = (1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ 2 by
      simp only [α, hN23_sq, one_div, inv_pow]]
    exact Real.sqrt_sq (by positivity)
  have hexp_hat : Real.exp (L₁ * η) ≤ Real.exp (L₁ * hat_eta) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη_le hL₁.le)
  have ht1 : (f x₀ - f_inf) / ((η / 2) * ((K : ℝ) + 1)) =
      2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
    dsimp only [η]
    calc (f x₀ - f_inf) / ((hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) / 2) * ((K : ℝ) + 1))
        = (f x₀ - f_inf) / ((hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) / 2) *
            (((K : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((2 : ℝ) / 3))) := by rw [hN_split]
      _ = 2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
          field_simp [hhat_pos.ne', hN13_pos.ne', hN23_pos.ne']
  have ht2 : (2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
        2 * ((K : ℝ) + 1) * η * (ρ_high * Real.sqrt α * σ_g)) / ((η / 2) * ((K : ℝ) + 1)) =
      4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
        ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [hsqrt_α]
    dsimp only [α]
    have hη_ne : η ≠ 0 := hη0.ne'
    have hsplit : ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) / ((K : ℝ) + 1) =
        1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
      rw [div_eq_div_iff hN_pos.ne' hN13_pos.ne', one_mul, mul_comm]
      exact hN_split
    calc (2 * (η / (1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3))) *
            (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
          2 * ((K : ℝ) + 1) * η * (ρ_high * (1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) * σ_g)) /
          ((η / 2) * ((K : ℝ) + 1))
        = 4 * (((K : ℝ) + 1) ^ ((2 : ℝ) / 3) / ((K : ℝ) + 1)) *
            (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
          4 * ρ_high * σ_g / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
            field_simp [hη_ne, hN_pos.ne', hN13_pos.ne', hN23_pos.ne']; ring
      _ = 4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
            ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by rw [hsplit]; ring
  have ht3 : ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 /
        ((η / 2) * ((K : ℝ) + 1)) ≤
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    rw [show ((K : ℝ) + 1) * (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 /
        ((η / 2) * ((K : ℝ) + 1)) = η * L₀ * Real.exp (L₁ * η) by
      field_simp [hη0.ne', hN_pos.ne']]
    dsimp only [η]
    calc (hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)) * L₀ * Real.exp (L₁ * η)
        ≤ (hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)) * L₀ * Real.exp (L₁ * hat_eta) := by gcongr
      _ = hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := by ring
  have ht4 : 2 * ((K : ℝ) + 1) * η *
        ((M₀ / 2 + M₁ / 3 * L₀ * η * Real.exp (L₁ * η)) * η ^ 2 / α) /
        ((η / 2) * ((K : ℝ) + 1)) ≤
      2 * hat_eta ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) *
        (M₀ + 2 / 3 * M₁ * hat_eta * L₀ * Real.exp (L₁ * hat_eta)) := by
    rw [show 2 * ((K : ℝ) + 1) * η *
          ((M₀ / 2 + M₁ / 3 * L₀ * η * Real.exp (L₁ * η)) * η ^ 2 / α) /
          ((η / 2) * ((K : ℝ) + 1)) =
        (2 * hat_eta ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)) *
          (M₀ + 2 / 3 * M₁ * η * L₀ * Real.exp (L₁ * η)) by
      dsimp only [η, α]; field_simp [hη0.ne', hN_pos.ne', hN23_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  have ht5 : 2 * ((K : ℝ) + 1) * η * ((ρ_high / θ_low) * (η / Real.sqrt α) * σ_H) /
        ((η / 2) * ((K : ℝ) + 1)) =
      4 * (ρ_high / θ_low) * (hat_eta * σ_H / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
    rw [hsqrt_α]
    dsimp only [η]
    rw [hN23_sq]
    field_simp [hhat_pos.ne', hN_pos.ne', hN13_pos.ne', hnc.theta_low_pos.ne']
    ring
  exact havg.trans
    (add_le_add (add_le_add (add_le_add (add_le_add ht1.le ht2.le) ht3) ht4) ht5.le)

/-- Nonconvex concrete witness: endpoint Hessian-corrected LMO momentum instantiated on the
Welsch-regularized binary logistic regression objective on `EuclideanSpace ℝ (Fin 2)` over
`fairBoolMeasure` achieves explicit `O(K^(-1/3))` dual-gradient convergence in both `ℓ₂` and
`ℓ_∞`. -/
theorem variant2_logisticWelsch_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)),
      IsProbabilityMeasure P ∧
      IsIndependentSampleSeq ℱ P fairBoolMeasure (fun k (ω : ℕ → Bool) ↦ ω k) ∧
      ∀ (x₀ m₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
        let f := logisticWelschObj 1
        let f_ξ := logisticWelschSample 1
        let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
        let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
        let η : ℝ := (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
        let lmo₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun u ↦ (-η / ‖u‖) • u
        let lmoInf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))
        (minExpectedGradNorm P (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) f
            (variant2Iterates f_ξ η α lmo₂ ξ x₀ (fun _ ↦ m₀)) K ≤
          2 * f x₀ / ((1 / 3 : ℝ) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
          4 * (‖dualOfInner (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
              (m₀ - gradient f x₀)‖ + 1) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
          (1 / 3 : ℝ) * 5 * Real.exp (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
          2 * (1 / 3 : ℝ) ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) *
            (25 + 2 / 3 * (1 / 3 : ℝ) * 5 * Real.exp (1 / 3 : ℝ)) +
          4 * ((1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) ∧
        (minExpectedGradNorm P (PiLp.idCLE ℝ (Fin 2) 2 ⊤) f
            (variant2Iterates f_ξ η α lmoInf ξ x₀ (fun _ ↦ m₀)) K ≤
          2 * f x₀ / ((1 / 3 : ℝ) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
          4 * (‖dualOfInner (PiLp.idCLE ℝ (Fin 2) 2 ⊤) (m₀ - gradient f x₀)‖ +
              Real.sqrt 2) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
          (1 / 3 : ℝ) * 10 * Real.exp (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
          2 * (1 / 3 : ℝ) ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) *
            (100 + 2 / 3 * (1 / 3 : ℝ) * 10 * Real.exp (1 / 3 : ℝ)) +
          8 * ((1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) := by
  obtain ⟨hμD, _, _, hbdd, hgrad_var, hhess_var, _, _, hnc2, hncInf, hgl2, hhl2, _,
      hglInf, hhlInf, _⟩ := exists_logisticWelsch_witness
  have : IsProbabilityMeasure fairBoolMeasure := hμD
  obtain ⟨ℱ, P, hP, hξ⟩ := exists_independentSampleSeq fairBoolMeasure
  refine ⟨ℱ, P, hP, hξ, fun x₀ m₀ K ↦ ?_⟩
  dsimp only
  have hη_nn : 0 ≤ (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
  have hhat_eq : (1 / 3 : ℝ) * min (1 : ℝ)⁻¹ (Real.sqrt 1)⁻¹ = 1 / 3 := by norm_num
  have h2 := variant2_convergence hgrad_var hhess_var hbdd hgl2 one_pos hhl2 one_pos hnc2 hξ
    x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K
    (by simpa only [hhat_eq] using isMeasurableLmo_l2 hη_nn)
  have hInf := variant2_convergence hgrad_var hhess_var hbdd hglInf one_pos hhlInf one_pos
    hncInf hξ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K
    (by simpa only [hhat_eq] using isMeasurableLmo_linfty_fin2 hη_nn)
  rw [hhat_eq] at h2 hInf
  refine ⟨?_, ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul, sub_zero, mul_one, one_mul, div_one]
      using h2
  · refine hInf.trans_eq ?_
    simp only [integral_const, probReal_univ, one_smul, sub_zero, mul_one, one_mul]
    rw [show Real.sqrt 2 / (Real.sqrt 2)⁻¹ = 2 by
      rw [div_inv_eq_mul, Real.mul_self_sqrt (by norm_num)]]
    ring

end MainTheorem

end Papers.arxiv_2512_13227
end
