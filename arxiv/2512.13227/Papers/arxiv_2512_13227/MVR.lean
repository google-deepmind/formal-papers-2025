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
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Moments.Variance

/-!
# Momentum Variance Reduction LMO Methods (`arXiv:2512.13227v1`)

## Main declarations

* `mvrBetaState`, `mvrUpdateState`, `mvrLiteralState`, `mvrBetaState_one_sub`,
  `mvrUpdateIterates`, `mvrLiteralIterates`.
* `mvr_update_convergence`, `mvr_literal_convergence`,
  `mvr_update_logisticWelsch_witness`, `mvr_literal_logisticWelsch_witness`.

## Source correspondence

* Eq. (6) (`L325` vs Appendix F `L1408`): `mvrBetaState`, `mvrLiteralState`,
  `mvrUpdateState`.
* Theorem 4 (`L1372`): `mvr_update_convergence`,
  `mvr_literal_convergence`.

## Formalization notes

Main text `L325` uses `α_k ∇f_{ξ_{k+1}}(x_k)` while Appendix F `L1408` uses `x_{k+1}`; both are
proved. `L1361` (missing `ξ`), `L1453`, and `L1517` contain minor proof typos. Standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_13227

open Filter MeasureTheory NonsmoothOptimization Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: MARS / STORM Momentum Updates and LMO Step Properties -/

section Algorithm

variable {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General-`β` state trajectory `(x_k, m_k)` of MARS using base-point gradient evaluation
`m_{k+1} = (1 - α) • (m_k + (β / (1 - α)) • (∇f_{ξ_k}(x_{k+1}) - ∇f_{ξ_k}(x_k))) +
α • ∇f_{ξ_k}(x_k)`. -/
@[nolint defsWithUnderscore]
def mvrBetaState (f_ξ : Ξ → E → ℝ) (α β : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := mvrBetaState f_ξ α β lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
        (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
      α • gradient (f_ξ (ξ k ω)) st.1)

/-- Definitional unfolding of `mvrBetaState` as a primitive recursion. -/
theorem mvrBetaState_def (f_ξ : Ξ → E → ℝ) (α β : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrBetaState f_ξ α β lmo ξ x₀ m₀ k ω =
      Nat.rec (fun ω ↦ (x₀, m₀ ω)) (fun k ih ω ↦
        let st := ih ω
        let x_next := st.1 + lmo st.2
        (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
            (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
          α • gradient (f_ξ (ξ k ω)) st.1)) k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mvrBetaState, ih]

/-- Initial state of `mvrBetaState`. -/
@[simp, grind =]
theorem mvrBetaState_zero (f_ξ : Ξ → E → ℝ) (α β : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    mvrBetaState f_ξ α β lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

/-- One-step recursion of `mvrBetaState`. -/
@[simp, grind =]
theorem mvrBetaState_succ (f_ξ : Ξ → E → ℝ) (α β : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrBetaState f_ξ α β lmo ξ x₀ m₀ (k + 1) ω =
      let st := mvrBetaState f_ξ α β lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
          (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
        α • gradient (f_ξ (ξ k ω)) st.1) := by rfl

/-- Endpoint-gradient MVR state trajectory `(x_k, m_k)` with `β = 1 - α`:
`m_{k+1} = (1 - α) • (m_k + (∇f_{ξ_k}(x_{k+1}) - ∇f_{ξ_k}(x_k))) + α • ∇f_{ξ_k}(x_{k+1})`. -/
@[nolint defsWithUnderscore]
def mvrUpdateState (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
      α • gradient (f_ξ (ξ k ω)) x_next)

/-- Definitional unfolding of `mvrUpdateState` as a primitive recursion. -/
theorem mvrUpdateState_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω =
      Nat.rec (fun ω ↦ (x₀, m₀ ω)) (fun k ih ω ↦
        let st := ih ω
        let x_next := st.1 + lmo st.2
        (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next -
            gradient (f_ξ (ξ k ω)) st.1)) +
          α • gradient (f_ξ (ξ k ω)) x_next)) k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mvrUpdateState, ih]

/-- Initial state of `mvrUpdateState`. -/
@[simp, grind =]
theorem mvrUpdateState_zero (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    mvrUpdateState f_ξ α lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

/-- One-step recursion of `mvrUpdateState`. -/
@[simp, grind =]
theorem mvrUpdateState_succ (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrUpdateState f_ξ α lmo ξ x₀ m₀ (k + 1) ω =
      let st := mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by rfl

/-- Base-point MVR state trajectory `(x_k, m_k)` with `β = 1 - α` (division-free):
`m_{k+1} = (1 - α) • (m_k + (∇f_{ξ_k}(x_{k+1}) - ∇f_{ξ_k}(x_k))) + α • ∇f_{ξ_k}(x_k)`. -/
@[nolint defsWithUnderscore]
def mvrLiteralState (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
      α • gradient (f_ξ (ξ k ω)) st.1)

/-- Definitional unfolding of `mvrLiteralState` as a primitive recursion. -/
theorem mvrLiteralState_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω =
      Nat.rec (fun ω ↦ (x₀, m₀ ω)) (fun k ih ω ↦
        let st := ih ω
        let x_next := st.1 + lmo st.2
        (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next -
            gradient (f_ξ (ξ k ω)) st.1)) +
          α • gradient (f_ξ (ξ k ω)) st.1)) k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mvrLiteralState, ih]

/-- Initial state of `mvrLiteralState`. -/
@[simp, grind =]
theorem mvrLiteralState_zero (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    mvrLiteralState f_ξ α lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

/-- One-step recursion of `mvrLiteralState`. -/
@[simp, grind =]
theorem mvrLiteralState_succ (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrLiteralState f_ξ α lmo ξ x₀ m₀ (k + 1) ω =
      let st := mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
        α • gradient (f_ξ (ξ k ω)) st.1) := by rfl

/-- When `α ≠ 1`, `mvrBetaState` with `β = 1 - α` equals `mvrLiteralState`. -/
theorem mvrBetaState_one_sub (f_ξ : Ξ → E → ℝ) {α : ℝ} (hα : α ≠ 1) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) :
    mvrBetaState f_ξ α (1 - α) lmo ξ x₀ m₀ = mvrLiteralState f_ξ α lmo ξ x₀ m₀ := by
  funext k ω
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  induction k with
  | zero => rfl
  | succ k ih => simp [mvrBetaState_succ, mvrLiteralState_succ, ih, div_self h1α]

/-- Iterate sequence `x_k` generated by `mvrUpdateState`. -/
@[nolint defsWithUnderscore]
def mvrUpdateIterates (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).1

/-- Definitional unfolding of `mvrUpdateIterates`. -/
theorem mvrUpdateIterates_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    mvrUpdateIterates f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Pointwise evaluation of `mvrUpdateIterates`. -/
@[simp, grind =]
theorem mvrUpdateIterates_apply (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrUpdateIterates f_ξ α lmo ξ x₀ m₀ k ω =
      (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Momentum sequence `m_k` generated by `mvrUpdateState`. -/
@[nolint defsWithUnderscore]
def mvrUpdateMomentum (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).2

/-- Definitional unfolding of `mvrUpdateMomentum`. -/
theorem mvrUpdateMomentum_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    mvrUpdateMomentum f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Pointwise evaluation of `mvrUpdateMomentum`. -/
@[simp, grind =]
theorem mvrUpdateMomentum_apply (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrUpdateMomentum f_ξ α lmo ξ x₀ m₀ k ω =
      (mvrUpdateState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Iterate sequence `x_k` generated by `mvrLiteralState`. -/
@[nolint defsWithUnderscore]
def mvrLiteralIterates (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).1

/-- Definitional unfolding of `mvrLiteralIterates`. -/
theorem mvrLiteralIterates_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    mvrLiteralIterates f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Pointwise evaluation of `mvrLiteralIterates`. -/
@[simp, grind =]
theorem mvrLiteralIterates_apply (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrLiteralIterates f_ξ α lmo ξ x₀ m₀ k ω =
      (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Momentum sequence `m_k` generated by `mvrLiteralState`. -/
@[nolint defsWithUnderscore]
def mvrLiteralMomentum (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).2

/-- Definitional unfolding of `mvrLiteralMomentum`. -/
theorem mvrLiteralMomentum_def (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    mvrLiteralMomentum f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Pointwise evaluation of `mvrLiteralMomentum`. -/
@[simp, grind =]
theorem mvrLiteralMomentum_apply (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    mvrLiteralMomentum f_ξ α lmo ξ x₀ m₀ k ω =
      (mvrLiteralState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Each step of `mvrUpdateIterates` satisfies `IsLmoStep e η`. -/
theorem isLmoStep_mvrUpdateIterates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (α : ℝ) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    IsLmoStep e η (mvrUpdateIterates f_ξ α lmo ξ x₀ m₀ k ω)
      (mvrUpdateMomentum f_ξ α lmo ξ x₀ m₀ k ω)
      (mvrUpdateIterates f_ξ α lmo ξ x₀ m₀ (k + 1) ω) := by
  simpa only [mvrUpdateIterates_apply, mvrUpdateMomentum_apply, mvrUpdateState_succ] using
    hlmo.isLmoStep _ _

/-- Each step of `mvrLiteralIterates` satisfies `IsLmoStep e η`. -/
theorem isLmoStep_mvrLiteralIterates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (α : ℝ) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    IsLmoStep e η (mvrLiteralIterates f_ξ α lmo ξ x₀ m₀ k ω)
      (mvrLiteralMomentum f_ξ α lmo ξ x₀ m₀ k ω)
      (mvrLiteralIterates f_ξ α lmo ξ x₀ m₀ (k + 1) ω) := by
  simpa only [mvrLiteralIterates_apply, mvrLiteralMomentum_apply, mvrLiteralState_succ] using
    hlmo.isLmoStep _ _

end Algorithm

/-! ### Section 2: Numerical Bounds, Geometric Sums, and Second-Moment Lemma -/

section Helpers

private lemma exp_one_third_lt : Real.exp ((1 : ℝ) / 3) < (1.4 : ℝ) := by
  by_contra h
  have hpow := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3
  have hexp3 : (Real.exp ((1 : ℝ) / 3)) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [Real.exp_one_lt_d9, hexp3, show (1.4 : ℝ) ^ 3 = 2.744 by norm_num]

private lemma exp_six_div_33sq_lt : Real.exp (6 / (33 : ℝ) ^ 2) < (1.01 : ℝ) := by
  have h1 : 1 - 6 / (33 : ℝ) ^ 2 ≤ Real.exp (-(6 / (33 : ℝ) ^ 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(6 / (33 : ℝ) ^ 2))
  have h2 := (show Real.exp (6 / (33 : ℝ) ^ 2) = (Real.exp (-(6 / (33 : ℝ) ^ 2)))⁻¹ by
    rw [Real.exp_neg, inv_inv]).trans_le (inv_anti₀ (by norm_num) h1)
  linarith

private lemma sqrt_two_lt : Real.sqrt 2 < (1.42 : ℝ) :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

private lemma mvr_vartheta_ge_half {L₁ ℒ₁ ρ_low ρ_high η α : ℝ}
    (hL₁ : 0 < L₁) (hℒ₁ : 0 < ℒ₁) (hρ_l : 0 < ρ_low) (hρ_le : ρ_low ≤ ρ_high)
    (hη : 0 ≤ η) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL₁_bd : L₁ * η ≤ 1 / 3) (hℒ₁_bd : (ρ_high / ρ_low) * ℒ₁ * (η / α) ≤ 1 / 33) :
    (1 / 2 : ℝ) ≤ descentCoeff L₁ η -
      4 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α) := by
  have hρ_h : 0 < ρ_high := hρ_l.trans_le hρ_le
  have hη_div_le : ℒ₁ * (η / α) ≤ 1 / 33 := by
    have hle := le_mul_of_one_le_left (by positivity : 0 ≤ ℒ₁ * (η / α))
      ((one_le_div hρ_l).mpr hρ_le)
    linarith
  have hℒ₁η : ℒ₁ * η ≤ 1 / 33 :=
    (mul_le_mul_of_nonneg_left (le_div_self hη hα0 hα1) hℒ₁.le).trans hη_div_le
  have hterm1 : Real.exp (L₁ * η) * (L₁ * η / 2) ≤ (7 / 30 : ℝ) :=
    (mul_le_mul ((Real.exp_le_exp.mpr hL₁_bd).trans exp_one_third_lt.le)
      (div_le_div_of_nonneg_right hL₁_bd two_pos.le) (by positivity) (by norm_num)).trans_eq
      (by norm_num)
  have hexp2 : Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) ≤ (1.01 : ℝ) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ℒ₁ * η) hℒ₁η 2
    exact (Real.exp_le_exp.mpr (by nlinarith [show (ℒ₁ * η) ^ 2 = ℒ₁ ^ 2 * η ^ 2 by ring] :
      6 * ℒ₁ ^ 2 * η ^ 2 ≤ 6 / (33 : ℝ) ^ 2)).trans exp_six_div_33sq_lt.le
  have hterm2 : 4 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
      Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α) ≤ 4 * (1.42 : ℝ) * (1 / 33) * (1.01 : ℝ) := by
    have h1 : 4 * Real.sqrt 2 * ((ρ_high / ρ_low) * ℒ₁ * (η / α)) *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) ≤ 4 * (1.42 : ℝ) * (1 / 33 : ℝ) * (1.01 : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left sqrt_two_lt.le (by norm_num))
        hℒ₁_bd (by positivity) (by norm_num)) hexp2 (Real.exp_pos _).le (by norm_num)
    linarith [show 4 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α) =
      4 * Real.sqrt 2 * ((ρ_high / ρ_low) * ℒ₁ * (η / α)) *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) by ring]
  rw [descentCoeff_apply]; linarith

private lemma one_sub_add_sqrt_div_le {α : ℝ} (hα0 : 0 < α) :
    (1 - α) / Real.sqrt α + 1 ≤ (5 / 4 : ℝ) / Real.sqrt α := by
  have hs0 : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  rw [div_add_one hs0.ne', div_le_div_iff_of_pos_right hs0]
  nlinarith [sq_nonneg (Real.sqrt α - 1 / 2), Real.sq_sqrt hα0.le]

private lemma double_sum_one_sub_pow_pred_left_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * a t ≤
      (1 / α) * ∑ k ∈ Finset.range (K + 1), a k := by
  have hswap : ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * a t =
      ∑ t ∈ Finset.range (K + 1),
        (∑ k ∈ Finset.Ico (t + 1) (K + 1), (1 - α) ^ (k - 1 - t)) * a t := by
    rw [Finset.sum_congr rfl fun k hk ↦ show ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * a t =
        ∑ t ∈ Finset.range (K + 1), if t < k then (1 - α) ^ (k - 1 - t) * a t else 0 from by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; have := Finset.mem_range.mp hk
      simp only [Finset.mem_range, Finset.mem_filter]; omega]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (ha t)
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [show ∀ j : ℕ, t + 1 + j - 1 - t = j by omega] using
    sum_one_sub_pow_le hα0 hα1 (K + 1 - (t + 1))

private lemma sum_one_sub_mul_alpha_le {α : ℝ} (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * α ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hrew : ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * α =
        (1 - α) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have := Finset.mem_range.mp ht; rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ']; ring
    rw [hrew]; nlinarith [sub_nonneg.mpr hα1]

private lemma mvr_schedule_properties {L₁ ℒ₁ ρ_low ρ_high : ℝ}
    (hL₁ : 0 < L₁) (hℒ₁ : 0 < ℒ₁) (hρ_l : 0 < ρ_low) (hρ_h : 0 < ρ_high) (K : ℕ) :
    let N : ℝ := (K : ℝ) + 1
    let hat_eta : ℝ := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
    let α : ℝ := 1 / N ^ ((2 : ℝ) / 3)
    let η : ℝ := hat_eta / N ^ ((2 : ℝ) / 3)
    1 ≤ N ∧ 0 < hat_eta ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η ∧ η ≤ hat_eta ∧
      η / α = hat_eta ∧ Real.sqrt α = 1 / N ^ ((1 : ℝ) / 3) ∧
      η / Real.sqrt α = hat_eta / N ^ ((1 : ℝ) / 3) ∧
      η * N = hat_eta * N ^ ((1 : ℝ) / 3) ∧ α * N = N ^ ((1 : ℝ) / 3) ∧
      L₁ * η ≤ 1 / 3 ∧ (ρ_high / ρ_low) * ℒ₁ * (η / α) ≤ 1 / 33 := by
  intro N hat_eta α η
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hN0 : 0 < N := by linarith
  have hhat0 : 0 < hat_eta := by dsimp [hat_eta]; positivity
  have hN23_ge : 1 ≤ N ^ ((2 : ℝ) / 3) := Real.one_le_rpow hN1 (by norm_num)
  have hN23_pos : 0 < N ^ ((2 : ℝ) / 3) := by positivity
  have hN13_pos : 0 < N ^ ((1 : ℝ) / 3) := by positivity
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ hN23_ge (by positivity)
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ hat_eta := div_le_self hhat0.le hN23_ge
  have hratio : η / α = hat_eta := by dsimp [η, α]; field_simp [hN23_pos.ne']
  have hN23_sq : (N ^ ((1 : ℝ) / 3)) ^ 2 = N ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hsqrt_α : Real.sqrt α = 1 / N ^ ((1 : ℝ) / 3) := by
    rw [show α = (1 / N ^ ((1 : ℝ) / 3)) ^ 2 by dsimp [α]; rw [div_pow, one_pow, hN23_sq]]
    exact Real.sqrt_sq (by positivity)
  have hη_sqrt : η / Real.sqrt α = hat_eta / N ^ ((1 : ℝ) / 3) := by
    dsimp [η]; rw [hsqrt_α, ← hN23_sq]; field_simp [hN13_pos.ne']
  have hηN : η * N = hat_eta * N ^ ((1 : ℝ) / 3) := by
    calc η * N = hat_eta * (N ^ (1 : ℝ) / N ^ ((2 : ℝ) / 3)) := by
          dsimp [η]; rw [Real.rpow_one]; ring
      _ = hat_eta * N ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_sub hN0]; norm_num
  have hαN : α * N = N ^ ((1 : ℝ) / 3) := by
    calc α * N = N ^ (1 : ℝ) / N ^ ((2 : ℝ) / 3) := by
          dsimp [α]; rw [Real.rpow_one, one_div_mul_eq_div]
      _ = N ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_sub hN0]; norm_num
  have hL₁_η : L₁ * η ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hη_le hL₁.le).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      hL₁.le).trans_eq (by field_simp [hL₁.ne']))
  have hℒ₁_bd : (ρ_high / ρ_low) * ℒ₁ * (η / α) ≤ 1 / 33 := by
    rw [hratio]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      (by positivity)).trans_eq (by field_simp [hℒ₁.ne', hρ_l.ne', hρ_h.ne']; norm_num)
  exact ⟨hN1, hhat0, hα0, hα1, hη0, hη_le, hratio, hsqrt_α, hη_sqrt, hηN, hαN, hL₁_η, hℒ₁_bd⟩

end Helpers

/-! ### Section 3: Lemma 3 Second-Moment and Deterministic Drift Bounds -/

section SecondMomentAndDrift

private lemma sq_add_le_two_mvr (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma dual_grad_sq_integral_le {Ξ E F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F} {σ_g ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (x : E) :
    ∫ z, ‖dualOfInner e (gradient (f_ξ z) x)‖ ^ 2 ∂μD ≤
      2 * ρ_high ^ 2 * σ_g ^ 2 + 2 * ‖dualOfInner e (gradient f x)‖ ^ 2 := by
  have hpt : ∀ z : Ξ, ‖dualOfInner e (gradient (f_ξ z) x)‖ ^ 2 ≤
      2 * ρ_high ^ 2 * ‖gradient (f_ξ z) x - gradient f x‖ ^ 2 +
      2 * ‖dualOfInner e (gradient f x)‖ ^ 2 := fun z ↦ by
    have htri : ‖dualOfInner e (gradient (f_ξ z) x)‖ ≤
        ‖dualOfInner e (gradient (f_ξ z) x - gradient f x)‖ + ‖dualOfInner e (gradient f x)‖ :=
      (by rw [← dualOfInner_add, sub_add_cancel] : dualOfInner e (gradient (f_ξ z) x) =
        dualOfInner e (gradient (f_ξ z) x - gradient f x) + dualOfInner e (gradient f x)) ▸
        norm_add_le _ _
    have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_add_le_two_mvr _ _)
    have hnc_sq : ‖dualOfInner e (gradient (f_ξ z) x - gradient f x)‖ ^ 2 ≤
        ρ_high ^ 2 * ‖gradient (f_ξ z) x - gradient f x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hnc.dual_le_rho_high_mul _) 2).trans_eq (by ring)
    linarith only [hsq1, hnc_sq]
  have hint_r : Integrable (fun z : Ξ ↦ 2 * ρ_high ^ 2 *
      ‖gradient (f_ξ z) x - gradient f x‖ ^ 2 + 2 * ‖dualOfInner e (gradient f x)‖ ^ 2) μD :=
    ((hgrad_var.integrable_sq_sub x).const_mul _).add (integrable_const _)
  have hm := integral_mono (hms_lip.integrable_sq_dualOfInner x) hint_r hpt
  rw [integral_add ((hgrad_var.integrable_sq_sub x).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hm
  have hvar := mul_le_mul_of_nonneg_left (hgrad_var.var_le x) (by positivity : 0 ≤ 2 * ρ_high ^ 2)
  linarith only [hm, hvar]

private lemma dual_grad_sub_sq_integral_le {Ξ E F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F} {σ_g ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (x' x : E) :
    ∫ z, ‖dualOfInner e (gradient (f_ξ z) x' - gradient (f_ξ z) x)‖ ^ 2 ∂μD ≤
      (2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 +
        8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f x)‖ ^ 2) *
        Real.exp (12 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) * ‖e (x' - x)‖ ^ 2 := by
  have h1 := hms_lip.integral_norm_sq_le_exp x' x
  have h2 := mul_le_mul_of_nonneg_left (dual_grad_sq_integral_le hgrad_var hms_lip hnc x)
    (by positivity : 0 ≤ 2 * ℒ₁ ^ 2)
  have h3 : 2 * (ℒ₀ ^ 2 + 2 * ℒ₁ ^ 2 *
      ∫ z, ‖dualOfInner e (gradient (f_ξ z) x)‖ ^ 2 ∂μD) ≤
      2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 +
        8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f x)‖ ^ 2 := by linarith only [h2]
  have hmul := mul_le_mul_of_nonneg_right h3
    (mul_nonneg (Real.exp_pos (12 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2)).le (sq_nonneg ‖e (x' - x)‖))
  linarith only [h1, hmul]

private def sNoise {Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (f_ξ : Ξ → E → ℝ) (z : Ξ) (q : E × E) : E :=
  (gradient (f_ξ z) q.2 - gradient (f_ξ z) q.1) - (gradient f q.2 - gradient f q.1)

private def sVarBound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : E → ℝ)
    (ℒ₀ ℒ₁ σ_g ρ_low ρ_high : ℝ) (q : E × E) : ℝ :=
  (1 / ρ_low ^ 2) * (2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 +
    8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f q.1)‖ ^ 2) *
    Real.exp (12 * ℒ₁ ^ 2 * ‖e (q.2 - q.1)‖ ^ 2) * ‖e (q.2 - q.1)‖ ^ 2

private lemma sNoise_second_moment_le {Ξ E F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F} {σ_g ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (q : E × E) :
    AEStronglyMeasurable (fun z : Ξ ↦ sNoise f f_ξ z q) μD ∧
      Integrable (fun z : Ξ ↦ ‖sNoise f f_ξ z q‖ ^ 2) μD ∧
      ∫ z, sNoise f f_ξ z q ∂μD = 0 ∧
      ∫ z, ‖sNoise f f_ξ z q‖ ^ 2 ∂μD ≤ sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high q := by
  let Y : Ξ → E := fun z ↦ gradient (f_ξ z) q.2 - gradient (f_ξ z) q.1
  let mY : E := gradient f q.2 - gradient f q.1
  have hY_asm : AEStronglyMeasurable Y μD :=
    (hgrad_var.aestronglyMeasurable q.2).sub (hgrad_var.aestronglyMeasurable q.1)
  have hY_int : Integrable Y μD := (hgrad_var.integrable q.2).sub (hgrad_var.integrable q.1)
  have hmY_eq : ∫ z, Y z ∂μD = mY := by
    rw [integral_sub (hgrad_var.integrable q.2) (hgrad_var.integrable q.1),
      hgrad_var.unbiased, hgrad_var.unbiased]
  have hY_sq_int : Integrable (fun z ↦ ‖Y z‖ ^ 2) μD := by
    refine ((hms_lip.integrable_sq_diff q.2 q.1).const_mul (1 / ρ_low ^ 2)).mono'
      (hY_asm.norm.pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), one_div_mul_eq_div]
    exact hnc.norm_sq_le_dual_sq_div _
  have hS_asm : AEStronglyMeasurable (fun z ↦ sNoise f f_ξ z q) μD :=
    hY_asm.sub aestronglyMeasurable_const
  have hS_sq_int : Integrable (fun z ↦ ‖sNoise f f_ξ z q‖ ^ 2) μD := by
    refine ((hY_sq_int.const_mul 2).add (integrable_const (2 * ‖mY‖ ^ 2))).mono'
      (hS_asm.norm.pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (sq_add_le_two_mvr _ _)
  have hS_zero : ∫ z, sNoise f f_ξ z q ∂μD = 0 := by
    rw [show (fun z ↦ sNoise f f_ξ z q) = fun z ↦ Y z - mY from rfl,
      integral_sub hY_int (integrable_const mY), hmY_eq, integral_const,
      probReal_univ, one_smul, sub_self]
  have h_dual_eq : (fun z ↦ ⟪Y z, mY⟫) = fun z ↦ InnerProductSpace.toDual ℝ E mY (Y z) :=
    funext fun z ↦ by rw [real_inner_comm, InnerProductSpace.toDual_apply_apply]
  have h_inner_int : Integrable (fun z ↦ ⟪Y z, mY⟫) μD :=
    h_dual_eq ▸ (InnerProductSpace.toDual ℝ E mY).integrable_comp hY_int
  have h_inner_eq : ∫ z, ⟪Y z, mY⟫ ∂μD = ‖mY‖ ^ 2 := by
    rw [h_dual_eq, (InnerProductSpace.toDual ℝ E mY).integral_comp_comm hY_int, hmY_eq,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hS_le_Y : ∫ z, ‖sNoise f f_ξ z q‖ ^ 2 ∂μD ≤ ∫ z, ‖Y z‖ ^ 2 ∂μD := by
    have hpt : (fun z ↦ ‖sNoise f f_ξ z q‖ ^ 2) =
        fun z ↦ (‖Y z‖ ^ 2 + ‖mY‖ ^ 2) - 2 * ⟪Y z, mY⟫ := by
      ext z; dsimp only [sNoise, Y, mY]; rw [norm_sub_sq_real]; ring
    rw [hpt, integral_sub (f := fun z ↦ ‖Y z‖ ^ 2 + ‖mY‖ ^ 2) (g := fun z ↦ 2 * ⟪Y z, mY⟫)
        (hY_sq_int.add (integrable_const _)) (h_inner_int.const_mul 2),
      integral_add hY_sq_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, h_inner_eq]
    linarith only [sq_nonneg ‖mY‖]
  have hY_le_dual : ∫ z, ‖Y z‖ ^ 2 ∂μD ≤
      (1 / ρ_low ^ 2) * ∫ z, ‖dualOfInner e (Y z)‖ ^ 2 ∂μD := by
    rw [← integral_const_mul]
    exact integral_mono hY_sq_int ((hms_lip.integrable_sq_diff q.2 q.1).const_mul _) fun z ↦ by
      rw [one_div_mul_eq_div]; exact hnc.norm_sq_le_dual_sq_div _
  have hfin := hS_le_Y.trans (hY_le_dual.trans (mul_le_mul_of_nonneg_left
    (dual_grad_sub_sq_integral_le hgrad_var hms_lip hnc q.2 q.1) (by positivity)))
  exact ⟨hS_asm, hS_sq_int, hS_zero, hfin.trans_eq (by dsimp [sVarBound]; ring)⟩

private lemma dual_grad_sub_norm_le {Ξ E F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F} {σ_g ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (x' x : E) :
    ‖dualOfInner e (gradient f x - gradient f x')‖ ≤
      Real.sqrt 2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
        Real.exp (6 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) * ‖e (x' - x)‖ +
      2 * Real.sqrt 2 * ℒ₁ * Real.exp (6 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) * ‖e (x' - x)‖ *
        ‖dualOfInner e (gradient f x)‖ := by
  rw [show ‖dualOfInner e (gradient f x - gradient f x')‖ =
      ‖dualOfInner e (gradient f x' - gradient f x)‖ by
    rw [← neg_sub (gradient f x') (gradient f x), dualOfInner_neg, norm_neg]]
  let Y : Ξ → E := fun z ↦ gradient (f_ξ z) x' - gradient (f_ξ z) x
  have hY_int : Integrable Y μD := (hgrad_var.integrable x').sub (hgrad_var.integrable x)
  have hY_mean : ∫ z, Y z ∂μD = gradient f x' - gradient f x := by
    rw [integral_sub (hgrad_var.integrable x') (hgrad_var.integrable x),
      hgrad_var.unbiased, hgrad_var.unbiased]
  have hdual_int : dualOfInner e (gradient f x' - gradient f x) =
      ∫ z, dualOfInner e (Y z) ∂μD := by
    rw [← hY_mean, ← dualOfInnerCLM_apply, ← (dualOfInnerCLM e).integral_comp_comm hY_int]
    simp [dualOfInnerCLM_apply]
  have hY_dual_memLp : MemLp (fun z ↦ ‖dualOfInner e (Y z)‖) 2 μD :=
    (memLp_two_iff_integrable_sq_norm
      (((NonsmoothOptimization.continuous_dualOfInner e).comp_aestronglyMeasurable
        hY_int.aestronglyMeasurable).norm)).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs] using hms_lip.integrable_sq_diff x' x)
  have hnorm_le : ‖dualOfInner e (gradient f x' - gradient f x)‖ ≤
      Real.sqrt (∫ z, ‖dualOfInner e (Y z)‖ ^ 2 ∂μD) := by
    rw [hdual_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      MeasureTheory.integral_le_sqrt_integral_sq hY_dual_memLp
  have hbd := dual_grad_sub_sq_integral_le hgrad_var hms_lip hnc x' x
  have hL₀ := hms_lip.nonneg_left; have hL₁ := hms_lip.nonneg_right
  have hσ := hgrad_var.nonneg; have hρ := hnc.rho_high_pos.le
  have hexp_sq : Real.exp (6 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) ^ 2 =
      Real.exp (12 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) := by rw [sq, ← Real.exp_add]; ring_nf
  have hpoly : 2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 ≤
      2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) ^ 2 := by
    have hcross : 0 ≤ 8 * ℒ₀ * ℒ₁ * ρ_high * σ_g := by positivity
    linarith only [hcross]
  let T₁ : ℝ := Real.sqrt 2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
    Real.exp (6 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) * ‖e (x' - x)‖
  let T₂ : ℝ := 2 * Real.sqrt 2 * ℒ₁ * Real.exp (6 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) *
    ‖e (x' - x)‖ * ‖dualOfInner e (gradient f x)‖
  have hsq_sum : ∫ z, ‖dualOfInner e (Y z)‖ ^ 2 ∂μD ≤ T₁ ^ 2 + T₂ ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hmul := mul_le_mul_of_nonneg_right
      (add_le_add_right hpoly (8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f x)‖ ^ 2))
      (mul_nonneg (Real.exp_pos (12 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2)).le (sq_nonneg ‖e (x' - x)‖))
    have heq_rhs : (2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) ^ 2 +
          8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f x)‖ ^ 2) *
          (Real.exp (12 * ℒ₁ ^ 2 * ‖e (x' - x)‖ ^ 2) * ‖e (x' - x)‖ ^ 2) =
        T₁ ^ 2 + T₂ ^ 2 := by
      dsimp [T₁, T₂]; simp only [mul_pow, hs2, hexp_sq]; ring
    linarith only [hbd, hmul, heq_rhs]
  exact hnorm_le.trans ((Real.sqrt_le_sqrt hsq_sum).trans
    ((Real.sqrt_add_le_add_sqrt (T₁ ^ 2) (T₂ ^ 2)).trans_eq
      (by rw [Real.sqrt_sq (by dsimp [T₁]; positivity),
        Real.sqrt_sq (by dsimp [T₂]; positivity)])))

end SecondMomentAndDrift

/-! ### Section 4: Convergence of Both MARS Updates (Theorem 4) -/

section Theorem4

private def mvrGenState {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (useNext : Bool) (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    let g_pick := if useNext then gradient (f_ξ (ξ k ω)) x_next else gradient (f_ξ (ξ k ω)) st.1
    (x_next, (1 - α) • (st.2 + (gradient (f_ξ (ξ k ω)) x_next - gradient (f_ξ (ξ k ω)) st.1)) +
      α • g_pick)

private lemma mvrGenState_true {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ) (x₀ : E)
    (m₀ : Ω → E) :
    mvrGenState true f_ξ α lmo ξ x₀ m₀ = mvrUpdateState f_ξ α lmo ξ x₀ m₀ := by
  funext k ω; induction k with
  | zero => rfl
  | succ k ih => simp [mvrGenState, mvrUpdateState_succ, ih]

private lemma mvrGenState_false {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ) (x₀ : E)
    (m₀ : Ω → E) :
    mvrGenState false f_ξ α lmo ξ x₀ m₀ = mvrLiteralState f_ξ α lmo ξ x₀ m₀ := by
  funext k ω; induction k with
  | zero => rfl
  | succ k ih => simp [mvrGenState, mvrLiteralState_succ, ih]

private def mvrBound (f_x0 f_inf g_0 L₀ L₁ ℒ₀ ℒ₁ σ_g ρ_low ρ_high : ℝ) (K : ℕ) : ℝ :=
  let hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
  2 * (f_x0 - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
  4 * (g_0 + ρ_high * σ_g) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
  hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
  8 * (ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
    Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) * (hat_eta / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))

private lemma mvr_algebra_combine
    {K : ℕ} {f_x0 f_inf g_0 L₀ L₁ ℒ₀ ℒ₁ σ_g ρ_low ρ_high M_min S_g S_e : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hℒ₀ : 0 ≤ ℒ₀) (hℒ₁ : 0 < ℒ₁) (hσ_g : 0 ≤ σ_g)
    (hρ_l : 0 < ρ_low) (hρ_h : 0 < ρ_high) (hρ_le : ρ_low ≤ ρ_high) (hS_g : 0 ≤ S_g)
    (havg : M_min ≤ ((K : ℝ) + 1)⁻¹ * S_g)
    (hdesc :
      let hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
      let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      η * descentCoeff L₁ η * S_g ≤ (f_x0 - f_inf) + 2 * S_e +
        (L₀ / 2) * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)))
    (herr_sum :
      let hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
      let α := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let C_drift := (5 / 4 : ℝ) * Real.sqrt 2 * (ρ_high / ρ_low) *
        (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / Real.sqrt α)
      let c_grad := 2 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α)
      S_e ≤ (η / α) * g_0 +
        ((K : ℝ) + 1) * η * (C_drift + ρ_high * Real.sqrt α * σ_g) +
        (η * c_grad) * S_g) :
    M_min ≤ mvrBound f_x0 f_inf g_0 L₀ L₁ ℒ₀ ℒ₁ σ_g ρ_low ρ_high K := by
  dsimp only [mvrBound]
  dsimp only at hdesc herr_sum
  obtain ⟨_, hhat0, hα0, hα1, hη0, hη_le, hratio, hsqrt_α, hη_sqrt, hηN, _, hL₁_η, hℒ₁_bd⟩ :=
    mvr_schedule_properties hL₁ hℒ₁ hρ_l hρ_h K
  set N : ℝ := (K : ℝ) + 1
  set hat_eta := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
  set α := 1 / N ^ ((2 : ℝ) / 3); set η := hat_eta / N ^ ((2 : ℝ) / 3)
  set C_drift := (5 / 4 : ℝ) * Real.sqrt 2 * (ρ_high / ρ_low) *
    (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / Real.sqrt α)
  set c_grad := 2 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
    Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α)
  have hN0 : 0 < N := by positivity
  have hN13_pos : 0 < N ^ ((1 : ℝ) / 3) := by positivity
  have hϑ : 1 / 2 ≤ descentCoeff L₁ η - 2 * c_grad := by
    rw [show 2 * c_grad = 4 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α) by dsimp [c_grad]; ring]
    exact mvr_vartheta_ge_half hL₁ hℒ₁ hρ_l hρ_le hη0.le hα0 hα1 hL₁_η hℒ₁_bd
  have h1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ hη0.le) hS_g).trans_eq
    (by ring : η * (descentCoeff L₁ η - 2 * c_grad) * S_g =
      η * descentCoeff L₁ η * S_g - 2 * ((η * c_grad) * S_g))
  have h_lhs_le : (η / 2) * S_g ≤ (f_x0 - f_inf) + 2 * ((η / α) * g_0) +
      2 * N * η * (C_drift + ρ_high * Real.sqrt α * σ_g) +
      (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) := by linarith only [h1, hdesc, herr_sum]
  have hden_pos : 0 < (η / 2) * N := by positivity
  have havg_le : M_min ≤ ((f_x0 - f_inf) + 2 * ((η / α) * g_0) +
      2 * N * η * (C_drift + ρ_high * Real.sqrt α * σ_g) +
      (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2))) / ((η / 2) * N) := by
    refine havg.trans ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ hN0 hden_pos,
      show S_g * ((η / 2) * N) = ((η / 2) * S_g) * N by ring]
    exact mul_le_mul_of_nonneg_right h_lhs_le hN0.le
  have hden_eq : (η / 2) * N = hat_eta * N ^ ((1 : ℝ) / 3) / 2 := by
    rw [show (η / 2) * N = (η * N) / 2 by ring, hηN]
  have h_eq1 : (f_x0 - f_inf) / ((η / 2) * N) =
      2 * (f_x0 - f_inf) / (hat_eta * N ^ ((1 : ℝ) / 3)) := by rw [hden_eq]; ring
  have h_eq2 : 2 * ((η / α) * g_0) / ((η / 2) * N) = 4 * g_0 / N ^ ((1 : ℝ) / 3) := by
    rw [hden_eq, hratio]; field_simp [hhat0.ne', hN13_pos.ne']; ring
  have h_eq3 : 2 * N * η * (ρ_high * Real.sqrt α * σ_g) / ((η / 2) * N) =
      4 * (ρ_high * σ_g) / N ^ ((1 : ℝ) / 3) := by
    rw [show 2 * N * η = 2 * (η * N) by ring, hden_eq, hηN, hsqrt_α]
    field_simp [hhat0.ne', hN13_pos.ne']; ring
  have h_le4 : 2 * N * η * C_drift / ((η / 2) * N) ≤
      8 * (ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
        Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) * (hat_eta / N ^ ((1 : ℝ) / 3)) := by
    rw [show 2 * N * η * C_drift / ((η / 2) * N) = 4 * C_drift by
        field_simp [hη0.ne', hN0.ne']; ring,
      show 4 * C_drift = (5 * Real.sqrt 2) * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) *
        ((ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) * (hat_eta / N ^ ((1 : ℝ) / 3))) by
        dsimp [C_drift]; rw [hη_sqrt]; ring]
    have h58 : 5 * Real.sqrt 2 ≤ 8 := by nlinarith [sqrt_two_lt]
    have hexp_le : Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) ≤ Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη0.le hη_le 2)
        (by positivity))
    have hfac : 0 ≤ (ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
        (hat_eta / N ^ ((1 : ℝ) / 3)) := by positivity
    exact (by gcongr : _ ≤ 8 * Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) *
      ((ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
        (hat_eta / N ^ ((1 : ℝ) / 3)))).trans_eq (by ring)
  have h_le5 : (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) / ((η / 2) * N) ≤
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / N ^ ((2 : ℝ) / 3) := by
    rw [show (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) / ((η / 2) * N) =
      L₀ * Real.exp (L₁ * η) * η by field_simp [hη0.ne', hN0.ne']]
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη_le hL₁.le)
    exact (by gcongr : L₀ * Real.exp (L₁ * η) * η ≤ L₀ * Real.exp (L₁ * hat_eta) * η).trans_eq
      (by dsimp [η]; ring)
  have hrew : ((f_x0 - f_inf) + 2 * ((η / α) * g_0) +
      2 * N * η * (C_drift + ρ_high * Real.sqrt α * σ_g) +
      (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2))) / ((η / 2) * N) =
      (f_x0 - f_inf) / ((η / 2) * N) + 2 * ((η / α) * g_0) / ((η / 2) * N) +
      2 * N * η * (ρ_high * Real.sqrt α * σ_g) / ((η / 2) * N) +
      (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) / ((η / 2) * N) +
      2 * N * η * C_drift / ((η / 2) * N) := by simp only [mul_add, add_div]; ring
  have h24 : 4 * g_0 / N ^ ((1 : ℝ) / 3) + 4 * (ρ_high * σ_g) / N ^ ((1 : ℝ) / 3) =
      4 * (g_0 + ρ_high * σ_g) / N ^ ((1 : ℝ) / 3) := by ring
  linarith only [havg_le, hrew, h_eq1, h_eq2, h_eq3, h_le4, h_le5, h24]

private lemma mvr_k_step_algebra {k : ℕ}
    {α ρ_low ρ_high σ_g c_drift b_coeff g₀ err_k W_norm V_norm D_norm : ℝ} {G : ℕ → ℝ}
    (hρ_l : 0 < ρ_low) (hρ_h : 0 ≤ ρ_high) (hρ_le : ρ_low ≤ ρ_high) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc_drift : 0 ≤ c_drift) (hb : 0 ≤ b_coeff) (hG_nn : ∀ t, 0 ≤ G t)
    (hmono : err_k ≤ (1 - α) ^ k * g₀ + ρ_high * W_norm + ρ_high * V_norm + D_norm)
    (hW : W_norm ≤ ((1 - α) / Real.sqrt α) * (c_drift / ρ_low) +
      (b_coeff / ρ_low) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G t)
    (hV : V_norm ≤ Real.sqrt α * σ_g)
    (hD : D_norm ≤ (∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * α) * c_drift +
      b_coeff * ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) * G t) :
    err_k ≤ (1 - α) ^ k * g₀ +
      (5 / 4 : ℝ) * (ρ_high / ρ_low) * c_drift / Real.sqrt α + ρ_high * Real.sqrt α * σ_g +
      ((ρ_high / ρ_low) * b_coeff) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * G t := by
  have h1le := (one_le_div hρ_l).mpr hρ_le
  have hD_le : D_norm ≤ (ρ_high / ρ_low) * c_drift + ((ρ_high / ρ_low) * b_coeff) *
      ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) * G t := by
    have h1 := mul_le_mul_of_nonneg_right ((sum_one_sub_mul_alpha_le hα1 k).trans h1le) hc_drift
    have h2 : b_coeff * ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) * G t ≤
        ((ρ_high / ρ_low) * b_coeff) *
          ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) * G t :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb h1le) (Finset.sum_nonneg
        fun t _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _) hα0.le) (hG_nn t))
    linarith only [hD, h1, h2]
  have hmerge_drift : ρ_high * (((1 - α) / Real.sqrt α) * (c_drift / ρ_low)) +
      (ρ_high / ρ_low) * c_drift ≤ (5 / 4 : ℝ) * (ρ_high / ρ_low) * c_drift / Real.sqrt α := by
    rw [show ρ_high * (((1 - α) / Real.sqrt α) * (c_drift / ρ_low)) + (ρ_high / ρ_low) * c_drift =
        ((1 - α) / Real.sqrt α + 1) * ((ρ_high / ρ_low) * c_drift) by ring,
      show (5 / 4 : ℝ) * (ρ_high / ρ_low) * c_drift / Real.sqrt α =
        (5 / 4 : ℝ) / Real.sqrt α * ((ρ_high / ρ_low) * c_drift) by ring]
    exact mul_le_mul_of_nonneg_right (one_sub_add_sqrt_div_le hα0)
      (mul_nonneg (div_nonneg hρ_h hρ_l.le) hc_drift)
  have hmerge_grad : ρ_high * ((b_coeff / ρ_low) *
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G t) +
      ((ρ_high / ρ_low) * b_coeff) * ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) * G t =
      ((ρ_high / ρ_low) * b_coeff) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * G t := by
    rw [show ρ_high * ((b_coeff / ρ_low) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G t) =
        ((ρ_high / ρ_low) * b_coeff) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G t by ring,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have := Finset.mem_range.mp ht; rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ']; ring
  have hW_mul : ρ_high * W_norm ≤ ρ_high * (((1 - α) / Real.sqrt α) * (c_drift / ρ_low)) +
      ρ_high * ((b_coeff / ρ_low) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * G t) := by
    linarith only [mul_le_mul_of_nonneg_left hW hρ_h]
  linarith only [hmono, hW_mul, mul_le_mul_of_nonneg_left hV hρ_h, hD_le, hmerge_drift,
    hmerge_grad, show ρ_high * (Real.sqrt α * σ_g) = ρ_high * Real.sqrt α * σ_g by ring]

private lemma mvr_generic_convergence
    {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {σ_g f_inf L₀ L₁ ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (useNext : Bool)
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hℒ₁ : 0 < ℒ₁) (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (lmo : E → E) (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta : ℝ := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
    let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    IsMeasurableLmo e η lmo →
      minExpectedGradNorm P e f (fun k ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).1) K ≤
        mvrBound (f x₀) f_inf (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) L₀ L₁ ℒ₀ ℒ₁ σ_g
          ρ_low ρ_high K := by
  classical
  intro hat_eta α η hlmo
  have hρ_l := hnc.rho_low_pos; have hρ_h := hnc.rho_high_pos
  have hL₀ := hgrad_lip.nonneg_left; have hℒ₀ := hms_lip.nonneg_left
  have hσ_g := hgrad_var.nonneg
  have hhat_pos : 0 < hat_eta := by dsimp [hat_eta]; positivity
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hterm0 : ∫ ω, ‖dualOfInner e (gradient f
        (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ 0 ω).1)‖ ∂P = 0 := by
      simp_rw [show ∀ ω, ‖dualOfInner e (gradient f
        (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ 0 ω).1)‖ = 0 from fun ω ↦ by
          rw [Subsingleton.elim (gradient f _) (0 : E), dualOfInner_zero, norm_zero],
        integral_zero]
    have hmin0 : minExpectedGradNorm P e f
        (fun k ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).1) K = 0 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ K))).trans_eq hterm0)
        (Finset.le_inf' Finset.nonempty_range_add_one _ fun _ _ ↦
          integral_nonneg fun _ ↦ norm_nonneg _)
    rw [hmin0]; dsimp only [mvrBound]; have hΔ : 0 ≤ f x₀ - f_inf := sub_nonneg.mpr (hbdd.le x₀)
    have hg₀ : 0 ≤ ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hρ_le := hnc.rho_le
  obtain ⟨_, _, hα0, hα1, hη0, _, _, _, _, _, _, _, _⟩ :=
    mvr_schedule_properties hL₁ hℒ₁ hρ_l hρ_h K
  have hgrad_cont : Continuous (gradient f) :=
    continuous_gradient_of_isRelaxedGradLipschitz hgrad_lip
  obtain ⟨Φ_g, hΦ_g_sm, hΦ_g_ae⟩ := caratheodory_stronglyMeasurable_ae_eq
    (g := fun z x ↦ gradient (f_ξ z) x) hgrad_var.continuous_grad hgrad_var.aestronglyMeasurable
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hΦ_g_ae)
  have hΦ_g_ξ : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ y : E, gradient (f_ξ (ξ k ω)) y = Φ_g (y, ξ k ω) := fun k ↦ by
    have hP0 : P ((ξ k) ⁻¹' N₀) = 0 := by
      rw [← Measure.map_apply (hξ.measurable k) hN₀_meas, hξ.map_eq k, hN₀_zero]
    have hNc : ((ξ k) ⁻¹' N₀)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
    filter_upwards [hNc] with ω hω y
    exact not_not.mp fun hne ↦ hω (hN₀_sub fun hall ↦ hne (hall y))
  let st : ℕ → Ω → E × E := Nat.rec (fun ω ↦ (x₀, m₀ ω)) fun k ih ω ↦
    let p := ih ω; let x_next := p.1 + lmo p.2
    let g_pick := if useNext then Φ_g (x_next, ξ k ω) else Φ_g (p.1, ξ k ω)
    (x_next, (1 - α) • (p.2 + (Φ_g (x_next, ξ k ω) - Φ_g (p.1, ξ k ω))) + α • g_pick)
  have hst_meas : ∀ k, Measurable[ℱ k] (st k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const.prodMk hm₀_meas
    | succ k ih =>
      have ih' := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hx := measurable_fst.comp ih'; have hm := measurable_snd.comp ih'
      have hx_next := hx.add (hlmo.measurable.comp hm)
      have hξk := hξ.measurable_succ k
      have hg1 := hΦ_g_sm.measurable.comp (hx_next.prodMk hξk)
      have hg0 := hΦ_g_sm.measurable.comp (hx.prodMk hξk)
      have hgp : Measurable[ℱ (k + 1)] (fun ω ↦
          if useNext then Φ_g ((st k ω).1 + lmo (st k ω).2, ξ k ω)
          else Φ_g ((st k ω).1, ξ k ω)) := by cases useNext <;> simpa using ‹_›
      exact hx_next.prodMk (((hm.add (hg1.sub hg0)).const_smul (1 - α)).add (hgp.const_smul α))
  let x_tilde : ℕ → Ω → E := fun k ω ↦ (st k ω).1
  let m_tilde : ℕ → Ω → E := fun k ω ↦ (st k ω).2
  let x_next : ℕ → Ω → E := fun k ω ↦ x_tilde k ω + lmo (m_tilde k ω)
  have hx_tilde_meas : ∀ k, Measurable[ℱ k] (x_tilde k) :=
    fun k ↦ measurable_fst.comp (hst_meas k)
  have hx_next_meas : ∀ k, Measurable[ℱ k] (x_next k) := fun k ↦
    (hx_tilde_meas k).add (hlmo.measurable.comp (measurable_snd.comp (hst_meas k)))
  have hst_ae : ∀ k, st k =ᵐ[P] mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k := fun k ↦ by
    induction k with
    | zero => exact .of_forall fun _ ↦ rfl
    | succ k ih =>
      filter_upwards [ih, hΦ_g_ξ k] with ω hω hgω
      change (let p := st k ω; let x_n := p.1 + lmo p.2
        let g_pick := if useNext then Φ_g (x_n, ξ k ω) else Φ_g (p.1, ξ k ω)
        (x_n, (1 - α) • (p.2 + (Φ_g (x_n, ξ k ω) - Φ_g (p.1, ξ k ω))) + α • g_pick)) = _
      rw [mvrGenState, ← hω]; simp only [hgω]
  have hx_ae : ∀ k, x_tilde k =ᵐ[P] fun ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).1 :=
    fun k ↦ (hst_ae k).mono fun ω hω ↦ congr_arg Prod.fst hω
  have hm_ae : ∀ k, m_tilde k =ᵐ[P] fun ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).2 :=
    fun k ↦ (hst_ae k).mono fun ω hω ↦ congr_arg Prod.snd hω
  have hx_tilde_step : ∀ j ω, ‖e (x_tilde (j + 1) ω - x_tilde j ω)‖ ≤ η := fun j ω ↦ by
    rw [show x_tilde (j + 1) ω - x_tilde j ω = lmo (m_tilde j ω) by
      change (x_tilde j ω + lmo (m_tilde j ω)) - x_tilde j ω = _; rw [add_sub_cancel_left]]
    exact (hlmo.2 (m_tilde j ω)).1
  have hx_tilde_grad_bdd : ∀ k, ∃ C : ℝ, ∀ ω,
      ‖dualOfInner e (gradient f (x_tilde k ω))‖ ≤ C := fun k ↦
    ⟨‖dualOfInner e (gradient f x₀)‖ + (L₀ + L₁ * ‖dualOfInner e (gradient f x₀)‖) *
      Real.exp (L₁ * ((k : ℝ) * η)) * ((k : ℝ) * η),
      fun ω ↦ norm_dualOfInner_gradient_iterate_le (x := fun j ↦ x_tilde j ω)
        hgrad_lip (fun j ↦ hx_tilde_step j ω) k⟩
  let X_S : ℕ → Ω → E × E := fun k ω ↦ (x_tilde k ω, x_next k ω)
  have hX_S_meas : ∀ k, Measurable[ℱ k] (X_S k) := fun k ↦
    (hx_tilde_meas k).prodMk (hx_next_meas k)
  have h_gS_cont : ∀ z : Ξ, Continuous (sNoise f f_ξ z) := fun z ↦
    (((hgrad_var.continuous_grad z).comp continuous_snd).sub
      ((hgrad_var.continuous_grad z).comp continuous_fst)).sub
      ((hgrad_cont.comp continuous_snd).sub (hgrad_cont.comp continuous_fst))
  have hψ_S_int : ∀ k, Integrable (fun ω ↦
      sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high (X_S k ω)) P := fun k ↦ by
    obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd k
    have hr : Continuous fun q : E × E ↦ ‖e (q.2 - q.1)‖ :=
      (e.continuous.comp (continuous_snd.sub continuous_fst)).norm
    have hg : Continuous fun q : E × E ↦ ‖dualOfInner e (gradient f q.1)‖ :=
      ((NonsmoothOptimization.continuous_dualOfInner e).comp
        (hgrad_cont.comp continuous_fst)).norm
    have hψ_cont : Continuous fun q : E × E ↦ sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high q := by
      rw [show (fun q : E × E ↦ sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high q) =
          fun q ↦ (1 / ρ_low ^ 2) * (2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 +
            8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f q.1)‖ ^ 2) *
            Real.exp (12 * ℒ₁ ^ 2 * ‖e (q.2 - q.1)‖ ^ 2) * ‖e (q.2 - q.1)‖ ^ 2 from rfl]
      fun_prop
    have hm := hψ_cont.measurable.comp ((hX_S_meas k).mono (ℱ.le k) le_rfl)
    refine (integrable_const ((1 / ρ_low ^ 2) * (2 * ℒ₀ ^ 2 +
      8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 + 8 * ℒ₁ ^ 2 * Cg ^ 2) *
      Real.exp (12 * ℒ₁ ^ 2 * η ^ 2) * η ^ 2)).mono' hm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hr_le : ‖e ((X_S k ω).2 - (X_S k ω).1)‖ ≤ η := by
      simpa [X_S, x_next] using (hlmo.2 (m_tilde k ω)).1
    have hg_sq : ‖dualOfInner e (gradient f (X_S k ω).1)‖ ^ 2 ≤ Cg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCg ω) 2
    rw [Real.norm_of_nonneg (by dsimp only [sVarBound]; positivity)]
    dsimp only [sVarBound]; gcongr
  have hS_step : ∀ k, ∃ Φ : (E × E) × Ξ → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ q : E × E, sNoise f f_ξ (ξ k ω) q = Φ (q, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ (X_S k ω, ξ k ω)) 2 P ∧ P[fun ω ↦ Φ (X_S k ω, ξ k ω) | ℱ k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖Φ (X_S k ω, ξ k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
        (fun ω ↦ sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high (X_S k ω)) := fun k ↦ by
    have h_all := fun q ↦ sNoise_second_moment_le hgrad_var hms_lip hnc q
    obtain ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce, hΦ_csq, _⟩ := caratheodory_freezing_L2
      hξ (hX_S_meas k) h_gS_cont (fun q ↦ (h_all q).1) (fun q ↦ (h_all q).2.1)
      (hψ_S_int k) (fun q ↦ (h_all q).2.2.2)
    exact ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2,
      hΦ_ce.trans (.of_forall fun ω ↦ (h_all (X_S k ω)).2.2.1), hΦ_csq⟩
  choose Φ_S hΦ_S_sm hΦ_S_ae hS_L2 hS_ce hS_csq using hS_step
  let S_meas : ℕ → Ω → E := fun k ω ↦ Φ_S k (X_S k ω, ξ k ω)
  have hS_mds : IsMartingaleDifference S_meas ℱ P :=
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hΦ_S_sm k).comp_measurable (((hX_S_meas k).mono (ℱ.mono (Nat.le_succ k))
        le_rfl).prodMk (hξ.measurable_succ k)), fun k ↦ (hS_L2 k).integrable one_le_two, hS_ce⟩
  let g_V : Ξ → E → E := fun z x ↦ gradient (f_ξ z) x - gradient f x
  let X_V : ℕ → Ω → E := fun k ω ↦ if useNext then x_next k ω else x_tilde k ω
  have hX_V_meas : ∀ k, Measurable[ℱ k] (X_V k) := fun k ↦ by
    cases useNext <;> simp [X_V, hx_tilde_meas k, hx_next_meas k]
  have hV_step : ∀ k, ∃ Φ : E × Ξ → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ x : E, g_V (ξ k ω) x = Φ (x, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ (X_V k ω, ξ k ω)) 2 P ∧
      P[fun ω ↦ Φ (X_V k ω, ξ k ω) | ℱ k] =ᵐ[P] 0 ∧
      ∫ ω, ‖Φ (X_V k ω, ξ k ω)‖ ^ 2 ∂P ≤ σ_g ^ 2 := fun k ↦ by
    obtain ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce, _, hΦ_int⟩ := caratheodory_freezing_L2
      (g := g_V) hξ (hX_V_meas k) (fun z ↦ (hgrad_var.continuous_grad z).sub hgrad_cont)
      (fun x ↦ (hgrad_var.aestronglyMeasurable x).sub aestronglyMeasurable_const)
      hgrad_var.integrable_sq_sub (integrable_const (σ_g ^ 2)) hgrad_var.var_le
    refine ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce.trans (.of_forall fun ω ↦ ?_),
      hΦ_int.trans_eq (by rw [integral_const, probReal_univ, one_smul])⟩
    dsimp only [g_V]
    rw [integral_sub (hgrad_var.integrable (X_V k ω)) (integrable_const _),
      hgrad_var.unbiased, integral_const, probReal_univ, one_smul, sub_self]; rfl
  choose Φ_V hΦ_V_sm hΦ_V_ae hV_L2 hV_ce hV_var using hV_step
  let V_meas : ℕ → Ω → E := fun k ω ↦ Φ_V k (X_V k ω, ξ k ω)
  have hV_mds : IsMartingaleDifference V_meas ℱ P :=
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hΦ_V_sm k).comp_measurable (((hX_V_meas k).mono (ℱ.mono (Nat.le_succ k))
        le_rfl).prodMk (hξ.measurable_succ k)), fun k ↦ (hV_L2 k).integrable one_le_two, hV_ce⟩
  let D_det : ℕ → Ω → E := fun k ω ↦
    if useNext then 0 else gradient f (x_tilde k ω) - gradient f (x_next k ω)
  let W_sum : ℕ → Ω → E := fun k ω ↦ ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • S_meas t ω
  let V_sum : ℕ → Ω → E := fun k ω ↦
    ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • V_meas t ω
  let D_sum : ℕ → Ω → E := fun k ω ↦
    ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • D_det t ω
  let e_tilde : ℕ → Ω → E := fun k ω ↦ m_tilde k ω - gradient f (x_tilde k ω)
  let e_unroll : ℕ → Ω → E := fun k ω ↦
    (1 - α) ^ k • (m₀ ω - gradient f x₀) + W_sum k ω + V_sum k ω + D_sum k ω
  have he_unroll : ∀ k, e_tilde k =ᵐ[P] e_unroll k := fun k ↦ by
    induction k with
    | zero =>
      exact .of_forall fun ω ↦ by
        simp [e_tilde, e_unroll, W_sum, V_sum, D_sum,
          show x_tilde 0 ω = x₀ from rfl, show m_tilde 0 ω = m₀ ω from rfl]
    | succ k ih =>
      filter_upwards [ih, hΦ_g_ξ k, hΦ_S_ae k, hΦ_V_ae k] with ω hω hgω hSω hVω
      have hS_eq : S_meas k ω = (Φ_g (x_next k ω, ξ k ω) - Φ_g (x_tilde k ω, ξ k ω)) -
          (gradient f (x_next k ω) - gradient f (x_tilde k ω)) := by
        dsimp only [S_meas, X_S]; rw [← hSω (x_tilde k ω, x_next k ω)]
        dsimp only [sNoise]; rw [hgω (x_next k ω), hgω (x_tilde k ω)]
      have hV_eq : V_meas k ω = Φ_g (X_V k ω, ξ k ω) - gradient f (X_V k ω) := by
        dsimp only [V_meas]; rw [← hVω (X_V k ω)]; dsimp only [g_V]; rw [hgω (X_V k ω)]
      have hstep : e_tilde (k + 1) ω = (1 - α) • e_tilde k ω + (1 - α) • S_meas k ω +
          α • V_meas k ω + α • D_det k ω := by
        dsimp only [e_tilde]; change m_tilde (k + 1) ω - gradient f (x_next k ω) = _
        have hm_eq : m_tilde (k + 1) ω = (1 - α) • (m_tilde k ω +
            (Φ_g (x_next k ω, ξ k ω) - Φ_g (x_tilde k ω, ξ k ω))) +
            α • (if useNext then Φ_g (x_next k ω, ξ k ω) else Φ_g (x_tilde k ω, ξ k ω)) := rfl
        rw [hm_eq, hS_eq, hV_eq]; dsimp only [X_V, D_det]
        cases useNext <;> simp only [↓reduceIte, Bool.false_eq_true] <;> module
      rw [hstep, hω]; dsimp only [e_unroll, W_sum, V_sum, D_sum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.add_sub_cancel_left, pow_one, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
      have hs1 : (1 - α) • ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • S_meas t ω =
          ∑ t ∈ Finset.range k, (1 - α) ^ (k + 1 - t) • S_meas t ω := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := Finset.mem_range.mp ht
        rw [smul_smul, show k + 1 - t = (k - t) + 1 by omega, pow_succ']
      have hs2 : ∀ (Z : ℕ → Ω → E),
          (1 - α) • ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • Z t ω =
          ∑ t ∈ Finset.range k, ((1 - α) ^ (k + 1 - 1 - t) * α) • Z t ω := fun Z ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := Finset.mem_range.mp ht
        rw [smul_smul, show k + 1 - 1 - t = (k - 1 - t) + 1 by omega, pow_succ']; congr 1; ring
      rw [smul_add, smul_add, smul_add, smul_smul, ← pow_succ', hs1, hs2 V_meas, hs2 D_det]
      module
  let c_drift : ℝ := Real.sqrt 2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
    Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * η
  let b_coeff : ℝ := 2 * Real.sqrt 2 * ℒ₁ * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * η
  let A_peel : ℝ := c_drift / ρ_low
  let B_peel : ℕ → Ω → ℝ := fun t ω ↦
    (b_coeff / ρ_low) * ‖dualOfInner e (gradient f (x_tilde t ω))‖
  have hB_nn : ∀ t ω, 0 ≤ B_peel t ω := fun t ω ↦ by dsimp [B_peel, b_coeff]; positivity
  have hG_int : ∀ t, Integrable (fun ω ↦
      ‖dualOfInner e (gradient f (x_tilde t ω))‖) P := fun t ↦ by
    obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd t
    have hm := ((((NonsmoothOptimization.continuous_dualOfInner e).comp
      hgrad_cont).norm).measurable.comp ((hx_tilde_meas t).mono (ℱ.le t) le_rfl))
    exact (integrable_const Cg).mono' hm.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hCg ω)
  have hB_int : ∀ t, Integrable (B_peel t) P := fun t ↦ (hG_int t).const_mul (b_coeff / ρ_low)
  have hS_peel : ∀ t, P[fun ω ↦ ‖S_meas t ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ A_peel ^ 2 + (B_peel t ω) ^ 2 := fun t ↦ by
    filter_upwards [hS_csq t] with ω hω; refine hω.trans ?_
    have hr_le : ‖e ((X_S t ω).2 - (X_S t ω).1)‖ ≤ η := by
      simpa [X_S, x_next] using (hlmo.2 (m_tilde t ω)).1
    have hpoly : 2 * ℒ₀ ^ 2 + 8 * ℒ₁ ^ 2 * ρ_high ^ 2 * σ_g ^ 2 ≤
        2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) ^ 2 := by
      have hc : 0 ≤ 8 * ℒ₀ * ℒ₁ * ρ_high * σ_g := by positivity
      linarith only [hc]
    have hs1 : sVarBound e f ℒ₀ ℒ₁ σ_g ρ_low ρ_high (X_S t ω) ≤
        (1 / ρ_low ^ 2) * (2 * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) ^ 2 +
          8 * ℒ₁ ^ 2 * ‖dualOfInner e (gradient f (x_tilde t ω))‖ ^ 2) *
          Real.exp (12 * ℒ₁ ^ 2 * η ^ 2) * η ^ 2 := by dsimp only [sVarBound, X_S]; gcongr
    have hexp2 : Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) ^ 2 = Real.exp (12 * ℒ₁ ^ 2 * η ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    exact hs1.trans_eq (by
      dsimp [A_peel, c_drift, B_peel, b_coeff]; simp only [mul_pow, div_pow, hs2, hexp2]; ring)
  have hD_pt : ∀ t ω, ‖dualOfInner e (D_det t ω)‖ ≤
      c_drift + b_coeff * ‖dualOfInner e (gradient f (x_tilde t ω))‖ := fun t ω ↦ by
    dsimp [D_det]; cases useNext
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd := dual_grad_sub_norm_le hgrad_var hms_lip hnc (x_next t ω) (x_tilde t ω)
      have hr_le : ‖e (x_next t ω - x_tilde t ω)‖ ≤ η := by
        simpa [x_next] using (hlmo.2 (m_tilde t ω)).1
      refine hd.trans ?_; dsimp only [c_drift, b_coeff]; gcongr
    · simp only [↓reduceIte, dualOfInner_zero, norm_zero]
      exact add_nonneg (by dsimp [c_drift]; positivity)
        (mul_nonneg (by dsimp [b_coeff]; positivity) (norm_nonneg _))
  let x := fun k ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).1
  let m := fun k ω ↦ (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).2
  have hS_int : ∀ k, Integrable (fun ω ↦ ‖W_sum k ω‖) P := fun k ↦
    (integrable_finsetSum _ fun t _ ↦ (hS_mds.integrable t).smul _).norm
  have hV_int : ∀ k, Integrable (fun ω ↦ ‖V_sum k ω‖) P := fun k ↦
    (integrable_finsetSum _ fun t _ ↦ (hV_mds.integrable t).smul _).norm
  have hD_meas : ∀ t, Measurable (D_det t) := fun t ↦ by
    cases useNext
    · simp only [D_det, Bool.false_eq_true, ↓reduceIte]
      exact (hgrad_cont.measurable.comp ((hx_tilde_meas t).mono (ℱ.le t) le_rfl)).sub
        (hgrad_cont.measurable.comp ((hx_next_meas t).mono (ℱ.le t) le_rfl))
    · simp [D_det]
  have hD_sum_pt : ∀ k ω, ‖dualOfInner e (D_sum k ω)‖ ≤
      ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) *
        (c_drift + b_coeff * ‖dualOfInner e (gradient f (x_tilde t ω))‖) := fun k ω ↦ by
    calc ‖dualOfInner e (D_sum k ω)‖
        = ‖∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • dualOfInner e (D_det t ω)‖ := by
          dsimp [D_sum]; rw [← dualOfInnerCLM_apply, map_sum]; congr 1
          exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, dualOfInnerCLM_apply]
      _ ≤ ∑ t ∈ Finset.range k, ‖((1 - α) ^ (k - 1 - t) * α) • dualOfInner e (D_det t ω)‖ :=
          norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ by
          have hnn : 0 ≤ (1 - α) ^ (k - 1 - t) * α :=
            mul_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _) hα0.le
          exact (norm_smul_le _ _).trans (by
            rw [Real.norm_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (hD_pt t ω) hnn)
  have hD_term_int : ∀ k t, Integrable (fun ω ↦
      ((1 - α) ^ (k - 1 - t) * α) *
        (c_drift + b_coeff * ‖dualOfInner e (gradient f (x_tilde t ω))‖)) P := fun k t ↦
    ((integrable_const c_drift).add ((hG_int t).const_mul b_coeff)).const_mul _
  have hD_dom_int : ∀ k, Integrable (fun ω ↦ ∑ t ∈ Finset.range k,
      ((1 - α) ^ (k - 1 - t) * α) *
        (c_drift + b_coeff * ‖dualOfInner e (gradient f (x_tilde t ω))‖)) P := fun k ↦
    integrable_finsetSum (Finset.range k) fun t _ ↦ hD_term_int k t
  have hD_dual_int : ∀ k, Integrable (fun ω ↦ ‖dualOfInner e (D_sum k ω)‖) P := fun k ↦ by
    have hm : Measurable (fun ω ↦ ‖dualOfInner e (D_sum k ω)‖) :=
      (NonsmoothOptimization.continuous_dualOfInner e).norm.measurable.comp
        (Finset.measurable_sum _ fun t _ ↦ (hD_meas t).const_smul _)
    refine (hD_dom_int k).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hD_sum_pt k ω
  have he_pt : ∀ k ω, ‖dualOfInner e (e_unroll k ω)‖ ≤
      (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ρ_high * ‖W_sum k ω‖ + ρ_high * ‖V_sum k ω‖ + ‖dualOfInner e (D_sum k ω)‖ := fun k ω ↦ by
    rw [show e_unroll k ω = (1 - α) ^ k • (m₀ ω - gradient f x₀) +
        W_sum k ω + V_sum k ω + D_sum k ω from rfl,
      dualOfInner_add, dualOfInner_add, dualOfInner_add, dualOfInner_smul]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_smul_le _ _).trans_eq
        (by rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _)]))
        (hnc.dual_le_rho_high_mul (W_sum k ω))))
      (hnc.dual_le_rho_high_mul (V_sum k ω)))) le_rfl)
  have he_sm : ∀ k, StronglyMeasurable (fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖) := fun k ↦
    ((NonsmoothOptimization.continuous_dualOfInner e).comp_stronglyMeasurable
      ((((((hm₀_meas.mono (ℱ.le 0) le_rfl).sub
        measurable_const).stronglyMeasurable.const_smul _).add
        (Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
        ((hS_mds.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).const_smul _)).add
        (Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
          ((hV_mds.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).const_smul _)).add
        (Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
          (hD_meas t).stronglyMeasurable.const_smul _))).norm
  have he_int : ∀ k, Integrable (fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖) P := fun k ↦
    ((((hm₀_int.const_mul ((1 - α) ^ k)).add ((hS_int k).const_mul ρ_high)).add
      ((hV_int k).const_mul ρ_high)).add (hD_dual_int k)).mono' (he_sm k).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact he_pt k ω)
  have herr_k_bound : ∀ k : ℕ, ∫ ω, ‖dualOfInner e (m k ω - gradient f (x k ω))‖ ∂P ≤
      (1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      (5 / 4 : ℝ) * (ρ_high / ρ_low) * c_drift / Real.sqrt α + ρ_high * Real.sqrt α * σ_g +
      ((ρ_high / ρ_low) * b_coeff) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
        ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := fun k ↦ by
    have hae_eq : (fun ω ↦ ‖dualOfInner e (m k ω - gradient f (x k ω))‖) =ᵐ[P]
        fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖ := by
      filter_upwards [hx_ae k, hm_ae k, he_unroll k] with ω hxω hmω heω
      rw [show m k ω - gradient f (x k ω) = e_tilde k ω by simp [e_tilde, x, m, hxω, hmω], heω]
    rw [integral_congr_ae hae_eq]
    have hi1 := hm₀_int.const_mul ((1 - α) ^ k)
    have hi2 := (hS_int k).const_mul ρ_high; have hi3 := (hV_int k).const_mul ρ_high
    have hi4 := hD_dual_int k
    have hi12 : Integrable (fun ω ↦ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ρ_high * ‖W_sum k ω‖) P := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ρ_high * ‖W_sum k ω‖ + ρ_high * ‖V_sum k ω‖) P := hi12.add hi3
    have hi1234 : Integrable (fun ω ↦ (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ρ_high * ‖W_sum k ω‖ + ρ_high * ‖V_sum k ω‖ + ‖dualOfInner e (D_sum k ω)‖) P :=
      hi123.add hi4
    have hmono : ∫ ω, ‖dualOfInner e (e_unroll k ω)‖ ∂P ≤
        (1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
          ρ_high * ∫ ω, ‖W_sum k ω‖ ∂P + ρ_high * ∫ ω, ‖V_sum k ω‖ ∂P +
          ∫ ω, ‖dualOfInner e (D_sum k ω)‖ ∂P := by
      refine (integral_mono (he_int k) hi1234 (he_pt k)).trans_eq ?_
      rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hint_x : ∀ t, ∫ ω, ‖dualOfInner e (gradient f (x_tilde t ω))‖ ∂P =
        ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := fun t ↦
      integral_congr_ae ((hx_ae t).mono fun ω hω ↦ by simp [x, hω])
    have hW_peel : ∫ ω, ‖W_sum k ω‖ ∂P ≤ ((1 - α) / Real.sqrt α) * A_peel +
        (b_coeff / ρ_low) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) *
          ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := by
      have hp := expected_norm_peelback_mds_le hS_mds hS_L2 (fun t ↦ (1 - α) ^ (k - t))
        (fun _ ↦ A_peel) B_peel hB_nn hB_int hS_peel k
      have hs : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 ≤ (1 - α) ^ 2 / α := by
        have hrew : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 =
            (1 - α) ^ 2 * ∑ t ∈ Finset.range k, (1 - α) ^ (2 * (k - 1 - t)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          have := Finset.mem_range.mp ht
          rw [← pow_mul, show (k - t) * 2 = 2 + 2 * (k - 1 - t) by omega, pow_add]
        have hrefl : ∑ t ∈ Finset.range k, (1 - α) ^ (2 * (k - 1 - t)) =
            ∑ j ∈ Finset.range k, ((1 - α) ^ 2) ^ j :=
          (Finset.sum_congr rfl fun t _ ↦ by rw [pow_mul]).trans
            (Finset.sum_range_reflect (fun j ↦ ((1 - α) ^ 2) ^ j) k)
        rw [hrew, hrefl]
        exact (mul_le_mul_of_nonneg_left (sum_one_sub_sq_pow_le hα0 hα1 k)
          (sq_nonneg _)).trans_eq (by ring)
      have h_first : Real.sqrt (∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 * A_peel ^ 2) ≤
          ((1 - α) / Real.sqrt α) * A_peel := by
        rw [← Finset.sum_mul]
        refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs (sq_nonneg _))).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (sub_nonneg.mpr hα1),
          Real.sqrt_sq (by dsimp [A_peel, c_drift]; positivity)]
      have h_second : ∑ t ∈ Finset.range k, |(1 - α) ^ (k - t)| * ∫ ω, B_peel t ω ∂P =
          (b_coeff / ρ_low) * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) *
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _),
          show ∫ ω, B_peel t ω ∂P = (b_coeff / ρ_low) *
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P by
              dsimp [B_peel]; rw [integral_const_mul, hint_x t]]
        ring
      exact hp.trans (by rw [h_second]; exact add_le_add h_first le_rfl)
    have hV_bound : ∫ ω, ‖V_sum k ω‖ ∂P ≤ Real.sqrt α * σ_g := by
      have hv := expected_norm_weighted_mds_le hV_mds hV_L2
        (fun t ↦ (1 - α) ^ (k - 1 - t) * α) (fun _ ↦ σ_g ^ 2) hV_var k
      have h_sum_v : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) ^ 2 * σ_g ^ 2 ≤
          α * σ_g ^ 2 := by
        rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, ← pow_mul, mul_comm (k - 1 - t) 2]]
        exact sum_one_sub_sq_pow_mul_sq_le hα0 hα1 k
      exact hv.trans ((Real.sqrt_le_sqrt h_sum_v).trans_eq
        (by rw [Real.sqrt_mul hα0.le, Real.sqrt_sq hσ_g]))
    have hD_bound : ∫ ω, ‖dualOfInner e (D_sum k ω)‖ ∂P ≤
        (∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * α) * c_drift +
        b_coeff * ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) *
          ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := by
      have h_le := (integral_mono hi4 (hD_dom_int k) (hD_sum_pt k)).trans_eq
        (integral_finsetSum _ fun t _ ↦ hD_term_int k t)
      have hterm_eq : ∀ t ∈ Finset.range k,
          ∫ ω, ((1 - α) ^ (k - 1 - t) * α) *
            (c_drift + b_coeff * ‖dualOfInner e (gradient f (x_tilde t ω))‖) ∂P =
          ((1 - α) ^ (k - 1 - t) * α) * c_drift + b_coeff * (((1 - α) ^ (k - 1 - t) * α) *
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P) := fun t _ ↦ by
        rw [integral_const_mul, integral_add (integrable_const _) ((hG_int t).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, hint_x t]; ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum] at h_le
      exact h_le
    exact mvr_k_step_algebra hρ_l hρ_h.le hρ_le hα0 hα1 (by dsimp [c_drift]; positivity)
      (by dsimp [b_coeff]; positivity) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hmono hW_peel hV_bound hD_bound
  have hint_grad : ∀ k ≤ K, Integrable (fun ω ↦ ‖dualOfInner e (gradient f (x k ω))‖) P := by
    intro k _; obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd k
    have hm := ((((NonsmoothOptimization.continuous_dualOfInner e).comp
      hgrad_cont).norm).measurable.comp ((hx_tilde_meas k).mono (ℱ.le k) le_rfl))
    refine (integrable_const Cg).mono' (hm.aestronglyMeasurable.congr
      ((hx_ae k).mono fun ω hω ↦ by simp [x, hω])) ?_
    filter_upwards [hx_ae k] with ω hω
    simpa [x, hω, Real.norm_of_nonneg (norm_nonneg _)] using hCg ω
  have hint_err : ∀ k ≤ K,
      Integrable (fun ω ↦ ‖dualOfInner e (m k ω - gradient f (x k ω))‖) P := fun k _ ↦ by
    refine (he_int k).congr ?_
    filter_upwards [hx_ae k, hm_ae k, he_unroll k] with ω hxω hmω heω
    rw [← heω, show e_tilde k ω = m k ω - gradient f (x k ω) by simp [e_tilde, x, m, hxω, hmω]]
  have hLmo_x : ∀ k ω, IsLmoStep e η (x k ω) (m k ω) (x (k + 1) ω) := fun k ω ↦ by
    change IsLmoStep e η (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).1
      (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ k ω).2
      (mvrGenState useNext f_ξ α lmo ξ x₀ m₀ (k + 1) ω).1
    rw [mvrGenState]; exact hlmo.isLmoStep _ _
  have hdesc := lmo_expected_sum_descent_le (η := fun _ ↦ η) (x := x) (m := m) hgrad_lip hbdd
    (fun _ ↦ hη0.le) hLmo_x K (by simp only [x, mvrGenState]; exact integrable_const _)
    hint_grad hint_err
  rw [show ∫ ω, f (x 0 ω) - f_inf ∂P = f x₀ - f_inf by
    simp only [x, mvrGenState, integral_const, probReal_univ, one_smul]] at hdesc
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    at hdesc
  rw [← Finset.mul_sum] at hdesc
  have herr_sum : ∑ k ∈ Finset.range (K + 1), η * ∫ ω, ‖dualOfInner e (m k ω -
        gradient f (x k ω))‖ ∂P ≤
      (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      ((K : ℝ) + 1) * η * ((5 / 4 : ℝ) * Real.sqrt 2 * (ρ_high / ρ_low) *
        (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) * Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / Real.sqrt α) +
        ρ_high * Real.sqrt α * σ_g) +
      (η * (2 * Real.sqrt 2 * (ρ_high / ρ_low) * ℒ₁ *
        Real.exp (6 * ℒ₁ ^ 2 * η ^ 2) * (η / α))) *
        ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P := by
    let c_grad : ℝ := (ρ_high / ρ_low) * b_coeff
    have hsum1 := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦
      mul_le_mul_of_nonneg_left (herr_k_bound k) hη0.le
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum1
    have h1 : η * ∑ k ∈ Finset.range (K + 1), (1 - α) ^ k *
        (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) ≤
        (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (sum_one_sub_pow_le hα0 hα1 (K + 1)) (integral_nonneg fun _ ↦ norm_nonneg _))
        hη0.le).trans_eq (by rw [div_eq_mul_inv]; ring)
    have h2 : η * (c_grad * ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k,
        (1 - α) ^ (k - 1 - t) * ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P) ≤
        (η * (c_grad / α)) *
          ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P := by
      have hds := double_sum_one_sub_pow_pred_left_le hα0 hα1
        (a := fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P)
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) K
      have hc : 0 ≤ η * c_grad := by dsimp [c_grad, b_coeff]; positivity
      exact ((mul_le_mul_of_nonneg_left hds hc).trans_eq (by ring)).trans_eq' (by ring)
    rw [← Finset.mul_sum]
    refine hsum1.trans ((add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) h2).trans_eq ?_)
    dsimp [c_drift, c_grad, b_coeff]; ring
  exact mvr_algebra_combine hL₀ hL₁ hℒ₀ hℒ₁ hσ_g hρ_l hρ_h hρ_le
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (minExpectedGradNorm_le_avg P e f x K) hdesc herr_sum

/-- `O((K + 1)^{-1/3})` expected dual-gradient-norm convergence for the endpoint-gradient MVR
update (`mvrUpdateState`) under `(L₀, L₁)`-relaxed smoothness and mean-squared `(ℒ₀, ℒ₁)`-relaxed
smoothness. -/
theorem mvr_update_convergence {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μD : Measure Ξ}
    [IsProbabilityMeasure μD] {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {σ_g f_inf L₀ L₁ ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g) (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hℒ₁ : 0 < ℒ₁) (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (lmo : E → E) (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta : ℝ := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
    let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    IsMeasurableLmo e η lmo →
      minExpectedGradNorm P e f (mvrUpdateIterates f_ξ α lmo ξ x₀ m₀) K ≤
        2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
          ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
          Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) * (hat_eta / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  intro hat_eta α η hlmo
  have heq : mvrUpdateIterates f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrGenState true f_ξ α lmo ξ x₀ m₀ k ω).1 := by
    ext k ω; simp [mvrUpdateIterates_apply, mvrGenState_true]
  rw [heq]
  exact (mvr_generic_convergence true hgrad_var hbdd hgrad_lip hL₁ hms_lip hℒ₁ hnc hξ
    lmo x₀ m₀ hm₀_meas hm₀_int K hlmo).trans_eq rfl

/-- `O((K + 1)^{-1/3})` expected dual-gradient-norm convergence for the base-point MVR update
(`mvrLiteralState`) under `(L₀, L₁)`-relaxed smoothness and mean-squared `(ℒ₀, ℒ₁)`-relaxed
smoothness. -/
theorem mvr_literal_convergence {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μD : Measure Ξ}
    [IsProbabilityMeasure μD] {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {σ_g f_inf L₀ L₁ ℒ₀ ℒ₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g) (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hms_lip : IsMeanSquaredRelaxedGradLipschitz e μD ℒ₀ ℒ₁ (fun ξ x ↦ gradient (f_ξ ξ) x))
    (hℒ₁ : 0 < ℒ₁) (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (lmo : E → E) (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta : ℝ := (1 / 3 : ℝ) * min L₁⁻¹ ((11 * ℒ₁)⁻¹ * (ρ_high / ρ_low)⁻¹)
    let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    IsMeasurableLmo e η lmo →
      minExpectedGradNorm P e f (mvrLiteralIterates f_ξ α lmo ξ x₀ m₀) K ≤
        2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
          ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (ρ_high / ρ_low) * (ℒ₀ + 2 * ℒ₁ * ρ_high * σ_g) *
          Real.exp (6 * ℒ₁ ^ 2 * hat_eta ^ 2) * (hat_eta / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  intro hat_eta α η hlmo
  have heq : mvrLiteralIterates f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (mvrGenState false f_ξ α lmo ξ x₀ m₀ k ω).1 := by
    ext k ω; simp [mvrLiteralIterates_apply, mvrGenState_false]
  rw [heq]
  exact (mvr_generic_convergence false hgrad_var hbdd hgrad_lip hL₁ hms_lip hℒ₁ hnc hξ
    lmo x₀ m₀ hm₀_meas hm₀_int K hlmo).trans_eq rfl

end Theorem4

/-! ### Section 5: Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Concrete intended-domain witness instantiating `mvr_update_convergence` on
`Core.exists_logisticWelsch_witness` for both `ℓ₂` and `ℓ_∞` norms over the canonical i.i.d.
product measure on `ℕ → Bool`. -/
theorem mvr_update_logisticWelsch_witness (x₀ m₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)), IsProbabilityMeasure P ∧
      let f_ξ := logisticWelschSample 1
      let f := logisticWelschObj 1
      let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
      let e₂ := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
      let hat_eta₂ : ℝ := (1 / 3 : ℝ) * min (1 : ℝ)⁻¹ ((11 * 1)⁻¹ * (1 / 1 : ℝ)⁻¹)
      let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let η₂ : ℝ := hat_eta₂ / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let lmo₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ (-η₂ / ‖u‖) • u
      let eInf := PiLp.idCLE ℝ (Fin 2) 2 ⊤
      let hat_etaInf : ℝ :=
        (1 / 3 : ℝ) * min (1 : ℝ)⁻¹ ((11 * 1)⁻¹ * (Real.sqrt 2 / 1)⁻¹)
      let ηInf : ℝ := hat_etaInf / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let lmoInf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -ηInf * Real.sign (u i))
      IsIndependentSampleSeq ℱ P fairBoolMeasure ξ ∧
      (minExpectedGradNorm P e₂ f (mvrUpdateIterates f_ξ α lmo₂ ξ x₀ (fun _ ↦ m₀)) K ≤
        2 * (f x₀ - 0) / (hat_eta₂ * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * (‖dualOfInner e₂ (m₀ - gradient f x₀)‖ + 1 * 1) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_eta₂ * 5 * Real.exp (1 * hat_eta₂) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (1 / 1) * (5 + 2 * 1 * 1 * 1) * Real.exp (6 * 1 ^ 2 * hat_eta₂ ^ 2) *
          (hat_eta₂ / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) ∧
      (minExpectedGradNorm P eInf f (mvrUpdateIterates f_ξ α lmoInf ξ x₀ (fun _ ↦ m₀)) K ≤
        2 * (f x₀ - 0) / (hat_etaInf * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * (‖dualOfInner eInf (m₀ - gradient f x₀)‖ + Real.sqrt 2 * 1) /
          ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_etaInf * 10 * Real.exp (1 * hat_etaInf) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (Real.sqrt 2 / 1) * (10 + 2 * 1 * Real.sqrt 2 * 1) *
          Real.exp (6 * 1 ^ 2 * hat_etaInf ^ 2) *
          (hat_etaInf / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) := by
  obtain ⟨_, _, _, hbdd, hgrad_var, _, _, _, hnc₂, hncInf,
    hgrad_lip₂, _, hms_lip₂, hgrad_lipInf, _, hms_lipInf⟩ := exists_logisticWelsch_witness
  obtain ⟨ℱ, P, hP, hξ⟩ := exists_independentSampleSeq fairBoolMeasure
  refine ⟨ℱ, P, hP, hξ, ?_, ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul] using mvr_update_convergence
      hgrad_var hbdd hgrad_lip₂ one_pos hms_lip₂ one_pos hnc₂ hξ
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K (isMeasurableLmo_l2 (by positivity))
  · simpa only [integral_const, probReal_univ, one_smul] using mvr_update_convergence
      hgrad_var hbdd hgrad_lipInf one_pos hms_lipInf one_pos hncInf hξ
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K
      (isMeasurableLmo_linfty_fin2 (by positivity))

/-- Concrete intended-domain witness instantiating `mvr_literal_convergence` on
`Core.exists_logisticWelsch_witness` for both `ℓ₂` and `ℓ_∞` norms over the canonical i.i.d.
product measure on `ℕ → Bool`. -/
theorem mvr_literal_logisticWelsch_witness (x₀ m₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)), IsProbabilityMeasure P ∧
      let f_ξ := logisticWelschSample 1
      let f := logisticWelschObj 1
      let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
      let e₂ := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
      let hat_eta₂ : ℝ := (1 / 3 : ℝ) * min (1 : ℝ)⁻¹ ((11 * 1)⁻¹ * (1 / 1 : ℝ)⁻¹)
      let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let η₂ : ℝ := hat_eta₂ / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let lmo₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ (-η₂ / ‖u‖) • u
      let eInf := PiLp.idCLE ℝ (Fin 2) 2 ⊤
      let hat_etaInf : ℝ :=
        (1 / 3 : ℝ) * min (1 : ℝ)⁻¹ ((11 * 1)⁻¹ * (Real.sqrt 2 / 1)⁻¹)
      let ηInf : ℝ := hat_etaInf / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let lmoInf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -ηInf * Real.sign (u i))
      IsIndependentSampleSeq ℱ P fairBoolMeasure ξ ∧
      (minExpectedGradNorm P e₂ f (mvrLiteralIterates f_ξ α lmo₂ ξ x₀ (fun _ ↦ m₀)) K ≤
        2 * (f x₀ - 0) / (hat_eta₂ * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * (‖dualOfInner e₂ (m₀ - gradient f x₀)‖ + 1 * 1) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_eta₂ * 5 * Real.exp (1 * hat_eta₂) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (1 / 1) * (5 + 2 * 1 * 1 * 1) * Real.exp (6 * 1 ^ 2 * hat_eta₂ ^ 2) *
          (hat_eta₂ / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) ∧
      (minExpectedGradNorm P eInf f (mvrLiteralIterates f_ξ α lmoInf ξ x₀ (fun _ ↦ m₀)) K ≤
        2 * (f x₀ - 0) / (hat_etaInf * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * (‖dualOfInner eInf (m₀ - gradient f x₀)‖ + Real.sqrt 2 * 1) /
          ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_etaInf * 10 * Real.exp (1 * hat_etaInf) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        8 * (Real.sqrt 2 / 1) * (10 + 2 * 1 * Real.sqrt 2 * 1) *
          Real.exp (6 * 1 ^ 2 * hat_etaInf ^ 2) *
          (hat_etaInf / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) := by
  obtain ⟨_, _, _, hbdd, hgrad_var, _, _, _, hnc₂, hncInf,
    hgrad_lip₂, _, hms_lip₂, hgrad_lipInf, _, hms_lipInf⟩ := exists_logisticWelsch_witness
  obtain ⟨ℱ, P, hP, hξ⟩ := exists_independentSampleSeq fairBoolMeasure
  refine ⟨ℱ, P, hP, hξ, ?_, ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul] using mvr_literal_convergence
      hgrad_var hbdd hgrad_lip₂ one_pos hms_lip₂ one_pos hnc₂ hξ
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K (isMeasurableLmo_l2 (by positivity))
  · simpa only [integral_const, probReal_univ, one_smul] using mvr_literal_convergence
      hgrad_var hbdd hgrad_lipInf one_pos hms_lipInf one_pos hncInf hξ
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K
      (isMeasurableLmo_linfty_fin2 (by positivity))

end Witnesses

end Papers.arxiv_2512_13227
end
