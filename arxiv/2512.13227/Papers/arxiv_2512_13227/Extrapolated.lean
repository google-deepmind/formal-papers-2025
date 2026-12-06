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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Extrapolated LMO Momentum Methods (`arXiv:2512.13227v1`)

## Main declarations

* `extrapolatedPoint`, `extrapolatedState`, `extrapolatedIterates`, `extrapolatedMomentum`.
* `extrapolated_convergence`, `extrapolated_literal_counterexample`,
  `extrapolated_logisticWelsch_witness`.

## Source correspondence

* Eq. (4) (`L307`): `extrapolatedPoint`, `extrapolatedState`.
* Theorem 3 (`L1154`, proof `L1330–1331`): `extrapolated_convergence`.

## Formalization notes

Literal statement `L1165` omits `hat_eta` inside `(M₀ + 2/3 M₁ L₀ exp(L₁ hat_eta))` (present in
proof `L1331`); `extrapolated_literal_counterexample` refutes `L1165` via a `C³` 2-cycle (`L1193`
also writes `x_{k+1}` for `y_{k+1}`). Proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_13227

open Filter MeasureTheory NonsmoothOptimization Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Extrapolated Momentum Algorithm & Algebraic Error Identity -/

section Algorithm

/-- Extrapolated evaluation point `y_{k+1} = x_{k+1} + ((1 - α) / α) • (x_{k+1} - x_k)`. -/
@[nolint defsWithUnderscore] def extrapolatedPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (x_curr x_next : E) : E := x_next + ((1 - α) / α) • (x_next - x_curr)

/-- Definitional unfolding of `extrapolatedPoint`. -/
theorem extrapolatedPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (x_curr x_next : E) :
    extrapolatedPoint α x_curr x_next = x_next + ((1 - α) / α) • (x_next - x_curr) := by rfl

/-- Pointwise evaluation of `extrapolatedPoint`. -/
@[simp, grind =]
theorem extrapolatedPoint_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (x_curr x_next : E) :
    extrapolatedPoint α x_curr x_next = x_next + ((1 - α) / α) • (x_next - x_curr) := by rfl

/-- Joint iterate-momentum state `(x_k, m_k)` of the LMO method with extrapolated momentum. -/
@[nolint defsWithUnderscore]
def extrapolatedState {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    let y := extrapolatedPoint α st.1 x_next
    (x_next, (1 - α) • st.2 + α • gradient (f_ξ (ξ k ω)) y)

/-- Initial extrapolated state `(x₀, m₀ ω)`. -/
@[simp, grind =]
theorem extrapolatedState_zero {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    extrapolatedState f_ξ α lmo ξ x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

/-- Recursive step of `extrapolatedState`. -/
@[simp, grind =]
theorem extrapolatedState_succ {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    extrapolatedState f_ξ α lmo ξ x₀ m₀ (k + 1) ω =
      let st := extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      (x_next, (1 - α) • st.2 + α • gradient (f_ξ (ξ k ω))
        (extrapolatedPoint α st.1 x_next)) := by rfl

/-- Definitional unfolding of `extrapolatedState` as a primitive recursion. -/
theorem extrapolatedState_def {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω =
      Nat.rec (fun ω ↦ (x₀, m₀ ω)) (fun k ih ω ↦
        let st := ih ω
        let x_next := st.1 + lmo st.2
        (x_next, (1 - α) • st.2 + α • gradient (f_ξ (ξ k ω))
          (extrapolatedPoint α st.1 x_next))) k ω := by
  induction k with | zero => rfl | succ k ih => simp [extrapolatedState_succ, ih]

/-- Iterate sequence `x_k` produced by LMO with extrapolated momentum. -/
@[nolint defsWithUnderscore]
def extrapolatedIterates {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E := (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).1

/-- Definitional unfolding of `extrapolatedIterates`. -/
theorem extrapolatedIterates_def {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    extrapolatedIterates f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Pointwise evaluation of `extrapolatedIterates`. -/
@[simp, grind =]
theorem extrapolatedIterates_apply {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    extrapolatedIterates f_ξ α lmo ξ x₀ m₀ k ω =
      (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).1 := by rfl

/-- Initial iterate `x_0 = x₀`. -/
theorem extrapolatedIterates_zero {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    extrapolatedIterates f_ξ α lmo ξ x₀ m₀ 0 ω = x₀ := by rfl

/-- Momentum sequence `m_k` produced by LMO with extrapolated momentum. -/
@[nolint defsWithUnderscore]
def extrapolatedMomentum {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E := (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).2

/-- Definitional unfolding of `extrapolatedMomentum`. -/
theorem extrapolatedMomentum_def {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) :
    extrapolatedMomentum f_ξ α lmo ξ x₀ m₀ =
      fun k ω ↦ (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Pointwise evaluation of `extrapolatedMomentum`. -/
@[simp, grind =]
theorem extrapolatedMomentum_apply {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    extrapolatedMomentum f_ξ α lmo ξ x₀ m₀ k ω =
      (extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω).2 := by rfl

/-- Initial momentum `m_0 = m₀ ω`. -/
theorem extrapolatedMomentum_zero {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_ξ : Ξ → E → ℝ) (α : ℝ) (lmo : E → E) (ξ : ℕ → Ω → Ξ)
    (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    extrapolatedMomentum f_ξ α lmo ξ x₀ m₀ 0 ω = m₀ ω := by rfl

/-- Distance bound `‖e (y - x_next)‖ ≤ ((1 - α) / α) * η` for the extrapolated point. -/
theorem norm_extrapolatedPoint_sub_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {α η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x_curr x_next : E}
    (hstep : ‖e (x_next - x_curr)‖ ≤ η) :
    ‖e (extrapolatedPoint α x_curr x_next - x_next)‖ ≤ ((1 - α) / α) * η := by
  have hθ : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα1) hα0.le
  rw [extrapolatedPoint_apply, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left hstep hθ

/-- Coarse bound `((1 - α) / α) * η ≤ η / α` for `0 < α` and `0 ≤ η`. -/
theorem extrapolatedPoint_radius_le {α η : ℝ} (hα0 : 0 < α) (hη : 0 ≤ η) :
    ((1 - α) / α) * η ≤ η / α := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hη (by linarith)) hα0.le

private lemma extrapolated_err_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) {α : ℝ} (hα : α ≠ 0)
    (x_curr x_next m_curr g_y : E) :
    (1 - α) • m_curr + α • g_y - gradient f x_next =
      (1 - α) • (m_curr - gradient f x_curr) +
      (1 - α) • secondOrderTaylorErr f x_curr x_next +
      α • secondOrderTaylorErr f (extrapolatedPoint α x_curr x_next) x_next +
      α • (g_y - gradient f (extrapolatedPoint α x_curr x_next)) := by
  set H := TauCeti.hessianOperator f x_next
  set y := extrapolatedPoint α x_curr x_next
  have hcancel : (1 - α) • (x_curr - x_next) + α • (y - x_next) = 0 := by
    simp only [y, extrapolatedPoint_apply, add_sub_cancel_left, smul_smul]
    rw [mul_div_cancel₀ _ hα]; module
  have hH0 : (1 - α) • H (x_curr - x_next) + α • H (y - x_next) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, hcancel, map_zero]
  simp only [secondOrderTaylorErr_def]
  calc (1 - α) • m_curr + α • g_y - gradient f x_next
      = (1 - α) • m_curr + α • g_y - gradient f x_next -
          ((1 - α) • H (x_curr - x_next) + α • H (y - x_next)) := by rw [hH0, sub_zero]
    _ = _ := by module

end Algorithm

/-! ### Section 2: Algebraic, Exponential, and Double-Sum Helpers -/

section Helpers

private lemma theta_identity {α : ℝ} (hα : 0 < α) :
    let θ := (1 - α) / α; (1 - α) + α * θ ^ 2 = θ := by
  intro θ; dsimp only [θ]; field_simp [hα.ne']; ring

private lemma theta_le_inv {α : ℝ} (hα0 : 0 < α) : (1 - α) / α ≤ 1 / α :=
  div_le_div_of_nonneg_right (by linarith) hα0.le

private lemma theta_cube_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let θ := (1 - α) / α; (1 - α) + α * θ ^ 3 ≤ 1 / α ^ 2 := by
  intro θ
  rw [show (1 - α) + α * θ ^ 3 = ((1 - α) * (1 - 2 * α * (1 - α))) / α ^ 2 by
    dsimp only [θ]; field_simp [hα0.ne']; ring]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
  have : 1 - 2 * α * (1 - α) ≤ 1 := by nlinarith
  have : 0 ≤ 1 - 2 * α * (1 - α) := by nlinarith [sq_nonneg (α - 1 / 2)]
  nlinarith

private lemma exp_one_third_lt : Real.exp ((1 : ℝ) / 3) < (1.4 : ℝ) := by
  by_contra h
  have hpow := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3
  have hexp3 : (Real.exp ((1 : ℝ) / 3)) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [Real.exp_one_lt_d9, hexp3, show (1.4 : ℝ) ^ 3 = 2.744 by norm_num]

private lemma theta_coeff_ge_half {L₁ η α M₁ : ℝ} (hL₁ : 0 ≤ L₁) (hη : 0 ≤ η)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hL₁_bd : L₁ * (η / α) ≤ 1 / 3)
    (hM₁_bd : M₁ * (η / α) ^ 2 ≤ 1 / 9) :
    (1 / 2 : ℝ) ≤ descentCoeff L₁ η -
      (M₁ + (2 / 3 : ℝ) * M₁ * L₁ * (η / α) * Real.exp (L₁ * (η / α))) * (η / α) ^ 2 := by
  have hL₁η_le : L₁ * η ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left (le_div_self hη hα0 hα1) hL₁).trans hL₁_bd
  have hexp1 : Real.exp (L₁ * η) ≤ (1.4 : ℝ) :=
    (Real.exp_le_exp.mpr hL₁η_le).trans exp_one_third_lt.le
  have hexp2 : Real.exp (L₁ * (η / α)) ≤ (1.4 : ℝ) :=
    (Real.exp_le_exp.mpr hL₁_bd).trans exp_one_third_lt.le
  have h1 : Real.exp (L₁ * η) * (L₁ * η / 2) ≤ (7 / 30 : ℝ) := by
    linarith [mul_le_mul hexp1 (div_le_div_of_nonneg_right hL₁η_le two_pos.le)
      (div_nonneg (mul_nonneg hL₁ hη) two_pos.le) (by norm_num)]
  have h3 : (2 / 3 : ℝ) * M₁ * L₁ * (η / α) * Real.exp (L₁ * (η / α)) * (η / α) ^ 2 ≤
      (14 / 405 : ℝ) := by
    have hprod := mul_le_mul (mul_le_mul hM₁_bd hL₁_bd (mul_nonneg hL₁ (div_nonneg hη hα0.le))
      (by norm_num)) hexp2 (Real.exp_pos _).le (by norm_num)
    linarith [show (2 / 3 : ℝ) * M₁ * L₁ * (η / α) * Real.exp (L₁ * (η / α)) * (η / α) ^ 2 =
      (2 / 3 : ℝ) * ((M₁ * (η / α) ^ 2) * (L₁ * (η / α)) * Real.exp (L₁ * (η / α))) by ring]
  rw [descentCoeff_apply]; linarith [show (M₁ + (2 / 3 : ℝ) * M₁ * L₁ * (η / α) *
      Real.exp (L₁ * (η / α))) * (η / α) ^ 2 = M₁ * (η / α) ^ 2 +
    (2 / 3 : ℝ) * M₁ * L₁ * (η / α) * Real.exp (L₁ * (η / α)) * (η / α) ^ 2 by ring]

private lemma double_sum_one_sub_pow_pred_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * a (t + 1) ≤
      (1 / α) * ∑ k ∈ Finset.range (K + 1), a k := by
  have hswap :
      ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * a (t + 1) =
        ∑ t ∈ Finset.range K,
          (∑ k ∈ Finset.Ico (t + 1) (K + 1), (1 - α) ^ (k - 1 - t)) * a (t + 1) := by
    rw [Finset.sum_congr rfl fun k hk ↦ show ∑ t ∈ Finset.range k,
        (1 - α) ^ (k - 1 - t) * a (t + 1) = ∑ t ∈ Finset.range K,
          if t < k then (1 - α) ^ (k - 1 - t) * a (t + 1) else 0 from by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; have := Finset.mem_range.mp hk
      simp only [Finset.mem_range, Finset.mem_filter]; omega]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega
  have hgeom : ∀ t : ℕ, ∑ k ∈ Finset.Ico (t + 1) (K + 1), (1 - α) ^ (k - 1 - t) ≤ 1 / α :=
    fun t ↦ by rw [Finset.sum_Ico_eq_sum_range]; simpa only
      [show ∀ j : ℕ, t + 1 + j - 1 - t = j by omega] using sum_one_sub_pow_le hα0 hα1 _
  have h1 : ∑ t ∈ Finset.range K,
      (∑ k ∈ Finset.Ico (t + 1) (K + 1), (1 - α) ^ (k - 1 - t)) * a (t + 1) ≤
      (1 / α) * ∑ t ∈ Finset.range K, a (t + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hgeom t) (ha (t + 1))
  rw [hswap]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by rw [Finset.sum_range_succ' a K]; linarith [ha 0]) (by positivity))

end Helpers

/-! ### Section 3: Repaired Theorem 3 (Convergence of Extrapolated Momentum) -/

section Theorem3

private lemma schedule_properties {L₁ M₁ : ℝ} (hL₁ : 0 < L₁) (hM₁ : 0 < M₁) (K : ℕ) :
    let N : ℝ := (K : ℝ) + 1
    let hat_eta : ℝ := min (1 / (3 * L₁)) (1 / (3 * Real.sqrt M₁))
    let α : ℝ := 1 / N ^ ((4 : ℝ) / 7)
    let η : ℝ := hat_eta / N ^ ((5 : ℝ) / 7)
    1 ≤ N ∧ 0 < hat_eta ∧ 0 < α ∧ α ≤ 1 ∧ 0 < η ∧ η ≤ hat_eta ∧
      η / α = hat_eta / N ^ ((1 : ℝ) / 7) ∧ η / α ≤ hat_eta ∧
      L₁ * (η / α) ≤ 1 / 3 ∧ M₁ * (η / α) ^ 2 ≤ 1 / 9 ∧
      Real.sqrt α = 1 / N ^ ((2 : ℝ) / 7) ∧
      (η / α) ^ 2 = hat_eta ^ 2 / N ^ ((2 : ℝ) / 7) ∧
      N ^ ((2 : ℝ) / 7) ≤ α * N ∧ η * N = hat_eta * N ^ ((2 : ℝ) / 7) := by
  intro N hat_eta α η
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hN0 : 0 < N := by linarith
  have hsM₁ : 0 < Real.sqrt M₁ := Real.sqrt_pos.mpr hM₁
  have hhat0 : 0 < hat_eta := lt_min (by positivity) (by positivity)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (Real.one_le_rpow hN1 (by norm_num)) (by positivity)
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ hat_eta := div_le_self hhat0.le (Real.one_le_rpow hN1 (by norm_num))
  have hratio : η / α = hat_eta / N ^ ((1 : ℝ) / 7) := by
    dsimp [η, α]
    rw [div_div_eq_mul_div, div_one, show hat_eta / N ^ ((5 : ℝ) / 7) * N ^ ((4 : ℝ) / 7) =
      hat_eta * (N ^ ((4 : ℝ) / 7) / N ^ ((5 : ℝ) / 7)) by ring, ← Real.rpow_sub hN0,
      show (4 : ℝ) / 7 - 5 / 7 = -(1 / 7) by norm_num, Real.rpow_neg hN0.le, ← div_eq_mul_inv]
  have hratio_le : η / α ≤ hat_eta :=
    hratio ▸ div_le_self hhat0.le (Real.one_le_rpow hN1 (by norm_num))
  have hL₁_bd : L₁ * (η / α) ≤ 1 / 3 := by
    have h1 := (min_le_left _ _ : hat_eta ≤ 1 / (3 * L₁)); rw [le_div_iff₀ (by positivity)] at h1
    exact (mul_le_mul_of_nonneg_left hratio_le hL₁.le).trans (by linarith)
  have hM₁_bd : M₁ * (η / α) ^ 2 ≤ 1 / 9 := by
    have h1 := (min_le_right _ _ : hat_eta ≤ 1 / (3 * Real.sqrt M₁))
    rw [le_div_iff₀ (by positivity)] at h1
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₁.le] at hsq
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le 2)
      hM₁.le).trans (by linarith)
  have hsqrt_α : Real.sqrt α = 1 / N ^ ((2 : ℝ) / 7) := by
    have hsq : (N ^ ((2 : ℝ) / 7)) ^ 2 = N ^ ((4 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    rw [show α = (1 / N ^ ((2 : ℝ) / 7)) ^ 2 by dsimp [α]; rw [div_pow, one_pow, hsq]]
    exact Real.sqrt_sq (by positivity)
  have hratio_sq : (η / α) ^ 2 = hat_eta ^ 2 / N ^ ((2 : ℝ) / 7) := by
    rw [hratio, div_pow, show (N ^ ((1 : ℝ) / 7)) ^ 2 = N ^ ((2 : ℝ) / 7) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num]
  have hαN : N ^ ((2 : ℝ) / 7) ≤ α * N := by
    rw [show α * N = N ^ ((3 : ℝ) / 7) by
      dsimp [α]; rw [one_div_mul_eq_div, show N / N ^ ((4 : ℝ) / 7) =
        N ^ (1 : ℝ) / N ^ ((4 : ℝ) / 7) by rw [Real.rpow_one], ← Real.rpow_sub hN0]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hηN : η * N = hat_eta * N ^ ((2 : ℝ) / 7) := by
    dsimp [η]
    rw [show hat_eta / N ^ ((5 : ℝ) / 7) * N = hat_eta * (N ^ (1 : ℝ) / N ^ ((5 : ℝ) / 7)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_sub hN0]; norm_num
  exact ⟨hN1, hhat0, hα0, hα1, hη0, hη_le, hratio, hratio_le, hL₁_bd, hM₁_bd,
    hsqrt_α, hratio_sq, hαN, hηN⟩

private lemma rDet_norm_bound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : E ≃L[ℝ] F} {f : E → ℝ}
    {L₀ L₁ M₀ M₁ α η : ℝ} (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 ≤ L₁)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη0 : 0 ≤ η) (x_curr x_next : E) (hx_norm : ‖e (x_next - x_curr)‖ ≤ η) :
    let y := extrapolatedPoint α x_curr x_next
    let C₀ := (M₀ / 2 + M₁ / 3 * L₀ * (η / α) * Real.exp (L₁ * (η / α))) * (η ^ 2 / α)
    let C₁ := (M₁ / 2 + M₁ / 3 * L₁ * (η / α) * Real.exp (L₁ * (η / α))) * (η ^ 2 / α)
    ‖dualOfInner e ((1 - α) • secondOrderTaylorErr f x_curr x_next +
        α • secondOrderTaylorErr f y x_next)‖ ≤
      C₀ + C₁ * ‖dualOfInner e (gradient f x_next)‖ := by
  intro y C₀ C₁
  have hL₀ := hgrad_lip.nonneg_left; have hM₀ := hhess_lip.nonneg_left
  have hM₁ := hhess_lip.nonneg_right
  set G := ‖dualOfInner e (gradient f x_next)‖
  set θ := (1 - α) / α
  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hα1) hα0.le
  have hy_norm : ‖e (y - x_next)‖ ≤ θ * η := norm_extrapolatedPoint_sub_le e hα0 hα1 hx_norm
  have htri : ‖dualOfInner e ((1 - α) • secondOrderTaylorErr f x_curr x_next +
      α • secondOrderTaylorErr f y x_next)‖ ≤
      (1 - α) * ‖dualOfInner e (secondOrderTaylorErr f x_curr x_next)‖ +
        α * ‖dualOfInner e (secondOrderTaylorErr f y x_next)‖ := by
    rw [← dualOfInnerCLM_apply, map_add, map_smul, map_smul, dualOfInnerCLM_apply,
      dualOfInnerCLM_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
      Real.norm_of_nonneg hα0.le]
  have hx_rev : ‖e (x_curr - x_next)‖ ≤ η := by rwa [← neg_sub x_next x_curr, map_neg, norm_neg]
  have htay1 : ‖dualOfInner e (secondOrderTaylorErr f x_curr x_next)‖ ≤
      ((M₀ + M₁ * G) / 2) * η ^ 2 +
        ((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * η ^ 3 := by
    refine (norm_dualOfInner_secondOrderTaylorErr_le hgrad_lip hhess_lip _ _).trans ?_
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hx_rev.trans (le_div_self hη0 hα0 hα1)) hL₁)
    gcongr
  have htay2 : ‖dualOfInner e (secondOrderTaylorErr f y x_next)‖ ≤
      ((M₀ + M₁ * G) / 2) * (θ * η) ^ 2 +
        ((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * (θ * η) ^ 3 := by
    refine (norm_dualOfInner_secondOrderTaylorErr_le hgrad_lip hhess_lip _ _).trans ?_
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hy_norm.trans (extrapolatedPoint_radius_le hα0 hη0)) hL₁)
    gcongr
  have hcomb := htri.trans (add_le_add (mul_le_mul_of_nonneg_left htay1 (sub_nonneg.mpr hα1))
    (mul_le_mul_of_nonneg_left htay2 hα0.le))
  have hA := mul_le_mul_of_nonneg_right ((theta_identity hα0).le.trans (theta_le_inv hα0))
    (by positivity : 0 ≤ ((M₀ + M₁ * G) / 2) * η ^ 2)
  have hB := mul_le_mul_of_nonneg_right (theta_cube_le hα0 hα1)
    (by positivity : 0 ≤ ((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * η ^ 3)
  linarith [show (1 - α) * (((M₀ + M₁ * G) / 2) * η ^ 2 +
        ((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * η ^ 3) +
      α * (((M₀ + M₁ * G) / 2) * (θ * η) ^ 2 +
        ((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * (θ * η) ^ 3) =
      ((1 - α) + α * θ ^ 2) * (((M₀ + M₁ * G) / 2) * η ^ 2) +
      ((1 - α) + α * θ ^ 3) * (((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * η ^ 3)
    by ring,
    show C₀ + C₁ * G = (1 / α) * (((M₀ + M₁ * G) / 2) * η ^ 2) +
      (1 / α ^ 2) * (((M₁ / 3) * (L₀ + L₁ * G) * Real.exp (L₁ * (η / α))) * η ^ 3) by
      dsimp only [C₀, C₁]; ring]

private lemma exists_extrapolated_surrogate {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD] {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {lmo : E → E} {ξ : ℕ → Ω → Ξ} {σ_g M₀ M₁ α η : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f) (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (hlmo : IsMeasurableLmo e η lmo) (hα : α ≠ 0) (x₀ : E) (m₀ : Ω → E) (hm₀ : Measurable[ℱ 0] m₀) :
    ∃ (xT mT yT d : ℕ → Ω → E),
      (∀ k, Measurable[ℱ k] (xT k)) ∧ (∀ k, Measurable[ℱ k] (mT k)) ∧
      (∀ k, extrapolatedIterates f_ξ α lmo ξ x₀ m₀ k =ᵐ[P] xT k) ∧
      (∀ ω, xT 0 ω = x₀) ∧ (∀ ω, mT 0 ω = m₀ ω) ∧
      (∀ k ω, yT k ω = extrapolatedPoint α (xT k ω) (xT (k + 1) ω)) ∧
      (∀ k ω, IsLmoStep e η (xT k ω) (mT k ω) (xT (k + 1) ω)) ∧
      IsMartingaleDifference d ℱ P ∧ (∀ t, MemLp (d t) 2 P) ∧
      (∀ t, ∫ ω, ‖d t ω‖ ^ 2 ∂P ≤ σ_g ^ 2) ∧
      (∀ k ω, (mT (k + 1) ω - gradient f (xT (k + 1) ω)) =
        (1 - α) • (mT k ω - gradient f (xT k ω)) +
        (((1 - α) • secondOrderTaylorErr f (xT k ω) (xT (k + 1) ω) +
          α • secondOrderTaylorErr f (yT k ω) (xT (k + 1) ω)) + α • d k ω)) := by
  obtain ⟨Φ, hΦ_sm, hΦ_ae⟩ := caratheodory_stronglyMeasurable_ae_eq
    (g := fun z y ↦ gradient (f_ξ z) y) hgrad_var.continuous_grad hgrad_var.aestronglyMeasurable
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hΦ_ae)
  have hΦ_ae_ξ : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ y : E, gradient (f_ξ (ξ k ω)) y = Φ (y, ξ k ω) := fun k ↦ by
    have hP0 : P ((ξ k) ⁻¹' N₀) = 0 := by
      rw [← Measure.map_apply (hξ.measurable k) hN₀_meas, hξ.map_eq k, hN₀_zero]
    have hNc : ((ξ k) ⁻¹' N₀)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
    filter_upwards [hNc] with ω hω y
    exact not_not.mp fun hne ↦ hω (hN₀_sub fun hall ↦ hne (hall y))
  let stT : ℕ → Ω → E × E := Nat.rec (fun ω ↦ (x₀, m₀ ω)) fun k ih ω ↦
    let st := ih ω; let x_next := st.1 + lmo st.2
    (x_next, (1 - α) • st.2 + α • Φ (extrapolatedPoint α st.1 x_next, ξ k ω))
  let xT : ℕ → Ω → E := fun k ω ↦ (stT k ω).1
  let mT : ℕ → Ω → E := fun k ω ↦ (stT k ω).2
  let yT : ℕ → Ω → E := fun k ω ↦ extrapolatedPoint α (xT k ω) (xT (k + 1) ω)
  have hstT_meas : ∀ k : ℕ, Measurable[ℱ k] (stT k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const.prodMk hm₀
    | succ k ih =>
      have hx_m : Measurable[ℱ k] (fun ω ↦ (stT k ω).1 + lmo (stT k ω).2) :=
        (measurable_fst.comp ih).add (hlmo.measurable.comp (measurable_snd.comp ih))
      have hy_m : Measurable[ℱ (k + 1)] (fun ω ↦
          extrapolatedPoint α (stT k ω).1 ((stT k ω).1 + lmo (stT k ω).2)) := by
        simp_rw [extrapolatedPoint_apply]
        exact (hx_m.add ((hx_m.sub (measurable_fst.comp ih)).const_smul ((1 - α) / α))).mono
          (ℱ.mono (Nat.le_succ k)) le_rfl
      have hΦ_m := hΦ_sm.measurable.comp (hy_m.prodMk (hξ.measurable_succ k))
      exact (hx_m.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk
        ((((measurable_snd.comp ih).mono (ℱ.mono (Nat.le_succ k)) le_rfl).const_smul _).add
          (hΦ_m.const_smul _))
  have hxT_meas : ∀ k : ℕ, Measurable[ℱ k] (xT k) := fun k ↦ measurable_fst.comp (hstT_meas k)
  have hmT_meas : ∀ k : ℕ, Measurable[ℱ k] (mT k) := fun k ↦ measurable_snd.comp (hstT_meas k)
  have hyT_meas : ∀ k : ℕ, Measurable[ℱ k] (yT k) := fun k ↦ by
    have hx1 := (hxT_meas k).add (hlmo.measurable.comp (hmT_meas k))
    simp only [yT, extrapolatedPoint_apply]
    exact hx1.add ((hx1.sub (hxT_meas k)).const_smul ((1 - α) / α))
  have hae_eq : ∀ k : ℕ, ∀ᵐ ω ∂P, extrapolatedState f_ξ α lmo ξ x₀ m₀ k ω = stT k ω := fun k ↦ by
    induction k with
    | zero => exact .of_forall fun _ ↦ rfl
    | succ k ih =>
      filter_upwards [ih, hΦ_ae_ξ k] with ω hω hΦω
      rw [extrapolatedState_succ, hω]; dsimp only [stT]; rw [hΦω]
  let d : ℕ → Ω → E := fun t ω ↦ Φ (yT t ω, ξ t ω) - gradient f (yT t ω)
  have hd_eq : ∀ t : ℕ, ∃ Ψ : E × Ξ → E, (d t =ᵐ[P] fun ω ↦ Ψ (yT t ω, ξ t ω)) ∧
      MemLp (fun ω ↦ Ψ (yT t ω, ξ t ω)) 2 P ∧
      P[fun ω ↦ Ψ (yT t ω, ξ t ω) | ℱ t] =ᵐ[P] (fun _ ↦ (0 : E)) ∧
      ∫ ω, ‖Ψ (yT t ω, ξ t ω)‖ ^ 2 ∂P ≤ σ_g ^ 2 := fun t ↦ by
    obtain ⟨Ψ, _, hΨ_ae, hΨ_mem, hΨ_ce, _, hΨ_int⟩ := caratheodory_freezing_L2
      (g := fun z y ↦ gradient (f_ξ z) y - gradient f y) (ψ := fun _ ↦ σ_g ^ 2)
      hξ (hyT_meas t) (fun z ↦ (hgrad_var.continuous_grad z).sub hhess_lip.continuous_gradient)
      (fun y ↦ (hgrad_var.aestronglyMeasurable y).sub aestronglyMeasurable_const)
      hgrad_var.integrable_sq_sub (integrable_const _) hgrad_var.var_le
    refine ⟨Ψ, ?_, hΨ_mem, hΨ_ce.trans (.of_forall fun ω ↦ ?_), by simpa using hΨ_int⟩
    · filter_upwards [hΦ_ae_ξ t, hΨ_ae] with ω h1ω h2ω
      dsimp [d]; rw [← h1ω (yT t ω), h2ω (yT t ω)]
    · dsimp only
      rw [integral_sub (hgrad_var.integrable _) (integrable_const _), hgrad_var.unbiased,
        integral_const, probReal_univ, one_smul, sub_self]
  have hd_mds : IsMartingaleDifference d ℱ P := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun t ↦ ?_,
      fun t ↦ (hd_eq t).elim fun Ψ h ↦ (h.2.1.ae_eq h.1.symm).integrable one_le_two,
      fun t ↦ (hd_eq t).elim fun Ψ h ↦ (condExp_congr_ae h.1).trans h.2.2.1⟩
    exact ((hΦ_sm.measurable.comp (((hyT_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl).prodMk
      (hξ.measurable_succ t))).sub (hhess_lip.continuous_gradient.measurable.comp
        ((hyT_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl))).stronglyMeasurable
  exact ⟨xT, mT, yT, d, hxT_meas, hmT_meas,
    fun k ↦ (hae_eq k).mono fun _ hω ↦ congr_arg Prod.fst hω,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun k ω ↦ hlmo.isLmoStep (xT k ω) (mT k ω),
    hd_mds, fun t ↦ (hd_eq t).elim fun _ h ↦ h.2.1.ae_eq h.1.symm,
    fun t ↦ (hd_eq t).elim fun _ h ↦
      (integral_congr_ae (h.1.mono fun _ hω ↦ by simp [hω])).le.trans h.2.2.2,
    fun k ω ↦ by
      have hm_succ : mT (k + 1) ω = (1 - α) • mT k ω + α • Φ (yT k ω, ξ k ω) := rfl
      dsimp only [d]
      rw [hm_succ, extrapolated_err_identity f hα (xT k ω) (xT (k + 1) ω) (mT k ω)
        (Φ (yT k ω, ξ k ω))]; module⟩

private lemma extrapolated_convergence_aux {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD] {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {lmo : E → E} {ξ : ℕ → Ω → Ξ} {σ_g f_inf L₀ L₁ M₀ M₁ ρ_low ρ_high θ_low θ_high hat_eta
      α η : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g) (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ)
    (hlmo : IsMeasurableLmo e η lmo) (hhat0 : 0 < hat_eta) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hη_le : η ≤ hat_eta) (hratio_le : η / α ≤ hat_eta)
    (hL₁_bd : L₁ * (η / α) ≤ 1 / 3) (hM₁_bd : M₁ * (η / α) ^ 2 ≤ 1 / 9)
    (hsqrt_α : Real.sqrt α = 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 7))
    (hratio_sq : (η / α) ^ 2 = hat_eta ^ 2 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 7))
    (hαN : ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) ≤ α * ((K : ℝ) + 1))
    (hηN : η * ((K : ℝ) + 1) = hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7))
    (hη_eq : η = hat_eta / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7)) :
    minExpectedGradNorm P e f (extrapolatedIterates f_ξ α lmo ξ x₀ m₀) K ≤
      2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
      4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
      2 * (M₀ + 2 / 3 * M₁ * L₀ * hat_eta * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) := by
  set N : ℝ := (K : ℝ) + 1; have hN0 : 0 < N := by positivity
  have hL₀ := hgrad_lip.nonneg_left; have hM₀ := hhess_lip.nonneg_left
  have hM₁ := hhess_lip.nonneg_right; have hσ_g := hgrad_var.nonneg
  have hρ_h := hnc.rho_high_pos.le
  obtain ⟨xT, mT, yT, d, hxT_meas, hmT_meas, hx_ae, hxT0, hmT0, hyT_eq, hxT_step,
    hd_mds, hd_L2, hd_var, heT_rec⟩ :=
    exists_extrapolated_surrogate hgrad_var hhess_lip hξ hlmo hα0.ne' x₀ m₀ hm₀_meas
  have hxT_norm : ∀ k ω, ‖e (xT (k + 1) ω - xT k ω)‖ ≤ η := fun k ω ↦ (hxT_step k ω).norm_sub_le
  let eT : ℕ → Ω → E := fun k ω ↦ mT k ω - gradient f (xT k ω)
  let rDet : ℕ → Ω → E := fun t ω ↦
    (1 - α) • secondOrderTaylorErr f (xT t ω) (xT (t + 1) ω) +
      α • secondOrderTaylorErr f (yT t ω) (xT (t + 1) ω)
  have heT_unroll : ∀ k ω, eT k ω = (1 - α) ^ k • (m₀ ω - gradient f x₀) +
      ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) • rDet t ω +
      ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω := fun k ω ↦ by
    have hu := error_unroll (fun _ ↦ α) (fun j ↦ eT j ω) (fun t ↦ rDet t ω + α • d t ω)
      (fun j ↦ heT_rec j ω) k
    simp only [prodOneSub_const, Nat.sub_zero] at hu
    rw [hu, show eT 0 ω = m₀ ω - gradient f x₀ by dsimp [eT]; rw [hxT0, hmT0], add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [smul_add, smul_smul, show k - (t + 1) = k - 1 - t by omega]
  let C₀ : ℝ := (M₀ / 2 + M₁ / 3 * L₀ * (η / α) * Real.exp (L₁ * (η / α))) * (η ^ 2 / α)
  let C₁ : ℝ := (M₁ / 2 + M₁ / 3 * L₁ * (η / α) * Real.exp (L₁ * (η / α))) * (η ^ 2 / α)
  have hrDet_bd : ∀ t ω, ‖dualOfInner e (rDet t ω)‖ ≤
      C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖ := fun t ω ↦ by
    dsimp only [rDet]; rw [hyT_eq]
    exact rDet_norm_bound hgrad_lip hL₁.le hhess_lip hα0 hα1 hη0.le _ _ (hxT_norm t ω)
  have hxT_grad_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖dualOfInner e (gradient f (xT k ω))‖) P :=
    fun k ↦ by
      have hm : Measurable (fun ω ↦ ‖dualOfInner e (gradient f (xT k ω))‖) :=
        ((NonsmoothOptimization.continuous_dualOfInner e).comp
          hhess_lip.continuous_gradient).norm.measurable.comp ((hxT_meas k).mono (ℱ.le k) le_rfl)
      exact (integrable_const (‖dualOfInner e (gradient f x₀)‖ + (L₀ + L₁ *
        ‖dualOfInner e (gradient f x₀)‖) * Real.exp (L₁ * ((k : ℝ) * η)) * ((k : ℝ) * η))).mono'
        hm.aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hstep := norm_dualOfInner_gradient_iterate_le hgrad_lip
            (x := fun j ↦ xT j ω) (fun j ↦ hxT_norm j ω) k
          rwa [hxT0 ω] at hstep)
  let e_mds : ℕ → Ω → ℝ := fun k ω ↦
    ‖dualOfInner e (∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω)‖
  have hm_sum : ∀ k : ℕ, Measurable (fun ω ↦
      ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω) := fun k ↦
    Finset.measurable_sum _ fun t _ ↦
      ((hd_mds.stronglyMeasurable_succ t).measurable.mono (ℱ.le (t + 1)) le_rfl).const_smul _
  have he_mds_int : ∀ k : ℕ, Integrable (e_mds k) P := fun k ↦ by
    have hdom : Integrable (fun ω ↦
        ρ_high * ∑ t ∈ Finset.range k, |(1 - α) ^ (k - 1 - t) * α| * ‖d t ω‖) P :=
      (integrable_finsetSum _ fun t _ ↦
        ((hd_L2 t).integrable one_le_two).norm.const_mul _).const_mul ρ_high
    refine hdom.mono' ((NonsmoothOptimization.continuous_dualOfInner e).norm.measurable.comp
        (hm_sum k)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hnc.dual_le_rho_high_mul _).trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun t _ ↦ by rw [norm_smul, Real.norm_eq_abs])) hρ_h)
  have heT_pt : ∀ k ω, ‖dualOfInner e (eT k ω)‖ ≤
      (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
      ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
        (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖) + e_mds k ω := fun k ω ↦ by
    have h1 : dualOfInner e (eT k ω) = (1 - α) ^ k • dualOfInner e (m₀ ω - gradient f x₀) +
        (∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) • dualOfInner e (rDet t ω)) +
        dualOfInner e (∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω) := by
      rw [heT_unroll k ω, ← dualOfInnerCLM_apply, map_add, map_add, map_smul, map_sum,
        dualOfInnerCLM_apply, dualOfInnerCLM_apply]
      simp only [dualOfInnerCLM_apply, map_smul]
    have h0 : ‖(1 - α) ^ k • dualOfInner e (m₀ ω - gradient f x₀)‖ =
        (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) k)]
    have hsum : ‖∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) • dualOfInner e (rDet t ω)‖ ≤
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
          (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _)]
      exact mul_le_mul_of_nonneg_left (hrDet_bd t ω) (pow_nonneg (sub_nonneg.mpr hα1) _)
    have htri : ‖dualOfInner e (eT k ω)‖ ≤ ‖(1 - α) ^ k • dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ‖∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) • dualOfInner e (rDet t ω)‖ + e_mds k ω :=
      h1 ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have heT_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖dualOfInner e (eT k ω)‖) P := fun k ↦ by
    have hm : Measurable (fun ω ↦ ‖dualOfInner e (eT k ω)‖) :=
      (NonsmoothOptimization.continuous_dualOfInner e).norm.measurable.comp
        (((hmT_meas k).mono (ℱ.le k) le_rfl).sub (hhess_lip.continuous_gradient.measurable.comp
          ((hxT_meas k).mono (ℱ.le k) le_rfl)))
    have hdom : Integrable (fun ω ↦
        (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
          (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖) + e_mds k ω) P :=
      ((hm₀_int.const_mul _).add (integrable_finsetSum _ fun t _ ↦
        ((integrable_const C₀).add ((hxT_grad_int (t + 1)).const_mul C₁)).const_mul _)).add
        (he_mds_int k)
    refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact heT_pt k ω
  have he_mds_exp : ∀ k : ℕ, ∫ ω, e_mds k ω ∂P ≤ ρ_high * σ_g * Real.sqrt α := fun k ↦ by
    have hint_norm : Integrable (fun ω ↦
        ‖∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω‖) P :=
      (integrable_finsetSum _ fun t _ ↦
        ((hd_L2 t).integrable one_le_two).norm.const_mul _).mono'
        (hm_sum k).norm.aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]))
    have h1 : ∫ ω, e_mds k ω ∂P ≤ ρ_high *
        ∫ ω, ‖∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • d t ω‖ ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (he_mds_int k) (hint_norm.const_mul ρ_high) fun ω ↦
        hnc.dual_le_rho_high_mul _
    have h2 := expected_norm_weighted_mds_le hd_mds hd_L2
      (fun t ↦ (1 - α) ^ (k - 1 - t) * α) (fun _ ↦ σ_g ^ 2) hd_var k
    have hsq : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) ^ 2 * σ_g ^ 2 ≤
        σ_g ^ 2 * α := by
      rw [← Finset.sum_mul, mul_comm _ (σ_g ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ_g)
      simpa only [mul_pow, ← pow_mul, mul_comm _ 2] using sum_one_sub_sq_pow_mul_sq_le hα0 hα1 k
    have h3 := (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg σ_g), Real.sqrt_sq hσ_g])
    exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hρ_h).trans_eq (by ring))
  let gExp : ℕ → ℝ := fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (xT k ω))‖ ∂P
  have hgExp_nn : ∀ k, 0 ≤ gExp k := fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have heT_exp_k : ∀ k : ℕ, ∫ ω, ‖dualOfInner e (eT k ω)‖ ∂P ≤
      (1 - α) ^ k * ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P +
      ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * (C₀ + C₁ * gExp (t + 1)) +
      ρ_high * σ_g * Real.sqrt α := fun k ↦ by
    have hi_term : ∀ t ∈ Finset.range k, Integrable (fun ω ↦ (1 - α) ^ (k - 1 - t) *
        (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖)) P := fun t _ ↦
      ((integrable_const C₀).add ((hxT_grad_int (t + 1)).const_mul C₁)).const_mul _
    have hi1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
        (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖)) P :=
      integrable_finsetSum _ hi_term
    have hi12 : Integrable (fun ω ↦
        (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
          (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖)) P :=
      (hm₀_int.const_mul _).add hi1
    have hm1 : ∫ ω, ‖dualOfInner e (eT k ω)‖ ∂P ≤ ∫ ω,
        ((1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
          ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) *
            (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖)) + e_mds k ω ∂P :=
      integral_mono (heT_int k) (hi12.add (he_mds_int k)) (heT_pt k)
    have hsum_eq : ∑ t ∈ Finset.range k, ∫ ω, (1 - α) ^ (k - 1 - t) *
        (C₀ + C₁ * ‖dualOfInner e (gradient f (xT (t + 1) ω))‖) ∂P =
        ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * (C₀ + C₁ * gExp (t + 1)) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [integral_const_mul, integral_add (integrable_const C₀)
          ((hxT_grad_int (t + 1)).const_mul C₁), integral_const, probReal_univ, one_smul,
          integral_const_mul]
    rw [integral_add hi12 (he_mds_int k), integral_add (hm₀_int.const_mul _) hi1,
      integral_const_mul, integral_finsetSum _ hi_term, hsum_eq] at hm1
    linarith [he_mds_exp k]
  have heT_sum_exp : ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (eT k ω)‖ ∂P ≤
      (1 / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + N * (C₀ / α) +
      (C₁ / α) * ∑ k ∈ Finset.range (K + 1), gExp k + N * (ρ_high * σ_g * Real.sqrt α) := by
    have hsum := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦ heT_exp_k k
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    have h0_sum : ∑ k ∈ Finset.range (K + 1),
        (1 - α) ^ k * ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P ≤
        (1 / α) * ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_one_sub_pow_le hα0 hα1 (K + 1))
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have hC0_sum : ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k,
        (1 - α) ^ (k - 1 - t) * C₀ ≤ N * (C₀ / α) := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
      rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j ↦ (1 - α) ^ j) k]
      exact (mul_le_mul_of_nonneg_right (sum_one_sub_pow_le hα0 hα1 k) (by positivity)).trans_eq
        (by ring)
    have hC1_sum : ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k,
        (1 - α) ^ (k - 1 - t) * (C₁ * gExp (t + 1)) ≤
        (C₁ / α) * ∑ k ∈ Finset.range (K + 1), gExp k := by
      have hfac : ∀ k, ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * (C₁ * gExp (t + 1)) =
          C₁ * ∑ t ∈ Finset.range k, (1 - α) ^ (k - 1 - t) * gExp (t + 1) := fun k ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (double_sum_one_sub_pow_pred_le hα0 hα1 hgExp_nn K)
        (by positivity)).trans_eq (by ring)
    have hmds_sum : ∑ _k ∈ Finset.range (K + 1), ρ_high * σ_g * Real.sqrt α =
        N * (ρ_high * σ_g * Real.sqrt α) := by simp [N, Nat.cast_add]
    linarith
  have hdesc := lmo_expected_sum_descent_le (P := P) hgrad_lip hbdd (fun _ ↦ hη0.le)
    (fun k ω ↦ hxT_step k ω) K (by simp only [hxT0]; exact integrable_const (f x₀))
    (fun k _ ↦ hxT_grad_int k) (fun k _ ↦ heT_int k)
  simp only [hxT0, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, integral_const, probReal_univ, one_smul] at hdesc
  have hϑ : (1 / 2 : ℝ) ≤ descentCoeff L₁ η - 2 * (C₁ / α) := by
    rw [show 2 * (C₁ / α) =
        (M₁ + (2 / 3 : ℝ) * M₁ * L₁ * (η / α) * Real.exp (L₁ * (η / α))) * (η / α) ^ 2 by
      dsimp only [C₁]; ring]
    exact theta_coeff_ge_half hL₁.le hη0.le hα0 hα1 hL₁_bd hM₁_bd
  have hpeel : η * (1 / 2 : ℝ) * ∑ k ∈ Finset.range (K + 1), gExp k ≤
      (f x₀ - f_inf) + (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) +
      2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      2 * η * N * (ρ_high * σ_g * Real.sqrt α) + 2 * η * N * (C₀ / α) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ hη0.le)
      (Finset.sum_nonneg (s := Finset.range (K + 1)) fun k _ ↦ hgExp_nn k)
    have h3 := mul_le_mul_of_nonneg_left heT_sum_exp (by positivity : 0 ≤ 2 * η)
    linarith [show η * (descentCoeff L₁ η - 2 * (C₁ / α)) * ∑ k ∈ Finset.range (K + 1), gExp k =
        η * descentCoeff L₁ η * ∑ k ∈ Finset.range (K + 1), gExp k -
        2 * η * ((C₁ / α) * ∑ k ∈ Finset.range (K + 1), gExp k) by ring,
      show 2 * η * ((1 / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + N * (C₀ / α) +
        (C₁ / α) * ∑ k ∈ Finset.range (K + 1), gExp k + N * (ρ_high * σ_g * Real.sqrt α)) =
        2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + 2 * η * N * (C₀ / α) +
        2 * η * ((C₁ / α) * ∑ k ∈ Finset.range (K + 1), gExp k) +
        2 * η * N * (ρ_high * σ_g * Real.sqrt α) by ring]
  have havg_xT : N⁻¹ * ∑ k ∈ Finset.range (K + 1), gExp k ≤
      2 * (f x₀ - f_inf) / (η * N) + L₀ * Real.exp (L₁ * η) * η +
      4 * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) / (α * N) +
      4 * ρ_high * σ_g * Real.sqrt α +
      2 * (M₀ + 2 / 3 * M₁ * L₀ * (η / α) * Real.exp (L₁ * (η / α))) * (η / α) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hpeel (by positivity : 0 ≤ η * (1 / 2 : ℝ) * N)
    have hL_eq : η * (1 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), gExp k) / (η * (1 / 2 : ℝ) * N) =
        N⁻¹ * ∑ k ∈ Finset.range (K + 1), gExp k := by field_simp [hη0.ne', hN0.ne']
    have hR_eq : ((f x₀ - f_inf) + (L₀ / 2) * (N * (Real.exp (L₁ * η) * η ^ 2)) +
        2 * (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
        2 * η * N * (ρ_high * σ_g * Real.sqrt α) +
        2 * η * N * (C₀ / α)) / (η * (1 / 2 : ℝ) * N) =
        2 * (f x₀ - f_inf) / (η * N) + L₀ * Real.exp (L₁ * η) * η +
        4 * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) / (α * N) +
        4 * ρ_high * σ_g * Real.sqrt α +
        2 * (M₀ + 2 / 3 * M₁ * L₀ * (η / α) * Real.exp (L₁ * (η / α))) * (η / α) ^ 2 := by
      dsimp only [C₀]; field_simp [hη0.ne', hα0.ne', hN0.ne']; ring
    linarith
  have hterm2 : L₀ * Real.exp (L₁ * η) * η ≤
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / N ^ ((5 : ℝ) / 7) := by
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη_le hL₁.le)
    calc L₀ * Real.exp (L₁ * η) * η ≤ L₀ * Real.exp (L₁ * hat_eta) * η := by gcongr
      _ = hat_eta * L₀ * Real.exp (L₁ * hat_eta) / N ^ ((5 : ℝ) / 7) := by rw [hη_eq]; ring
  have hterm3a : 4 * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) / (α * N) ≤
      4 * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) / N ^ ((2 : ℝ) / 7) := by
    have h_nn : 0 ≤ ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    gcongr
  have hterm4 : 2 * (M₀ + 2 / 3 * M₁ * L₀ * (η / α) * Real.exp (L₁ * (η / α))) * (η / α) ^ 2 ≤
      2 * (M₀ + 2 / 3 * M₁ * L₀ * hat_eta * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
        N ^ ((2 : ℝ) / 7) := by
    rw [hratio_sq, ← mul_div_assoc]
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hratio_le hL₁.le)
    gcongr
  have hmin : minExpectedGradNorm P e f (extrapolatedIterates f_ξ α lmo ξ x₀ m₀) K ≤
      N⁻¹ * ∑ k ∈ Finset.range (K + 1), gExp k := by
    refine (minExpectedGradNorm_le_avg P e f
      (extrapolatedIterates f_ξ α lmo ξ x₀ m₀) K).trans_eq ?_
    dsimp only [N, gExp]; exact congrArg (((K : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦
      integral_congr_ae ((hx_ae k).mono fun ω hω ↦ by simp only [hω]))
  linarith [show 2 * (f x₀ - f_inf) / (η * N) =
      2 * (f x₀ - f_inf) / (hat_eta * N ^ ((2 : ℝ) / 7)) from by rw [hηN],
    show 4 * ρ_high * σ_g * Real.sqrt α = 4 * (ρ_high * σ_g) / N ^ ((2 : ℝ) / 7) from by
      rw [hsqrt_α]; ring,
    show 4 * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) / N ^ ((2 : ℝ) / 7) +
      4 * (ρ_high * σ_g) / N ^ ((2 : ℝ) / 7) =
      4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
        N ^ ((2 : ℝ) / 7) by ring]

/-- Expected dual-gradient-norm `O((K + 1)^{-2/7})` convergence of extrapolated LMO momentum under
symmetric `(L₀, L₁)` gradient smoothness and `(M₀, M₁)` Hessian smoothness (with `hat_eta` in
`(M₀ + 2 / 3 * M₁ * L₀ * hat_eta * exp (L₁ * hat_eta))`). -/
theorem extrapolated_convergence {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μD : Measure Ξ}
    [IsProbabilityMeasure μD] {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F} {lmo : E → E}
    {ξ : ℕ → Ω → Ξ} {σ_g f_inf L₀ L₁ M₀ M₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g) (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hhess_lip : IsRelaxedHessianLipschitz e M₀ M₁ f) (hM₁ : 0 < M₁)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high) (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta := min (1 / (3 * L₁)) (1 / (3 * Real.sqrt M₁))
    let α := 1 / ((K : ℝ) + 1) ^ ((4 : ℝ) / 7)
    let η := hat_eta / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7)
    IsMeasurableLmo e η lmo →
    minExpectedGradNorm P e f (extrapolatedIterates f_ξ α lmo ξ x₀ m₀) K ≤
      2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
      4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
      2 * (M₀ + 2 / 3 * M₁ * L₀ * hat_eta * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) := by
  intro hat_eta α η hlmo
  obtain ⟨_, hhat0, hα0, hα1, hη0, hη_le, _, hratio_le, hL₁_bd, hM₁_bd,
    hsqrt_α, hratio_sq, hαN, hηN⟩ := schedule_properties hL₁ hM₁ K
  exact extrapolated_convergence_aux hgrad_var hbdd hgrad_lip hL₁ hhess_lip hnc hξ x₀ m₀
    hm₀_meas hm₀_int K hlmo hhat0 hα0 hα1 hη0 hη_le hratio_le hL₁_bd hM₁_bd hsqrt_α hratio_sq
    hαN hηN rfl

end Theorem3

/-! ### Section 4: Explicit `C³` 2-Cycle Counterexample to Literal Eq. L1165 -/

section Counterexample

/-- Smooth `C²` compactly supported bump `φ(u) = max(0, 1 - u⁴)³` (`(1 - u⁴)³` on `[-1, 1]`). -/
@[nolint defsWithUnderscore] def bumpPhi (u : ℝ) : ℝ := (max 0 (1 - u ^ 4)) ^ 3

/-- Definitional unfolding of `bumpPhi`. -/
theorem bumpPhi_def (u : ℝ) : bumpPhi u = (max 0 (1 - u ^ 4)) ^ 3 := by rfl

/-- Pointwise evaluation of `bumpPhi`. -/
@[simp, grind =]
theorem bumpPhi_apply (u : ℝ) : bumpPhi u = (max 0 (1 - u ^ 4)) ^ 3 := by rfl

/-- Explicit polynomial antiderivative `Φ(u)` of `φ` shifted by `-128 / 195`, clamped to
`[-1, 1]`. -/
@[nolint defsWithUnderscore] def bumpAntideriv (u : ℝ) : ℝ :=
  let s := max (-1) (min 1 u)
  s - 3 / 5 * s ^ 5 + 1 / 3 * s ^ 9 - 1 / 13 * s ^ 13

/-- Definitional unfolding of `bumpAntideriv`. -/
theorem bumpAntideriv_def (u : ℝ) :
    bumpAntideriv u =
      let s := max (-1) (min 1 u)
      s - 3 / 5 * s ^ 5 + 1 / 3 * s ^ 9 - 1 / 13 * s ^ 13 := by rfl

/-- Pointwise evaluation of `bumpAntideriv`. -/
@[simp, grind =]
theorem bumpAntideriv_apply (u : ℝ) :
    bumpAntideriv u =
      let s := max (-1) (min 1 u)
      s - 3 / 5 * s ^ 5 + 1 / 3 * s ^ 9 - 1 / 13 * s ^ 13 := by rfl

/-- Explicit `C³` 1D counterexample objective `f(t) = t² / 2 + G₀ Y_b Φ(t / Y_b)`. -/
@[nolint defsWithUnderscore] def ceObj (t : ℝ) : ℝ :=
  t ^ 2 / 2 + (81 / 400 : ℝ) * (9 * 10 ^ 5 : ℝ) * bumpAntideriv (t / (9 * 10 ^ 5 : ℝ))

/-- Definitional unfolding of `ceObj`. -/
theorem ceObj_def (t : ℝ) :
    ceObj t = t ^ 2 / 2 +
      (81 / 400 : ℝ) * (9 * 10 ^ 5 : ℝ) * bumpAntideriv (t / (9 * 10 ^ 5 : ℝ)) := by rfl

/-- Pointwise evaluation of `ceObj`. -/
@[simp, grind =]
theorem ceObj_apply (t : ℝ) :
    ceObj t = t ^ 2 / 2 +
      (81 / 400 : ℝ) * (9 * 10 ^ 5 : ℝ) * bumpAntideriv (t / (9 * 10 ^ 5 : ℝ)) := by rfl

private def bumpPhiDeriv (u : ℝ) : ℝ := -12 * u ^ 3 * (max 0 (1 - u ^ 4)) ^ 2

private def bumpPhiDeriv2 (u : ℝ) : ℝ :=
  by classical exact if |u| ≤ 1 then 12 * u ^ 2 * (1 - u ^ 4) * (11 * u ^ 4 - 3) else 0

private lemma pow_four_le_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : u ^ 4 ≤ 1 :=
  (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu)

private lemma one_lt_pow_four_of_one_lt_abs {u : ℝ} (hu : 1 < |u|) : 1 < u ^ 4 := by
  have h1 : 1 < |u| ^ 4 := one_lt_pow₀ hu (by norm_num)
  rwa [← abs_pow, show |u ^ 4| = u ^ 4 from abs_of_nonneg (by positivity)] at h1

private lemma continuous_piecewise_Icc {g₁ g₂ g₃ : ℝ → ℝ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (hc₃ : Continuous g₃)
    (hm : g₁ (-1) = g₂ (-1)) (hp : g₂ 1 = g₃ 1) :
    Continuous (fun u : ℝ ↦
      by classical exact if u ≤ -1 then g₁ u else if u ≤ 1 then g₂ u else g₃ u) := by
  classical
  let f : ℝ → ℝ := fun u ↦ if u ≤ -1 then g₁ u else if u ≤ 1 then g₂ u else g₃ u
  have hL : ContinuousOn f (Iic (-1)) :=
    hc₁.continuousOn.congr fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
  have hM : ContinuousOn f (Icc (-1) 1) := hc₂.continuousOn.congr fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · simp [f, hm]
    · simp [f, not_le.mpr hgt, hu.2]
  have hR : ContinuousOn f (Ici 1) := hc₃.continuousOn.congr fun u hu ↦ by
    have h1 : ¬ u ≤ -1 := by linarith [Set.mem_Ici.mp hu]
    rcases eq_or_lt_of_le hu with rfl | hgt
    · simp [f, h1, hp]
    · simp [f, h1, not_le.mpr hgt]
  have huniv : (Iic (-1 : ℝ) ∪ Icc (-1) 1) ∪ Ici 1 = Set.univ := by
    ext u; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases le_total u (-1) with h | h <;>
      [exact .inl (.inl h); rcases le_total u 1 with h2 | h2 <;>
        [exact .inl (.inr ⟨h, h2⟩); exact .inr h2]]
  have hAll := ((hL.union_of_isClosed hM isClosed_Iic isClosed_Icc).union_of_isClosed hR
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici)
  rwa [huniv, continuousOn_univ] at hAll

private lemma hasDerivAt_piecewise_Icc {g₁ g₂ g₃ g₁' g₂' g₃' : ℝ → ℝ}
    (hd₁ : ∀ u, HasDerivAt g₁ (g₁' u) u) (hd₂ : ∀ u, HasDerivAt g₂ (g₂' u) u)
    (hd₃ : ∀ u, HasDerivAt g₃ (g₃' u) u) (hm : g₁ (-1) = g₂ (-1)) (hp : g₂ 1 = g₃ 1)
    (hm' : g₁' (-1) = g₂' (-1)) (hp' : g₂' 1 = g₃' 1) (u : ℝ) :
    HasDerivAt (fun t ↦
        by classical exact if t ≤ -1 then g₁ t else if t ≤ 1 then g₂ t else g₃ t)
      (by classical exact if u ≤ -1 then g₁' u else if u ≤ 1 then g₂' u else g₃' u) u := by
  classical
  let f : ℝ → ℝ := fun t ↦ if t ≤ -1 then g₁ t else if t ≤ 1 then g₂ t else g₃ t
  rcases lt_trichotomy u (-1) with hu1 | rfl | hu1
  · have hev : f =ᶠ[𝓝 u] g₁ := Filter.eventually_of_mem (Iio_mem_nhds hu1) fun t ht ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h
    simpa [f, hu1.le] using (hd₁ u).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt f (g₁' (-1)) (Iic (-1)) (-1) := (hd₁ (-1)).hasDerivWithinAt.congr
      (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h) (by simp [f])
    have hevR : f =ᶠ[𝓝[Ici (-1)] (-1)] g₂ := Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        fun t ⟨ht1, ht2⟩ ↦ by
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp [f, hm]
      · simp [f, not_le.mpr hgt, ht2.le]
    have hR : HasDerivWithinAt f (g₁' (-1)) (Ici (-1)) (-1) := by
      rw [hm']; exact (hd₂ (-1)).hasDerivWithinAt.congr_of_eventuallyEq hevR (by simp [f, hm])
    have hunion : Iic (-1 : ℝ) ∪ Ici (-1) = Set.univ := by ext t; simp
    simpa [f, hunion, hasFDerivWithinAt_univ, hasDerivAt_iff_hasFDerivAt] using
      hL.hasFDerivWithinAt.union hR.hasFDerivWithinAt
  · rcases lt_trichotomy u 1 with hu2 | rfl | hu2
    · have hev : f =ᶠ[𝓝 u] g₂ := Filter.eventually_of_mem (Ioo_mem_nhds hu1 hu2)
          fun t ⟨ht1, ht2⟩ ↦ by simp [f, not_le.mpr ht1, ht2.le]
      simpa [f, not_le.mpr hu1, hu2.le] using (hd₂ u).congr_of_eventuallyEq hev
    · have hevL : f =ᶠ[𝓝[Iic 1] 1] g₂ := Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        fun t ⟨ht1, ht2⟩ ↦ by simp [f, not_le.mpr ht2, Set.mem_Iic.mp ht1]
      have hL : HasDerivWithinAt f (g₂' 1) (Iic 1) 1 :=
        (hd₂ 1).hasDerivWithinAt.congr_of_eventuallyEq hevL (by simp [f])
      have hR : HasDerivWithinAt f (g₂' 1) (Ici 1) 1 := by
        rw [hp']
        refine (hd₃ 1).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [f, hp])
        rcases eq_or_lt_of_le ht with rfl | hgt
        · simp [f, show ¬ (1 : ℝ) ≤ -1 by norm_num, hp]
        · simp [f, not_le.mpr (by linarith : (-1 : ℝ) < t), not_le.mpr hgt]
      have hunion : Iic (1 : ℝ) ∪ Ici 1 = Set.univ := by ext t; simp
      simpa [f, hunion, hasFDerivWithinAt_univ, hasDerivAt_iff_hasFDerivAt,
        show ¬ (1 : ℝ) ≤ -1 by norm_num] using hL.hasFDerivWithinAt.union hR.hasFDerivWithinAt
    · have hev : f =ᶠ[𝓝 u] g₃ := Filter.eventually_of_mem (Ioi_mem_nhds hu2) fun t ht ↦ by
        simp [f, not_le.mpr (by linarith [Set.mem_Ioi.mp ht] : (-1 : ℝ) < t), not_le.mpr ht]
      simpa [f, not_le.mpr hu1, not_le.mpr hu2] using (hd₃ u).congr_of_eventuallyEq hev

private lemma max_one_sub_pow_four (u : ℝ) :
    max 0 (1 - u ^ 4) =
      by classical exact if u ≤ -1 then 0 else if u ≤ 1 then 1 - u ^ 4 else 0 := by
  classical
  split_ifs with h1 h2
  · have : 1 ≤ (-u) ^ 4 := one_le_pow₀ (by linarith)
    exact max_eq_left (by linarith [show (-u) ^ 4 = u ^ 4 by ring])
  · exact max_eq_right (by linarith [pow_four_le_one_of_abs_le (abs_le.mpr ⟨by linarith, h2⟩)])
  · exact max_eq_left (by
      linarith [one_lt_pow_four_of_one_lt_abs (lt_of_lt_of_le (by linarith) (le_abs_self u))])

private lemma bumpPhi_eq_piecewise :
    bumpPhi = fun u : ℝ ↦
      by classical exact if u ≤ -1 then 0 else if u ≤ 1 then (1 - u ^ 4) ^ 3 else 0 := by
  classical
  ext u; rw [bumpPhi_apply, max_one_sub_pow_four]; split_ifs <;> norm_num

private lemma bumpPhiDeriv_eq_piecewise :
    bumpPhiDeriv = fun u : ℝ ↦ by classical exact
      if u ≤ -1 then 0 else if u ≤ 1 then -12 * u ^ 3 * (1 - u ^ 4) ^ 2 else 0 := by
  classical
  ext u; dsimp only [bumpPhiDeriv]; rw [max_one_sub_pow_four]; split_ifs <;> norm_num

private lemma bumpPhiDeriv2_eq_piecewise :
    bumpPhiDeriv2 = fun u : ℝ ↦ by classical exact
      if u ≤ -1 then 0 else if u ≤ 1 then 12 * u ^ 2 * (1 - u ^ 4) * (11 * u ^ 4 - 3) else 0 := by
  classical
  ext u; dsimp only [bumpPhiDeriv2]
  by_cases h1 : u ≤ -1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; split_ifs with h0
    · obtain rfl : u = -1 := le_antisymm h1 (abs_le.mp h0).1; norm_num
    · rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]; by_cases h2 : u ≤ 1
    · simp [h2, abs_le.mpr ⟨by linarith, h2⟩]
    · simp [h2, show ¬ |u| ≤ 1 from fun h ↦ h2 (abs_le.mp h).2]

private lemma bumpAntideriv_eq_piecewise :
    bumpAntideriv = fun u : ℝ ↦ by classical exact
      if u ≤ -1 then -(128 / 195)
      else if u ≤ 1 then u - 3 / 5 * u ^ 5 + 1 / 3 * u ^ 9 - 1 / 13 * u ^ 13
      else 128 / 195 := by
  classical
  ext u; rw [bumpAntideriv_apply]
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left h1]; norm_num
  · rw [min_eq_right h2, max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; norm_num

private lemma hasDerivAt_bumpAntideriv (u : ℝ) : HasDerivAt bumpAntideriv (bumpPhi u) u := by
  classical
  have hP : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ s - 3 / 5 * s ^ 5 + 1 / 3 * s ^ 9 - 1 / 13 * s ^ 13) ((1 - t ^ 4) ^ 3) t :=
    fun t ↦ ((((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 5 t).const_mul (3 / 5))).fun_add
      ((hasDerivAt_pow 9 t).const_mul (1 / 3))).fun_sub
      ((hasDerivAt_pow 13 t).const_mul (1 / 13))).congr_deriv (by ring)
  rw [bumpAntideriv_eq_piecewise, bumpPhi_eq_piecewise]
  exact hasDerivAt_piecewise_Icc (fun t ↦ hasDerivAt_const t _) hP (fun t ↦ hasDerivAt_const t _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private lemma hasDerivAt_bumpPhi (u : ℝ) : HasDerivAt bumpPhi (bumpPhiDeriv u) u := by
  classical
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s ^ 4) ^ 3) (-12 * t ^ 3 * (1 - t ^ 4) ^ 2) t :=
    fun t ↦ (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 4 t)).fun_pow 3).congr_deriv
      (by ring)
  rw [bumpPhi_eq_piecewise, bumpPhiDeriv_eq_piecewise]
  exact hasDerivAt_piecewise_Icc (fun t ↦ hasDerivAt_const t _) hp (fun t ↦ hasDerivAt_const t _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private lemma hasDerivAt_bumpPhiDeriv (u : ℝ) :
    HasDerivAt bumpPhiDeriv (bumpPhiDeriv2 u) u := by
  classical
  have hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -12 * s ^ 3 * (1 - s ^ 4) ^ 2)
      (12 * t ^ 2 * (1 - t ^ 4) * (11 * t ^ 4 - 3)) t := fun t ↦
    (((hasDerivAt_pow 3 t).const_mul (-12 : ℝ)).fun_mul
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 4 t)).fun_pow 2)).congr_deriv
      (by ring)
  rw [bumpPhiDeriv_eq_piecewise, bumpPhiDeriv2_eq_piecewise]
  exact hasDerivAt_piecewise_Icc (fun t ↦ hasDerivAt_const t _) hp (fun t ↦ hasDerivAt_const t _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) u

private lemma continuous_bumpPhiDeriv2 : Continuous bumpPhiDeriv2 := by
  rw [bumpPhiDeriv2_eq_piecewise]
  exact continuous_piecewise_Icc continuous_const (by fun_prop) continuous_const
    (by norm_num) (by norm_num)

private def ceDeriv (t : ℝ) : ℝ := t + (81 / 400 : ℝ) * bumpPhi (t / (9 * 10 ^ 5 : ℝ))
private def ceDeriv2 (t : ℝ) : ℝ :=
  1 + ((81 / 400 : ℝ) / (9 * 10 ^ 5 : ℝ)) * bumpPhiDeriv (t / (9 * 10 ^ 5 : ℝ))
private def ceDeriv3 (t : ℝ) : ℝ :=
  ((81 / 400 : ℝ) / (9 * 10 ^ 5 : ℝ) ^ 2) * bumpPhiDeriv2 (t / (9 * 10 ^ 5 : ℝ))

private lemma hasDerivAt_ceScale (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / (9 * 10 ^ 5 : ℝ)) (9 * 10 ^ 5 : ℝ)⁻¹ t :=
  ((hasDerivAt_id t).div_const _).congr_deriv (one_div _)

private lemma hasDerivAt_ceObj (t : ℝ) : HasDerivAt ceObj (ceDeriv t) t := by
  rw [show ceObj = fun s : ℝ ↦ s ^ 2 / 2 +
      (81 / 400 : ℝ) * (9 * 10 ^ 5 : ℝ) * bumpAntideriv (s / (9 * 10 ^ 5 : ℝ)) from
    funext ceObj_apply]
  exact (((hasDerivAt_pow 2 t).div_const 2).add
    (((hasDerivAt_bumpAntideriv (t / (9 * 10 ^ 5 : ℝ))).comp t
      (hasDerivAt_ceScale t)).const_mul ((81 / 400 : ℝ) * (9 * 10 ^ 5 : ℝ)))).congr_deriv
    (by dsimp only [ceDeriv]; field_simp [show (9 * 10 ^ 5 : ℝ) ≠ 0 by norm_num]; ring)

private lemma hasDerivAt_ceDeriv (t : ℝ) : HasDerivAt ceDeriv (ceDeriv2 t) t :=
  ((hasDerivAt_id t).add (((hasDerivAt_bumpPhi (t / (9 * 10 ^ 5 : ℝ))).comp t
    (hasDerivAt_ceScale t)).const_mul (81 / 400 : ℝ))).congr_deriv
    (by dsimp only [ceDeriv2]; ring)

private lemma hasDerivAt_ceDeriv2 (t : ℝ) : HasDerivAt ceDeriv2 (ceDeriv3 t) t :=
  ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_bumpPhiDeriv (t / (9 * 10 ^ 5 : ℝ))).comp t
    (hasDerivAt_ceScale t)).const_mul ((81 / 400 : ℝ) / (9 * 10 ^ 5 : ℝ)))).congr_deriv
    (by dsimp only [ceDeriv3]; ring)

private lemma grad_ceObj : gradient ceObj = ceDeriv :=
  funext fun t ↦ by rw [gradient_eq_deriv', (hasDerivAt_ceObj t).deriv]

private lemma hess_ceObj :
    TauCeti.hessianOperator ceObj = fun t : ℝ ↦ (ceDeriv2 t) • ContinuousLinearMap.id ℝ ℝ :=
  funext fun t ↦ by
    rw [← TauCeti.fderiv_gradient, grad_ceObj]
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, fderiv_eq_smul_deriv, smul_eq_mul,
        (hasDerivAt_ceDeriv t).deriv, mul_comm]

private lemma contDiff_ceObj : ContDiff ℝ 3 ceObj := by
  have hc3 : Continuous ceDeriv3 :=
    continuous_const.mul (continuous_bumpPhiDeriv2.comp (continuous_id.div_const _))
  have hcd2 : ContDiff ℝ (1 : ℕ) ceDeriv2 := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_ceDeriv2 t).differentiableAt, by
      rwa [show deriv ceDeriv2 = ceDeriv3 from funext fun t ↦ (hasDerivAt_ceDeriv2 t).deriv]⟩
  have hcd1 : ContDiff ℝ (2 : ℕ) ceDeriv := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_ceDeriv t).differentiableAt, fun h ↦ absurd h (by simp), by
      rwa [show deriv ceDeriv = ceDeriv2 from funext fun t ↦ (hasDerivAt_ceDeriv t).deriv]⟩
  exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr
    ⟨fun t ↦ (hasDerivAt_ceObj t).differentiableAt, fun h ↦ absurd h (by simp), by
      rwa [show deriv ceObj = ceDeriv from funext fun t ↦ (hasDerivAt_ceObj t).deriv]⟩

private lemma ceDeriv2_bounds (t : ℝ) : 1 / 2 ≤ ceDeriv2 t ∧ |ceDeriv2 t| ≤ 2 := by
  have hb : |bumpPhiDeriv (t / (9 * 10 ^ 5 : ℝ))| ≤ 12 := by
    dsimp only [bumpPhiDeriv]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow, abs_pow]
    by_cases h : |t / (9 * 10 ^ 5 : ℝ)| ≤ 1
    · have hu4 := pow_four_le_one_of_abs_le h
      have hmax : |max 0 (1 - (t / (9 * 10 ^ 5 : ℝ)) ^ 4)| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
        exact ⟨by norm_num, by linarith [sq_nonneg ((t / (9 * 10 ^ 5 : ℝ)) ^ 2)]⟩
      have hp3 : |t / (9 * 10 ^ 5 : ℝ)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
      have hp2 : |max 0 (1 - (t / (9 * 10 ^ 5 : ℝ)) ^ 4)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) hmax
      nlinarith [pow_nonneg (abs_nonneg (t / (9 * 10 ^ 5 : ℝ))) 3,
        pow_nonneg (abs_nonneg (max 0 (1 - (t / (9 * 10 ^ 5 : ℝ)) ^ 4))) 2]
    · rw [max_eq_left (by linarith [one_lt_pow_four_of_one_lt_abs (lt_of_not_ge h)]), abs_zero]
      norm_num
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb; dsimp only [ceDeriv2]
  exact ⟨by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma abs_bumpPhiDeriv2_le (u : ℝ) : |bumpPhiDeriv2 u| ≤ 27 * |u| := by
  classical
  dsimp only [bumpPhiDeriv2]
  split_ifs with hu
  · have hu4_nn : 0 ≤ u ^ 4 := by positivity
    have hu4_le : u ^ 4 ≤ 1 := pow_four_le_one_of_abs_le hu
    have h1u_nn : 0 ≤ 1 - u ^ 4 := by linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_sq, abs_of_nonneg h1u_nn]
    by_cases h11 : 11 * u ^ 4 ≤ 3
    · have hu_le : |u| ≤ 3 / 4 := by
        by_contra hlt
        have hp4 := pow_lt_pow_left₀ (lt_of_not_ge hlt) (by norm_num) (by norm_num : 4 ≠ 0)
        rw [← abs_pow] at hp4
        linarith [le_abs_self (u ^ 4), abs_of_nonneg hu4_nn,
          show (3 / 4 : ℝ) ^ 4 = 81 / 256 by norm_num]
      have hsq_le : u ^ 2 ≤ (3 / 4 : ℝ) * |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      have hprod : (1 - u ^ 4) * |11 * u ^ 4 - 3| ≤ 3 :=
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 12)) hprod
        (mul_nonneg h1u_nn (abs_nonneg _)) (by positivity)]
    · have hfac : (1 - u ^ 4) * |11 * u ^ 4 - 3| ≤ 16 / 11 := by
        rw [abs_of_nonneg (by linarith [not_le.mp h11])]; nlinarith [sq_nonneg (11 * u ^ 4 - 7)]
      have hsq_le : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith [abs_nonneg u, mul_le_mul
        (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 12)) hfac
        (mul_nonneg h1u_nn (abs_nonneg _)) (by positivity)]
  · rw [abs_zero]; positivity

private lemma abs_bumpPhi_le_one (u : ℝ) : |bumpPhi u| ≤ 1 := by
  rw [bumpPhi_apply, abs_pow, abs_of_nonneg (le_max_left _ _)]
  exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (by linarith [sq_nonneg (u ^ 2)]))

private lemma abs_ceDeriv3_le (t : ℝ) :
    |ceDeriv3 t| ≤ (1 / 10 ^ 16 : ℝ) + (1 / (9 * 10 ^ 16 : ℝ)) * |ceDeriv t| := by
  classical
  by_cases hu : |t / (9 * 10 ^ 5 : ℝ)| ≤ 1
  · have h3 : |ceDeriv3 t| ≤ (27 / (4 * 10 ^ 12 : ℝ)) * |t / (9 * 10 ^ 5 : ℝ)| := by
      dsimp only [ceDeriv3]; rw [abs_mul, abs_of_pos (by norm_num)]
      have h := abs_bumpPhiDeriv2_le (t / (9 * 10 ^ 5 : ℝ))
      nlinarith [show (81 / 400 : ℝ) / (9 * 10 ^ 5 : ℝ) ^ 2 = 1 / (4 * 10 ^ 12) by norm_num]
    have htri : |t| ≤ |ceDeriv t| + (81 / 400 : ℝ) := by
      have ht : t = ceDeriv t - (81 / 400 : ℝ) * bumpPhi (t / (9 * 10 ^ 5 : ℝ)) := by
        dsimp only [ceDeriv]; ring
      nth_rw 1 [ht]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 81 / 400)]
      linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 81 / 400)
        (abs_bumpPhi_le_one (t / (9 * 10 ^ 5 : ℝ)))]
    have h4 : (27 / (4 * 10 ^ 12 : ℝ)) * |t / (9 * 10 ^ 5 : ℝ)| ≤
        (1 / (9 * 10 ^ 16 : ℝ)) * |t| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9 * 10 ^ 5), show
        (27 / (4 * 10 ^ 12 : ℝ)) * (|t| / (9 * 10 ^ 5 : ℝ)) =
        ((27 / (4 * 10 ^ 12 : ℝ)) / (9 * 10 ^ 5 : ℝ)) * |t| by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg t)
    linarith [show (1 / (9 * 10 ^ 16 : ℝ)) * (81 / 400 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) by norm_num]
  · have h0 : ceDeriv3 t = 0 := by
      dsimp only [ceDeriv3, bumpPhiDeriv2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, mul_zero]
    rw [h0, abs_zero]; positivity

private lemma isRelaxedGradLipschitz_ceObj :
    IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ ℝ) 2 (1 / (3 * 10 ^ 8)) ceObj := by
  refine isRelaxedGradLipschitz_of_lipschitz_grad (ContinuousLinearEquiv.refl ℝ ℝ)
    (by norm_num) (by norm_num) (fun t ↦ (hasDerivAt_ceObj t).differentiableAt) fun x y ↦ ?_
  rw [grad_ceObj, norm_dualOfInner_refl, ContinuousLinearEquiv.refl_apply, Real.norm_eq_abs,
    Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_ceDeriv t).differentiableAt) (fun t _ ↦ by
      rw [(hasDerivAt_ceDeriv t).deriv, Real.norm_eq_abs]; exact (ceDeriv2_bounds t).2)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma isRelaxedHessianLipschitz_ceObj :
    IsRelaxedHessianLipschitz (ContinuousLinearEquiv.refl ℝ ℝ)
      (1 / 10 ^ 16) (1 / (9 * 10 ^ 16)) ceObj := by
  have hdiff_g : Differentiable ℝ (gradient ceObj) := by
    rw [grad_ceObj]; exact fun t ↦ (hasDerivAt_ceDeriv t).differentiableAt
  rw [isRelaxedHessianLipschitz_iff]
  refine ⟨by norm_num, by norm_num, fun t ↦ (hasDerivAt_ceObj t).differentiableAt, hdiff_g,
    fun x y ↦ ?_⟩
  set S : ℝ := sSup ((fun u : ℝ ↦ ‖dualOfInner (ContinuousLinearEquiv.refl ℝ ℝ)
    (gradient ceObj u)‖) '' segment ℝ x y)
  have hbdd : BddAbove ((fun u : ℝ ↦ ‖dualOfInner (ContinuousLinearEquiv.refl ℝ ℝ)
      (gradient ceObj u)‖) '' segment ℝ x y) :=
    (((segment_eq_image_lineMap ℝ x y ▸ isCompact_Icc.image
      (AffineMap.lineMap_continuous (R := ℝ))).image
      ((continuous_dualOfInner _).comp hdiff_g.continuous).norm)).bddAbove
  have hmv : |ceDeriv2 x - ceDeriv2 y| ≤
      ((1 / 10 ^ 16 : ℝ) + (1 / (9 * 10 ^ 16 : ℝ)) * S) * |x - y| := by
    simpa only [Real.norm_eq_abs] using (convex_segment x y).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hasDerivAt_ceDeriv2 u).differentiableAt) (fun u hu ↦ by
        rw [(hasDerivAt_ceDeriv2 u).deriv, Real.norm_eq_abs]
        have hgu : |ceDeriv u| ≤ S := le_csSup hbdd
          ⟨u, hu, by simp only [grad_ceObj, norm_dualOfInner_refl, Real.norm_eq_abs]⟩
        exact (abs_ceDeriv3_le u).trans (by gcongr))
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  refine (norm_dualOpCLM_le_iff _ _ (by positivity)).mpr fun v ↦ ?_
  rw [hess_ceObj, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, ← sub_smul,
    norm_dualOfInner_refl, ContinuousLinearEquiv.refl_apply, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hmv (abs_nonneg v)

private lemma isBoundedBelowBy_ceObj :
    IsBoundedBelowBy ceObj (ceObj (-(100 : ℝ)⁻¹ / 2) - 2 * (81 / 400 : ℝ) ^ 2) := by
  let x₀ : ℝ := -(100 : ℝ)⁻¹ / 2
  let h : ℝ → ℝ := fun t ↦ ceObj t - (1 / 4 : ℝ) * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ ceDeriv t - (1 / 2 : ℝ) * t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦
    ((hasDerivAt_ceObj t).sub ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (ceDeriv2 t - 1 / 2) t := fun t ↦
    ((hasDerivAt_ceDeriv t).sub ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hh'_mono : Monotone h' := monotone_of_deriv_nonneg
    (fun t ↦ (hh'_deriv t).differentiableAt) fun t ↦ by
      rw [(hh'_deriv t).deriv]; linarith [(ceDeriv2_bounds t).1]
  have hconv : ∀ t : ℝ,
      ceDeriv x₀ * (t - x₀) + (1 / 4 : ℝ) * (t - x₀) ^ 2 ≤ ceObj t - ceObj x₀ := fun t ↦ by
    have hdiff : h t - h x₀ ≥ h' x₀ * (t - x₀) := by
      rcases lt_trichotomy x₀ t with hlt | rfl | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt
          (fun z _ ↦ (hh_deriv z).continuousAt.continuousWithinAt) (fun z _ ↦ hh_deriv z)
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
        nlinarith [hh'_mono hc.1.le, sub_pos.mpr hlt]
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hgt
          (fun z _ ↦ (hh_deriv z).continuousAt.continuousWithinAt) (fun z _ ↦ hh_deriv z)
        rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope
        nlinarith [hh'_mono hc.2.le, sub_pos.mpr hgt]
    dsimp only [h, h'] at hdiff; linarith [show ceObj t - ceObj x₀ -
      (ceDeriv x₀ * (t - x₀) + (1 / 4 : ℝ) * (t - x₀) ^ 2) = (ceObj t - (1 / 4 : ℝ) * t ^ 2) -
        (ceObj x₀ - (1 / 4 : ℝ) * x₀ ^ 2) - (ceDeriv x₀ - (1 / 2 : ℝ) * x₀) * (t - x₀) by ring]
  have hx₀_deriv_bd : |ceDeriv x₀| ≤ (83 / 400 : ℝ) := by
    have h1 : |ceDeriv x₀| ≤ |x₀| + (81 / 400 : ℝ) * |bumpPhi (x₀ / (9 * 10 ^ 5 : ℝ))| := by
      dsimp only [ceDeriv]; exact (abs_add_le _ _).trans
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 81 / 400)])
    linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 81 / 400)
      (abs_bumpPhi_le_one (x₀ / (9 * 10 ^ 5 : ℝ))),
      show |x₀| = 1 / 200 by dsimp only [x₀]; norm_num]
  intro t
  have hsq2 : (ceDeriv x₀) ^ 2 ≤ 2 * (81 / 400 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx₀_deriv_bd 2
    rw [sq_abs] at this; linarith [show (83 / 400 : ℝ) ^ 2 ≤ 2 * (81 / 400 : ℝ) ^ 2 by norm_num]
  linarith [hconv t, sq_nonneg ((1 / 2 : ℝ) * (t - x₀) + ceDeriv x₀)]

private lemma isUnbiasedBoundedVar_dirac (g : ℝ → ℝ) (hg1 : Continuous (gradient g))
    (hg2 : Continuous (TauCeti.hessianOperator g)) :
    IsUnbiasedBoundedVarGrad (Measure.dirac ()) g (fun _ ↦ g) 0 ∧
      IsUnbiasedBoundedVarHessian (Measure.dirac ()) g (fun _ ↦ g) 0 :=
  ⟨⟨le_rfl, fun _ ↦ hg1, fun _ ↦ aestronglyMeasurable_const,
      fun _ ↦ integrable_const (μ := Measure.dirac ()) _, fun _ ↦ by simp only [integral_dirac],
      fun _ ↦ integrable_const (μ := Measure.dirac ()) _,
      fun _ ↦ by simp only [integral_dirac, sub_self, norm_zero, zero_pow two_ne_zero, le_refl]⟩,
   ⟨le_rfl, fun _ ↦ hg2, fun _ _ ↦ integrable_const (μ := Measure.dirac ()) _,
      fun _ _ ↦ by simp only [integral_dirac],
      fun _ _ ↦ integrable_const (μ := Measure.dirac ()) _,
      fun _ _ ↦ by simp⟩⟩

private lemma ce_two_cycle (α η m₀ : ℝ) (hα : α = 1 / 10 ^ 8) (hη : η = (100 : ℝ)⁻¹)
    (hm₀ : m₀ = -(α / (2 - α)) * (10 ^ 6 - η / 2)) (k : ℕ) (ω : ℕ → Unit) :
    extrapolatedState (fun _ ↦ ceObj) α (fun u ↦ (-η / ‖u‖) • u)
      (fun k (ω' : ℕ → Unit) ↦ ω' k) (-η / 2) (fun _ ↦ m₀) k ω =
      (if Even k then -η / 2 else η / 2, if Even k then m₀ else -m₀) := by
  have hm₀_neg : m₀ < 0 := by rw [hm₀, hα, hη]; norm_num
  have hα_ne : 2 - α ≠ 0 := by rw [hα]; norm_num
  have hg_pos : gradient ceObj (extrapolatedPoint α (-η / 2) (η / 2)) = 10 ^ 6 - η / 2 := by
    rw [show extrapolatedPoint α (-η / 2) (η / 2) = 10 ^ 6 - η / 2 by
      rw [extrapolatedPoint_apply, hα, hη]; norm_num, grad_ceObj, ceDeriv, bumpPhi_apply]
    rw [max_eq_left (by rw [hη]; norm_num)]; ring
  have hg_neg : gradient ceObj (extrapolatedPoint α (η / 2) (-η / 2)) = -(10 ^ 6 - η / 2) := by
    rw [show extrapolatedPoint α (η / 2) (-η / 2) = -(10 ^ 6 - η / 2) by
      rw [extrapolatedPoint_apply, hα, hη]; norm_num, grad_ceObj, ceDeriv, bumpPhi_apply]
    rw [max_eq_left (by rw [hη]; norm_num)]; ring
  induction k with
  | zero => simp [show Even (0 : ℕ) from ⟨0, rfl⟩]
  | succ k ih =>
    rw [extrapolatedState_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      have hlmo_m : ((-η / ‖m₀‖) • m₀) = η := by
        rw [Real.norm_eq_abs, abs_of_neg hm₀_neg, smul_eq_mul]; field_simp [hm₀_neg.ne]
      simp only [hk, hk1, ↓reduceIte, hlmo_m]
      rw [show -η / 2 + η = η / 2 by ring, hg_pos]
      refine Prod.ext rfl ?_; rw [hm₀, smul_eq_mul, smul_eq_mul]; field_simp [hα_ne]; ring
    · have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
      have hlmo_m : ((-η / ‖-m₀‖) • (-m₀)) = -η := by
        rw [Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hm₀_neg), smul_eq_mul]
        field_simp [hm₀_neg.ne]
      simp only [hk, hk1, ↓reduceIte, hlmo_m]
      rw [show η / 2 + -η = -η / 2 by ring, hg_neg]
      refine Prod.ext rfl ?_; rw [hm₀, smul_eq_mul, smul_eq_mul]; field_simp [hα_ne]; ring

private lemma ce_deriv_cycle_bounds (η : ℝ) (hη : η = (100 : ℝ)⁻¹) :
    (0.197 : ℝ) < |gradient ceObj (-η / 2)| ∧ (0.197 : ℝ) < |gradient ceObj (η / 2)| ∧
      |gradient ceObj (-η / 2)| ≤ 0.21 := by
  have hphi_lb : ∀ u : ℝ, |u| ≤ 1 / 10 ^ 6 → (0.999 : ℝ) ≤ bumpPhi u := fun u hu ↦ by
    rw [bumpPhi_apply]
    have hu4 : u ^ 4 ≤ (1 / 10 ^ 6 : ℝ) ^ 4 :=
      (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 4)
    linarith [pow_le_pow_left₀ (by norm_num) (le_max_of_le_right (by linarith) :
      (0.9997 : ℝ) ≤ max 0 (1 - u ^ 4)) 3, show (0.999 : ℝ) ≤ (0.9997 : ℝ) ^ 3 by norm_num]
  rw [grad_ceObj]
  have h1 : (0.197 : ℝ) < ceDeriv (-η / 2) := by
    have hphi := hphi_lb ((-η / 2) / (9 * 10 ^ 5 : ℝ)) (by rw [hη]; norm_num)
    dsimp only [ceDeriv]; rw [hη] at hphi ⊢; linarith
  have h2 : (0.197 : ℝ) < ceDeriv (η / 2) := by
    have hphi := hphi_lb ((η / 2) / (9 * 10 ^ 5 : ℝ)) (by rw [hη]; norm_num)
    dsimp only [ceDeriv]; rw [hη] at hphi ⊢; linarith
  have h3 : |ceDeriv (-η / 2)| ≤ 0.21 := by
    dsimp only [ceDeriv]; rw [hη]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 81 / 400)]
    linarith [abs_bumpPhi_le_one (-((100 : ℝ)⁻¹) / 2 / (9 * 10 ^ 5 : ℝ)),
      show |-((100 : ℝ)⁻¹) / 2| = 1 / 200 by norm_num]
  exact ⟨h1.trans_le (le_abs_self _), h2.trans_le (le_abs_self _), h3⟩

/-- Explicit `C³` 2-cycle counterexample refuting the bound obtained by omitting `hat_eta` inside
`(M₀ + 2 / 3 * M₁ * L₀ * exp(L₁ * hat_eta))` for extrapolated LMO momentum: satisfies all
smoothness, bounded-below, zero-variance, and norm-comparison hypotheses with `K = 100 ^ 7 - 1`,
entering an exact `±η / 2` cycle where `LHS > 0.197` while `RHS < 0.03`. -/
theorem extrapolated_literal_counterexample :
    let e := ContinuousLinearEquiv.refl ℝ ℝ
    let μD : Measure Unit := Measure.dirac ()
    let f_ξ : Unit → ℝ → ℝ := fun _ ↦ ceObj
    let f := ceObj
    let K : ℕ := 100 ^ 7 - 1
    let L₀ : ℝ := 2
    let L₁ : ℝ := 1 / (3 * 10 ^ 8)
    let M₀ : ℝ := 1 / 10 ^ 16
    let M₁ : ℝ := 1 / (9 * 10 ^ 16)
    let hat_eta := min (1 / (3 * L₁)) (1 / (3 * Real.sqrt M₁))
    let α := 1 / ((K : ℝ) + 1) ^ ((4 : ℝ) / 7)
    let η := hat_eta / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7)
    let f_inf := ceObj (-η / 2) - 2 * (81 / 400 : ℝ) ^ 2
    let lmo : ℝ → ℝ := fun u ↦ (-η / ‖u‖) • u
    let x₀ : ℝ := -η / 2
    let m₀ : ℝ := -(α / (2 - α)) * (10 ^ 6 - η / 2)
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Unit)))
      (P : Measure (ℕ → Unit)),
      IsProbabilityMeasure P ∧ ContDiff ℝ 3 f ∧
      IsUnbiasedBoundedVarGrad μD f f_ξ 0 ∧ IsUnbiasedBoundedVarHessian μD f f_ξ 0 ∧
      IsBoundedBelowBy f f_inf ∧ IsRelaxedGradLipschitz e L₀ L₁ f ∧
      IsRelaxedHessianLipschitz e M₀ M₁ f ∧ IsNormComparison e 1 1 1 1 ∧
      IsIndependentSampleSeq ℱ P μD (fun k (ω : ℕ → Unit) ↦ ω k) ∧
      IsMeasurableLmo e η lmo ∧
      (∀ (k : ℕ) (ω : ℕ → Unit),
        extrapolatedIterates f_ξ α lmo (fun k (ω' : ℕ → Unit) ↦ ω' k) x₀ (fun _ ↦ m₀) k ω =
          if Even k then -η / 2 else η / 2) ∧
      2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
        hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
        4 * (‖dualOfInner e (m₀ - gradient f x₀)‖ + 1 * (0 : ℝ)) /
          ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
        2 * (M₀ + 2 / 3 * M₁ * L₀ * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
          ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) <
        minExpectedGradNorm P e f
          (extrapolatedIterates f_ξ α lmo (fun k (ω : ℕ → Unit) ↦ ω k) x₀ (fun _ ↦ m₀)) K := by
  intro e μD f_ξ f K L₀ L₁ M₀ M₁ hat_eta α η f_inf lmo x₀ m₀
  have hK1 : (K : ℝ) + 1 = (100 : ℝ) ^ 7 := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow 7 100 (by norm_num))
  have hpow : ∀ q : ℝ, ((K : ℝ) + 1) ^ q = (100 : ℝ) ^ (7 * q) := fun q ↦ by
    rw [hK1, show (100 : ℝ) ^ 7 = (100 : ℝ) ^ (7 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  have hN27 : ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) = 10 ^ 4 := by rw [hpow]; norm_num
  have hN47 : ((K : ℝ) + 1) ^ ((4 : ℝ) / 7) = 10 ^ 8 := by rw [hpow]; norm_num
  have hN57 : ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) = 10 ^ 10 := by rw [hpow]; norm_num
  have hsM₁ : Real.sqrt M₁ = 1 / (3 * 10 ^ 8 : ℝ) := by
    rw [show M₁ = (1 / (3 * 10 ^ 8 : ℝ)) ^ 2 by dsimp [M₁]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hhat_eq : hat_eta = 10 ^ 8 := by
    dsimp [hat_eta]; rw [hsM₁, show (1 / (3 * L₁)) = 10 ^ 8 by dsimp [L₁]; norm_num]; norm_num
  have hα_eq : α = 1 / 10 ^ 8 := by dsimp [α]; rw [hN47]
  have hη_eq : η = (100 : ℝ)⁻¹ := by dsimp [η]; rw [hhat_eq, hN57]; norm_num
  obtain ⟨ℱ, P, hP, hξ⟩ := exists_independentSampleSeq μD
  have hlmo : IsMeasurableLmo e η lmo := by
    dsimp [lmo]; rw [hη_eq]; exact isMeasurableLmo_l2 (by norm_num)
  have hgrad_cont : Continuous (gradient ceObj) :=
    grad_ceObj ▸ continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ceDeriv t).continuousAt
  have hhess_cont : Continuous (TauCeti.hessianOperator ceObj) :=
    hess_ceObj ▸ (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_ceDeriv2 t).continuousAt).smul continuous_const
  obtain ⟨hgrad_var, hhess_var⟩ := isUnbiasedBoundedVar_dirac ceObj hgrad_cont hhess_cont
  have hiter : ∀ (k : ℕ) (ω : ℕ → Unit),
      extrapolatedIterates f_ξ α lmo (fun k (ω' : ℕ → Unit) ↦ ω' k) x₀ (fun _ ↦ m₀) k ω =
        if Even k then -η / 2 else η / 2 := fun k ω ↦ by
    rw [extrapolatedIterates_apply, ce_two_cycle α η m₀ hα_eq hη_eq rfl k ω]
  obtain ⟨hgm, hgp, hg0_abs⟩ := ce_deriv_cycle_bounds η hη_eq
  have hlhs : (0.197 : ℝ) < minExpectedGradNorm P e f
      (extrapolatedIterates f_ξ α lmo (fun k (ω' : ℕ → Unit) ↦ ω' k) x₀ (fun _ ↦ m₀)) K := by
    rw [minExpectedGradNorm_apply, Finset.lt_inf'_iff]; intro k _
    have hconst : ∀ ω, ‖dualOfInner e (gradient f (extrapolatedIterates f_ξ α lmo
        (fun k (ω' : ℕ → Unit) ↦ ω' k) x₀ (fun _ ↦ m₀) k ω))‖ =
        if Even k then |gradient ceObj (-η / 2)| else |gradient ceObj (η / 2)| := fun ω ↦ by
      rw [hiter k ω, norm_dualOfInner_refl, Real.norm_eq_abs]; split_ifs <;> rfl
    simp_rw [hconst, integral_const, probReal_univ, one_smul]; split_ifs <;> assumption
  have hrhs : 2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
      4 * (‖dualOfInner e (m₀ - gradient f x₀)‖ + 1 * (0 : ℝ)) /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
      2 * (M₀ + 2 / 3 * M₁ * L₀ * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) < (0.197 : ℝ) := by
    have hexp : Real.exp (L₁ * 10 ^ 8) < (1.4 : ℝ) := by
      rw [show L₁ * 10 ^ 8 = 1 / 3 by dsimp [L₁]; norm_num]; exact exp_one_third_lt
    have ht1 : 2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) < 1 / 10 ^ 10 := by
      rw [show f x₀ - f_inf = 2 * (81 / 400 : ℝ) ^ 2 by dsimp [f, x₀, f_inf]; ring,
        hhat_eq, hN27]; norm_num
    have ht2 : hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) < 0.03 := by
      rw [hhat_eq, hN57]; dsimp [L₀]; linarith
    have hm₀_abs : |m₀| ≤ 0.02 := by dsimp [m₀]; rw [hα_eq, hη_eq]; norm_num
    have ht3 : 4 * (‖dualOfInner e (m₀ - gradient f x₀)‖ + 1 * (0 : ℝ)) /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) < 0.001 := by
      rw [mul_zero, add_zero, norm_dualOfInner_refl, Real.norm_eq_abs, hN27]; dsimp only [f, x₀]
      linarith [(abs_sub m₀ (gradient ceObj (-η / 2))).trans (add_le_add hm₀_abs hg0_abs)]
    have ht4 : 2 * (M₀ + 2 / 3 * M₁ * L₀ * Real.exp (L₁ * hat_eta)) * hat_eta ^ 2 /
        ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) < 0.001 := by
      rw [hhat_eq, hN27]; dsimp [M₀, M₁, L₀]; linarith
    linarith
  exact ⟨ℱ, P, hP, contDiff_ceObj, hgrad_var, hhess_var,
    by simpa only [f, f_inf, hη_eq] using isBoundedBelowBy_ceObj,
    isRelaxedGradLipschitz_ceObj, isRelaxedHessianLipschitz_ceObj, isNormComparison_refl,
    hξ, hlmo, hiter, hrhs.trans hlhs⟩

end Counterexample

/-! ### Section 5: Instantiation on the Nonconvex Welsch-Logistic Regression Witness -/

section Witness

/-- Concrete intended-domain witness instantiating `extrapolated_convergence` on
`exists_logisticWelsch_witness` on `EuclideanSpace ℝ (Fin 2)` for both `ℓ₂` and `ℓ_∞` norms. -/
theorem extrapolated_logisticWelsch_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)),
      IsProbabilityMeasure P ∧
      IsIndependentSampleSeq ℱ P fairBoolMeasure (fun k ω ↦ ω k) ∧
      ∀ (x₀ m₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
        let hat_eta : ℝ := 1 / 3
        let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((4 : ℝ) / 7)
        let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7)
        let lmo₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun u ↦ (-η / ‖u‖) • u
        let lmoInf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))
        minExpectedGradNorm P (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
            (logisticWelschObj 1)
            (extrapolatedIterates (logisticWelschSample 1) α lmo₂ (fun k ω ↦ ω k) x₀
              (fun _ ↦ m₀)) K ≤
          2 * (logisticWelschObj 1 x₀ - 0) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
          hat_eta * 5 * Real.exp (1 * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
          4 * (‖dualOfInner (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
            (m₀ - gradient (logisticWelschObj 1) x₀)‖ + 1 * 1) /
            ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
          2 * (25 + 2 / 3 * 1 * 5 * hat_eta * Real.exp (1 * hat_eta)) * hat_eta ^ 2 /
            ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) ∧
        minExpectedGradNorm P (PiLp.idCLE ℝ (Fin 2) 2 ⊤)
            (logisticWelschObj 1)
            (extrapolatedIterates (logisticWelschSample 1) α lmoInf (fun k ω ↦ ω k) x₀
              (fun _ ↦ m₀)) K ≤
          2 * (logisticWelschObj 1 x₀ - 0) / (hat_eta * ((K : ℝ) + 1) ^ ((2 : ℝ) / 7)) +
          hat_eta * 10 * Real.exp (1 * hat_eta) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) +
          4 * (‖dualOfInner (PiLp.idCLE ℝ (Fin 2) 2 ⊤)
            (m₀ - gradient (logisticWelschObj 1) x₀)‖ + Real.sqrt 2 * 1) /
            ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) +
          2 * (100 + 2 / 3 * 1 * 10 * hat_eta * Real.exp (1 * hat_eta)) * hat_eta ^ 2 /
            ((K : ℝ) + 1) ^ ((2 : ℝ) / 7) := by
  rcases exists_logisticWelsch_witness with ⟨_, _, _, hbdd, hgrad_var, _, _, _, hnc2, hncInf,
    hgl2, hhl2, _, hglInf, hhlInf, _⟩
  obtain ⟨ℱ, P, hP, hξ⟩ := exists_independentSampleSeq fairBoolMeasure
  refine ⟨ℱ, P, hP, hξ, fun x₀ m₀ K ↦ ?_⟩
  have hhat : min (1 / (3 * (1 : ℝ))) (1 / (3 * Real.sqrt 1)) = 1 / 3 := by norm_num
  have hη_nn : 0 ≤ (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7) := by positivity
  let η : ℝ := (1 / 3 : ℝ) / ((K : ℝ) + 1) ^ ((5 : ℝ) / 7)
  have h2 := extrapolated_convergence (lmo := fun u : EuclideanSpace ℝ (Fin 2) ↦ (-η / ‖u‖) • u)
    hgrad_var hbdd hgl2 zero_lt_one hhl2 zero_lt_one hnc2 hξ x₀ (fun _ ↦ m₀) measurable_const
    (integrable_const _) K
  have hInf := extrapolated_convergence (lmo := fun u : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i)))
    hgrad_var hbdd hglInf zero_lt_one hhlInf zero_lt_one hncInf hξ x₀ (fun _ ↦ m₀) measurable_const
    (integrable_const _) K
  dsimp only at h2 hInf; rw [hhat, integral_const, probReal_univ, one_smul] at h2 hInf
  exact ⟨h2 (isMeasurableLmo_l2 hη_nn), hInf (isMeasurableLmo_linfty_fin2 hη_nn)⟩

end Witness

end Papers.arxiv_2512_13227
end
