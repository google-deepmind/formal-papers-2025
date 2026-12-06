module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2502_19748.BanachLipschitz
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Forward-Euler Age-Time Discretization, Piecewise-Linear Embedding, and Uniform Ball Retention

Section 3.2 (Eqs. (3.3)–(3.11)) and Appendix A.4 (Lemma A.4) of Luis Suarez, Maria K. Cameron,
William F. Fagan, and Doron Levy, *A predator-prey model with age-structured role reversal*
(`arXiv:2502.19748v2`), formalized under standard Lean axioms: mesh trapezoidal sums, the
Forward-Euler scheme, the compiled Section 3.2 lagged recurrence counterexample
`compiled_discreteY_lag_counterexample`, piecewise-linear `PreyPredatorSpace` embeddings, and
uniform ball-retention theorems `lemma_mintime` and `lemma_mintime_nonneg_init`.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Topology

/-! ## Section 3.2: Composite Trapezoidal Sums -/

/-- Composite trapezoidal sum with step `h` across nodal indices `[a_idx, b_idx]`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteTrap (h : ℝ) (a_idx b_idx : ℕ) (U : ℕ → ℝ) : ℝ :=
  if a_idx < b_idx then h * ((U a_idx + U b_idx) / 2 + ∑ k ∈ Finset.Ico (a_idx + 1) b_idx, U k)
  else 0
/-- Function-level unfolding of `discreteTrap`. -/
theorem discreteTrap_def : discreteTrap = fun (h : ℝ) (a_idx b_idx : ℕ) (U : ℕ → ℝ) ↦
    if a_idx < b_idx then h * ((U a_idx + U b_idx) / 2 + ∑ k ∈ Finset.Ico (a_idx + 1) b_idx, U k)
    else 0 := by rfl
/-- Explicit formula for `discreteTrap`. -/
@[simp] theorem discreteTrap_apply (h : ℝ) (a_idx b_idx : ℕ) (U : ℕ → ℝ) :
    discreteTrap h a_idx b_idx U = if a_idx < b_idx then
      h * ((U a_idx + U b_idx) / 2 + ∑ k ∈ Finset.Ico (a_idx + 1) b_idx, U k) else 0 := by rfl
/-- Evaluation of `discreteTrap` when `a_idx < b_idx`. -/
theorem discreteTrap_of_lt (h : ℝ) {a_idx b_idx : ℕ} (hab : a_idx < b_idx) (U : ℕ → ℝ) :
    discreteTrap h a_idx b_idx U =
      h * ((U a_idx + U b_idx) / 2 + ∑ k ∈ Finset.Ico (a_idx + 1) b_idx, U k) := by
  rw [discreteTrap_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hab hc]
/-- `discreteTrap` vanishes when `b_idx ≤ a_idx`. -/
theorem discreteTrap_of_ge (h : ℝ) {a_idx b_idx : ℕ} (hab : b_idx ≤ a_idx) (U : ℕ → ℝ) :
    discreteTrap h a_idx b_idx U = 0 := by
  rw [discreteTrap_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt_of_ge hab)]
/-- Panel-by-panel representation of `discreteTrap` over `Finset.Ico a_idx b_idx`. -/
theorem discreteTrap_eq_sum_Ico (h : ℝ) (a_idx b_idx : ℕ) (U : ℕ → ℝ) :
    discreteTrap h a_idx b_idx U = ∑ j ∈ Finset.Ico a_idx b_idx, h * ((U j + U (j + 1)) / 2) := by
  induction b_idx with
  | zero => simp
  | succ m ih =>
    rcases lt_trichotomy a_idx m with ham | rfl | hma
    · rw [discreteTrap_of_lt h (Nat.lt_succ_of_lt ham) U, Finset.sum_Ico_succ_top ham.le, ← ih,
        discreteTrap_of_lt h ham U, Finset.sum_Ico_succ_top (Nat.succ_le_of_lt ham)]; ring
    · simp
    · rw [discreteTrap_of_ge h (Nat.succ_le_of_lt hma) U,
        Finset.Ico_eq_empty_of_le (Nat.succ_le_of_lt hma), Finset.sum_empty]
/-- Bridge from `discreteTrap` on `[N₁, N₂]` to `intervalIntegral.compositeTrapezoidal`. -/
theorem discreteTrap_eq_compositeTrapezoidal (h : ℝ) {N₁ N₂ : ℕ} (hN : N₁ < N₂) (f : ℝ → ℝ) :
    discreteTrap h N₁ N₂ (fun k ↦ f ((k : ℝ) * h)) =
      intervalIntegral.compositeTrapezoidal f ((N₁ : ℝ) * h) ((N₂ : ℝ) * h) (N₂ - N₁) := by
  have hn : N₂ - N₁ ≠ 0 := (Nat.sub_pos_of_lt hN).ne'
  have hc : ((N₂ - N₁ : ℕ) : ℝ) = (N₂ : ℝ) - (N₁ : ℝ) := Nat.cast_sub hN.le
  have hs : intervalIntegral.trapezoidalStep ((N₁ : ℝ) * h) ((N₂ : ℝ) * h) (N₂ - N₁) = h := by
    rw [intervalIntegral.trapezoidalStep_def, hc, show (N₂ : ℝ) * h - (N₁ : ℝ) * h =
      ((N₂ : ℝ) - (N₁ : ℝ)) * h by ring, mul_div_cancel_left₀ h (hc ▸ Nat.cast_ne_zero.mpr hn)]
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f _ _ hn, hs,
    discreteTrap_of_lt h hN]; congr 2
  refine Finset.sum_bij (fun k _ ↦ k - N₁)
    (fun _ _ ↦ Finset.mem_Ico.mpr ⟨by grind, by grind⟩) (fun _ _ _ _ _ ↦ by grind)
    (fun j _ ↦ ⟨N₁ + j, Finset.mem_Ico.mpr ⟨by grind, by grind⟩, by omega⟩) fun k _ ↦ by
      rw [intervalIntegral.trapezoidalNode_def, hs]; congr 1; rw [Nat.cast_sub (by grind)]; ring
/-- Bridge from `discreteTrap` on `[0, N]` to `intervalIntegral.compositeTrapezoidal`. -/
theorem discreteTrap_zero_eq_compositeTrapezoidal (h : ℝ) {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) :
    discreteTrap h 0 N (fun k ↦ f ((k : ℝ) * h)) =
      intervalIntegral.compositeTrapezoidal f 0 ((N : ℝ) * h) N := by
  simpa using discreteTrap_eq_compositeTrapezoidal h hN f
/-- Nodal congruence for `discreteTrap` on `Finset.Icc a_idx b_idx`. -/
theorem discreteTrap_congr (h : ℝ) {a_idx b_idx : ℕ} {U V : ℕ → ℝ}
    (hUV : ∀ k ∈ Finset.Icc a_idx b_idx, U k = V k) :
    discreteTrap h a_idx b_idx U = discreteTrap h a_idx b_idx V := by
  rw [discreteTrap_eq_sum_Ico, discreteTrap_eq_sum_Ico]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hja, hjb⟩
  rw [hUV j (Finset.mem_Icc.mpr ⟨hja, hjb.le⟩), hUV _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
/-- Additivity of `discreteTrap` in the nodal profile. -/
theorem discreteTrap_add (h : ℝ) (a_idx b_idx : ℕ) (U V : ℕ → ℝ) :
    discreteTrap h a_idx b_idx (fun k ↦ U k + V k) =
      discreteTrap h a_idx b_idx U + discreteTrap h a_idx b_idx V := by
  simp only [discreteTrap_eq_sum_Ico, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Subtraction linearity of `discreteTrap`. -/
theorem discreteTrap_sub (h : ℝ) (a_idx b_idx : ℕ) (U V : ℕ → ℝ) :
    discreteTrap h a_idx b_idx (fun k ↦ U k - V k) =
      discreteTrap h a_idx b_idx U - discreteTrap h a_idx b_idx V := by
  simp only [discreteTrap_eq_sum_Ico, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Scalar homogeneity of `discreteTrap`. -/
theorem discreteTrap_const_mul (c h : ℝ) (a_idx b_idx : ℕ) (U : ℕ → ℝ) :
    discreteTrap h a_idx b_idx (fun k ↦ c * U k) = c * discreteTrap h a_idx b_idx U := by
  simp only [discreteTrap_eq_sum_Ico, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonnegativity of `discreteTrap` for nonnegative mesh step and nodal values. -/
theorem discreteTrap_nonneg {h : ℝ} (hh : 0 ≤ h) {a_idx b_idx : ℕ} {U : ℕ → ℝ}
    (hU : ∀ k ∈ Finset.Icc a_idx b_idx, 0 ≤ U k) : 0 ≤ discreteTrap h a_idx b_idx U := by
  rw [discreteTrap_eq_sum_Ico]; refine Finset.sum_nonneg fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hja, hjb⟩
  have := hU j (Finset.mem_Icc.mpr ⟨hja, hjb.le⟩)
  have := hU (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); positivity
/-- Monotonicity of `discreteTrap` for nonnegative mesh step `h`. -/
theorem discreteTrap_mono {h : ℝ} (hh : 0 ≤ h) {a_idx b_idx : ℕ} {U V : ℕ → ℝ}
    (hUV : ∀ k ∈ Finset.Icc a_idx b_idx, U k ≤ V k) :
    discreteTrap h a_idx b_idx U ≤ discreteTrap h a_idx b_idx V := by
  rw [← sub_nonneg, ← discreteTrap_sub]
  exact discreteTrap_nonneg hh fun k hk ↦ sub_nonneg.mpr (hUV k hk)
/-- Triangle inequality for `discreteTrap` with nonnegative mesh step `h`. -/
theorem abs_discreteTrap_le {h : ℝ} (hh : 0 ≤ h) (a_idx b_idx : ℕ) (U : ℕ → ℝ) :
    |discreteTrap h a_idx b_idx U| ≤ discreteTrap h a_idx b_idx (fun k ↦ |U k|) := by
  rw [discreteTrap_eq_sum_Ico, discreteTrap_eq_sum_Ico]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg hh, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)) hh
/-- Index-interval additivity of `discreteTrap` across adjacent nodal ranges. -/
theorem discreteTrap_add_adjacent (h : ℝ) {a_idx m b_idx : ℕ} (ham : a_idx ≤ m) (hmb : m ≤ b_idx)
    (U : ℕ → ℝ) :
    discreteTrap h a_idx m U + discreteTrap h m b_idx U = discreteTrap h a_idx b_idx U := by
  simpa only [discreteTrap_eq_sum_Ico] using Finset.sum_Ico_consecutive _ ham hmb
/-- Discrete trapezoidal approximation `Y₁` of juvenile predators on `[0, N₁]`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteY1 (h : ℝ) (N₁ : ℕ) (U : ℕ → ℝ) : ℝ := discreteTrap h 0 N₁ U
/-- Function-level unfolding of `discreteY1`. -/
theorem discreteY1_def : discreteY1 = fun h N₁ U ↦ discreteTrap h 0 N₁ U := by rfl
/-- Explicit formula for `discreteY1`. -/
@[simp] theorem discreteY1_apply (h : ℝ) (N₁ : ℕ) (U : ℕ → ℝ) :
    discreteY1 h N₁ U = discreteTrap h 0 N₁ U := by rfl
/-- Discrete trapezoidal approximation `Y₂` of adult predators on `[N₁, N₂]`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteY2 (h : ℝ) (N₁ N₂ : ℕ) (U : ℕ → ℝ) : ℝ := discreteTrap h N₁ N₂ U
/-- Function-level unfolding of `discreteY2`. -/
theorem discreteY2_def : discreteY2 = fun h N₁ N₂ U ↦ discreteTrap h N₁ N₂ U := by rfl
/-- Explicit formula for `discreteY2`. -/
@[simp] theorem discreteY2_apply (h : ℝ) (N₁ N₂ : ℕ) (U : ℕ → ℝ) :
    discreteY2 h N₁ N₂ U = discreteTrap h N₁ N₂ U := by rfl
/-- Discrete trapezoidal renewal boundary sum approximating newborn predators at age zero. -/
@[nolint defsWithUnderscore]
noncomputable def discreteBirth (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (h : ℝ) (N₂ : ℕ)
    (X : ℝ) (U : ℕ → ℝ) : ℝ :=
  discreteTrap h 0 N₂ (fun j ↦ birthRate k ζ ν τ_star B_tilde X ((j : ℝ) * h) * U j)
/-- Function-level unfolding of `discreteBirth`. -/
theorem discreteBirth_def (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) :
    discreteBirth k ζ ν τ_star B_tilde = fun h N₂ X U ↦
      discreteTrap h 0 N₂ (fun j ↦ birthRate k ζ ν τ_star B_tilde X ((j : ℝ) * h) * U j) := by rfl
/-- Explicit formula for `discreteBirth`. -/
@[simp] theorem discreteBirth_apply (k ζ ν τ_star : ℝ) (B_tilde : ℝ → ℝ) (h : ℝ) (N₂ : ℕ)
    (X : ℝ) (U : ℕ → ℝ) : discreteBirth k ζ ν τ_star B_tilde h N₂ X U =
      discreteTrap h 0 N₂ (fun j ↦ birthRate k ζ ν τ_star B_tilde X ((j : ℝ) * h) * U j) := by rfl
/-- Composite trapezoidal `L¹` seminorm of a nodal age profile `U` on `[0, N₂]`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteAbsNorm (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) : ℝ :=
  discreteTrap h 0 N₂ (fun j ↦ |U j|)
/-- Function-level unfolding of `discreteAbsNorm`. -/
theorem discreteAbsNorm_def :
    discreteAbsNorm = fun h N₂ U ↦ discreteTrap h 0 N₂ (fun j ↦ |U j|) := by rfl
/-- Explicit formula for `discreteAbsNorm`. -/
@[simp] theorem discreteAbsNorm_apply (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) :
    discreteAbsNorm h N₂ U = discreteTrap h 0 N₂ (fun j ↦ |U j|) := by rfl
/-- Nonnegativity of `discreteAbsNorm` for nonnegative step size `h`. -/
theorem discreteAbsNorm_nonneg {h : ℝ} (hh : 0 ≤ h) (N₂ : ℕ) (U : ℕ → ℝ) :
    0 ≤ discreteAbsNorm h N₂ U := discreteTrap_nonneg hh fun k _ ↦ abs_nonneg (U k)
/-- For a nonnegative nodal profile on `[0, N₂]`, `discreteAbsNorm` agrees with `discreteTrap`. -/
theorem discreteAbsNorm_eq_discreteTrap_of_nonneg (h : ℝ) {N₂ : ℕ} {U : ℕ → ℝ}
    (hU : ∀ j ≤ N₂, 0 ≤ U j) : discreteAbsNorm h N₂ U = discreteTrap h 0 N₂ U :=
  discreteTrap_congr h fun j hj ↦ abs_of_nonneg (hU j (Finset.mem_Icc.mp hj).2)
/-- Combined discrete product norm `|X| + discreteAbsNorm h N₂ U`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteTotalNorm (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) : ℝ :=
  |X| + discreteAbsNorm h N₂ U
/-- Function-level unfolding of `discreteTotalNorm`. -/
theorem discreteTotalNorm_def :
    discreteTotalNorm = fun h N₂ X U ↦ |X| + discreteAbsNorm h N₂ U := by rfl
/-- Explicit formula for `discreteTotalNorm`. -/
@[simp] theorem discreteTotalNorm_apply (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    discreteTotalNorm h N₂ X U = |X| + discreteAbsNorm h N₂ U := by rfl

/-! ## Section 3.2: Forward-Euler Scheme (Eqs. (3.3)–(3.11)) -/

/-- One Forward-Euler step for the prey population `X`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerPreyStep (r a s b h : ℝ) (N₁ N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) : ℝ :=
  X * (1 + h * (r - a * X + s * discreteY1 h N₁ U - b * discreteY2 h N₁ N₂ U))
/-- Function-level unfolding of `eulerPreyStep`. -/
theorem eulerPreyStep_def (r a s b : ℝ) : eulerPreyStep r a s b = fun h N₁ N₂ X U ↦
    X * (1 + h * (r - a * X + s * discreteY1 h N₁ U - b * discreteY2 h N₁ N₂ U)) := by rfl
/-- Explicit formula for `eulerPreyStep`. -/
@[simp] theorem eulerPreyStep_apply (r a s b h : ℝ) (N₁ N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    eulerPreyStep r a s b h N₁ N₂ X U =
      X * (1 + h * (r - a * X + s * discreteY1 h N₁ U - b * discreteY2 h N₁ N₂ U)) := by rfl

section PredatorStep
variable (k g ζ μ_M ρ ν τ_star : ℝ) (B_tilde μ_B : ℝ → ℝ)
/-- One Forward-Euler characteristic step with trapezoidal renewal for the predator profile. -/
@[nolint defsWithUnderscore]
noncomputable def eulerPredatorStep (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => discreteBirth k ζ ν τ_star B_tilde h N₂ X U
  | j + 1 =>
      if j + 1 ≤ N₂ then U j * (1 - h * deathRate g μ_M ρ ν τ_star μ_B X ((j : ℝ) * h)) else 0
/-- Function-level unfolding of `eulerPredatorStep`. -/
theorem eulerPredatorStep_def :
    eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B = fun h N₂ X U j ↦ match j with
      | 0 => discreteBirth k ζ ν τ_star B_tilde h N₂ X U
      | j + 1 => if j + 1 ≤ N₂ then U j * (1 - h * deathRate g μ_M ρ ν τ_star μ_B X ((j : ℝ) * h))
          else 0 := by ext h N₂ X U j; cases j <;> rfl
/-- Newborn predator node (`j = 0`) after one Forward-Euler step. -/
@[simp] theorem eulerPredatorStep_zero (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ X U 0 =
      discreteBirth k ζ ν τ_star B_tilde h N₂ X U := by rfl
/-- Positive-age predator node (`j + 1`) after one Forward-Euler step. -/
@[simp] theorem eulerPredatorStep_succ (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) (j : ℕ) :
    eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ X U (j + 1) =
      if j + 1 ≤ N₂ then U j * (1 - h * deathRate g μ_M ρ ν τ_star μ_B X ((j : ℝ) * h)) else 0 :=
  by rfl
/-- Positive-age predator node formula inside the active mesh `j + 1 ≤ N₂`. -/
theorem eulerPredatorStep_succ_of_le (h : ℝ) {N₂ j : ℕ} (hj : j + 1 ≤ N₂) (X : ℝ) (U : ℕ → ℝ) :
    eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ X U (j + 1) =
      U j * (1 - h * deathRate g μ_M ρ ν τ_star μ_B X ((j : ℝ) * h)) := by
  rw [eulerPredatorStep_succ, ite_eq_left_iff.mpr fun hc ↦ absurd hj hc]
end PredatorStep

/-- Initial nodal predator profile sampled on `[0, N₂]` with step `h`. -/
@[nolint defsWithUnderscore]
def eulerInitPredator (h : ℝ) (N₂ : ℕ) (u₀ : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ N₂ then u₀ ((j : ℝ) * h) else 0
/-- Function-level unfolding of `eulerInitPredator`. -/
theorem eulerInitPredator_def :
    eulerInitPredator = fun h N₂ u₀ j ↦ if j ≤ N₂ then u₀ ((j : ℝ) * h) else 0 := by rfl
/-- Explicit formula for `eulerInitPredator`. -/
@[simp] theorem eulerInitPredator_apply (h : ℝ) (N₂ : ℕ) (u₀ : ℝ → ℝ) (j : ℕ) :
    eulerInitPredator h N₂ u₀ j = if j ≤ N₂ then u₀ ((j : ℝ) * h) else 0 := by rfl
/-- Nodal evaluation of `eulerInitPredator` for `j ≤ N₂`. -/
theorem eulerInitPredator_of_le (h : ℝ) {N₂ j : ℕ} (hj : j ≤ N₂) (u₀ : ℝ → ℝ) :
    eulerInitPredator h N₂ u₀ j = u₀ ((j : ℝ) * h) := by
  rw [eulerInitPredator_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hj hc]

section Trajectory
variable (r a s b k g ζ μ_M ρ ν τ_star : ℝ) (B_tilde μ_B : ℝ → ℝ) (h : ℝ) (N₁ N₂ : ℕ)
  (x₀ : ℝ) (u₀ : ℝ → ℝ)
/-- Full Forward-Euler discrete trajectory `n ↦ (X[n], U[n, ·])`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerTrajectory : ℕ → ℝ × (ℕ → ℝ)
  | 0 => (x₀, eulerInitPredator h N₂ u₀)
  | n + 1 =>
      let prev := eulerTrajectory n
      (eulerPreyStep r a s b h N₁ N₂ prev.1 prev.2,
       eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ prev.1 prev.2)
/-- Initial state `(x₀, eulerInitPredator h N₂ u₀)` of `eulerTrajectory`. -/
@[simp] theorem eulerTrajectory_zero :
    eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0 =
      (x₀, eulerInitPredator h N₂ u₀) := by rfl
/-- One-step recursion of `eulerTrajectory` at step `n + 1`. -/
@[simp] theorem eulerTrajectory_succ (n : ℕ) :
    eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ (n + 1) =
      (eulerPreyStep r a s b h N₁ N₂
         (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).1
         (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).2,
       eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂
         (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).1
         (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).2) := by rfl
/-- Prey coordinate `X[n]` of the Forward-Euler trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def eulerPrey (n : ℕ) : ℝ :=
  (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).1
/-- Function-level unfolding of `eulerPrey`. -/
theorem eulerPrey_def : eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ = fun n ↦
    (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).1 := by rfl
/-- Predator nodal profile `U[n, ·]` of the Forward-Euler trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def eulerPredator (n : ℕ) : ℕ → ℝ :=
  (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).2
/-- Function-level unfolding of `eulerPredator`. -/
theorem eulerPredator_def :
    eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ = fun n ↦
      (eulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).2 := by rfl
/-- Initial prey state `X[0] = x₀`. -/
@[simp] theorem eulerPrey_zero :
    eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0 = x₀ := by rfl
/-- Initial predator nodal profile `U[0] = eulerInitPredator h N₂ u₀`. -/
@[simp] theorem eulerPredator_zero :
    eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0 =
      eulerInitPredator h N₂ u₀ := by rfl
/-- Step recursion for `eulerPrey`. -/
@[simp] theorem eulerPrey_succ (n : ℕ) :
    eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ (n + 1) =
      eulerPreyStep r a s b h N₁ N₂
        (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) := by rfl
/-- Step recursion for `eulerPredator`. -/
@[simp] theorem eulerPredator_succ (n : ℕ) :
    eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ (n + 1) =
      eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂
        (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) := by rfl
end Trajectory

/-! ## Piecewise-Linear Age Interpolant and `PreyPredatorSpace` Embedding -/

/-- Continuous piecewise-linear age interpolant on `[0, N₂ * h]` supported on `[0, N₂ * h]`. -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseLinearAge (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) (τ : ℝ) : ℝ :=
  if 0 < h ∧ 0 < N₂ ∧ τ ∈ Icc 0 ((N₂ : ℝ) * h) then
    let j := min (N₂ - 1) ⌊τ / h⌋₊; let θ := (τ - (j : ℝ) * h) / h
    (1 - θ) * U j + θ * U (j + 1) else 0
/-- Function-level unfolding of `piecewiseLinearAge`. -/
theorem piecewiseLinearAge_def : piecewiseLinearAge = fun (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) (τ : ℝ) ↦
    if 0 < h ∧ 0 < N₂ ∧ τ ∈ Icc 0 ((N₂ : ℝ) * h) then
      let j := min (N₂ - 1) ⌊τ / h⌋₊; let θ := (τ - (j : ℝ) * h) / h
      (1 - θ) * U j + θ * U (j + 1) else 0 := by rfl
/-- Explicit formula for `piecewiseLinearAge`. -/
theorem piecewiseLinearAge_apply (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) (τ : ℝ) :
    piecewiseLinearAge h N₂ U τ = if 0 < h ∧ 0 < N₂ ∧ τ ∈ Icc 0 ((N₂ : ℝ) * h) then
      let j := min (N₂ - 1) ⌊τ / h⌋₊; let θ := (τ - (j : ℝ) * h) / h
      (1 - θ) * U j + θ * U (j + 1) else 0 := by rfl
/-- `piecewiseLinearAge` vanishes strictly above `N₂ * h`. -/
theorem piecewiseLinearAge_eq_zero_of_gt (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) {τ : ℝ}
    (hτ : (N₂ : ℝ) * h < τ) : piecewiseLinearAge h N₂ U τ = 0 := by
  rw [piecewiseLinearAge_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hτ (not_lt_of_ge hc.2.2.2)]
/-- Nodal interpolation property `piecewiseLinearAge h N₂ U (j * h) = U j` for `j ≤ N₂`. -/
theorem piecewiseLinearAge_node {h : ℝ} {N₂ j : ℕ} (U : ℕ → ℝ) (hh : 0 < h) (hN₂ : 0 < N₂)
    (hj : j ≤ N₂) : piecewiseLinearAge h N₂ U ((j : ℝ) * h) = U j := by
  have hm : (j : ℝ) * h ∈ Icc 0 ((N₂ : ℝ) * h) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le⟩
  rw [piecewiseLinearAge_apply, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hh, hN₂, hm⟩ hc]; dsimp only
  rw [mul_div_cancel_right₀ (j : ℝ) hh.ne', Nat.floor_natCast]
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · rw [Nat.min_eq_left (Nat.sub_le j 1), Nat.sub_add_cancel hN₂, show
      ((j : ℝ) * h - ((j - 1 : ℕ) : ℝ) * h) / h = 1 by
        rw [Nat.cast_sub hN₂, Nat.cast_one]; field_simp [hh.ne']; ring]; ring
  · rw [Nat.min_eq_right (Nat.le_sub_one_of_lt hj_lt), sub_self, zero_div, sub_zero]; ring
/-- Affine interpolation formula for `piecewiseLinearAge` on `[j * h, (j + 1) * h]`. -/
theorem piecewiseLinearAge_cell {h : ℝ} {N₂ j : ℕ} (U : ℕ → ℝ) (hh : 0 < h) (hj : j < N₂)
    {τ : ℝ} (hτ : τ ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) : piecewiseLinearAge h N₂ U τ =
      (1 - (τ - (j : ℝ) * h) / h) * U j + ((τ - (j : ℝ) * h) / h) * U (j + 1) := by
  have hN₂ : 0 < N₂ := Nat.zero_lt_of_lt hj
  rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
  · rw [piecewiseLinearAge_node U hh hN₂ (Nat.succ_le_of_lt hj), show
      (((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h) / h = 1 by push_cast; field_simp [hh.ne']; ring]; ring
  · have hm : τ ∈ Icc 0 ((N₂ : ℝ) * h) := ⟨le_trans (by positivity) hτ.1,
      hτ_lt.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)) hh.le)⟩
    have hf : ⌊τ / h⌋₊ = j := (Nat.floor_eq_iff (div_nonneg hm.1 hh.le)).mpr
      ⟨(le_div_iff₀ hh).mpr hτ.1, (div_lt_iff₀ hh).mpr (by simpa [Nat.cast_add] using hτ_lt)⟩
    rw [piecewiseLinearAge_apply, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hh, hN₂, hm⟩ hc]
    dsimp only; rw [hf, Nat.min_eq_right (Nat.le_sub_one_of_lt hj)]
private lemma piecewiseLinearAge_theta_mem_Icc {h τ : ℝ} {N₂ : ℕ} (hh : 0 < h) (hN₂ : 0 < N₂)
    (hτ : τ ∈ Icc 0 ((N₂ : ℝ) * h)) : let j := min (N₂ - 1) ⌊τ / h⌋₊
    0 ≤ (τ - (j : ℝ) * h) / h ∧ (τ - (j : ℝ) * h) / h ≤ 1 := by
  intro j; refine ⟨div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hh).mp
    ((Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (div_nonneg hτ.1 hh.le)))))
    hh.le, (div_le_one hh).mpr ?_⟩
  rcases le_or_gt ⌊τ / h⌋₊ (N₂ - 1) with hle | hgt
  · linarith [(div_lt_iff₀ hh).mp (show τ / h < (j : ℝ) + 1 by
      rw [show j = ⌊τ / h⌋₊ from Nat.min_eq_right hle]; exact Nat.lt_floor_add_one (τ / h))]
  · rw [show (j : ℝ) = (N₂ : ℝ) - 1 by
      rw [show j = N₂ - 1 from Nat.min_eq_left hgt.le, Nat.cast_sub hN₂, Nat.cast_one]]
    linarith [hτ.2]
private lemma piecewiseLinearAge_nonneg (h : ℝ) {N₂ : ℕ} {U : ℕ → ℝ} (hU : ∀ j ≤ N₂, 0 ≤ U j)
    (τ : ℝ) : 0 ≤ piecewiseLinearAge h N₂ U τ := by
  rw [piecewiseLinearAge_apply]; split_ifs with hc
  · obtain ⟨hθ0, hθ1⟩ := piecewiseLinearAge_theta_mem_Icc hc.1 hc.2.1 hc.2.2
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hU _ (by omega)))
      (mul_nonneg hθ0 (hU _ (by omega)))
  · exact le_rfl
private lemma abs_piecewiseLinearAge_le (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) (τ : ℝ) :
    |piecewiseLinearAge h N₂ U τ| ≤ piecewiseLinearAge h N₂ (fun j ↦ |U j|) τ := by
  rw [piecewiseLinearAge_apply, piecewiseLinearAge_apply]; split_ifs with hc
  · obtain ⟨hθ0, hθ1⟩ := piecewiseLinearAge_theta_mem_Icc hc.1 hc.2.1 hc.2.2
    exact (abs_add_le _ _).trans (by
      dsimp only; rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0])
  · simp
/-- `piecewiseLinearAge h N₂ U` is continuous on `Icc 0 (N₂ * h)`. -/
theorem continuousOn_piecewiseLinearAge (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) :
    ContinuousOn (piecewiseLinearAge h N₂ U) (Icc 0 ((N₂ : ℝ) * h)) := by
  by_cases hcond : 0 < h ∧ 0 < N₂
  · rcases hcond with ⟨hh, _⟩
    suffices ∀ m ≤ N₂, ContinuousOn (piecewiseLinearAge h N₂ U) (Icc 0 ((m : ℝ) * h)) from
      this N₂ le_rfl
    intro m hm; induction m with
    | zero => rw [Nat.cast_zero, zero_mul, Icc_self]; exact continuousOn_singleton _ _
    | succ k ih =>
      have hk : k < N₂ := Nat.lt_of_succ_le hm
      rw [← Icc_union_Icc_eq_Icc (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hh.le)]
      exact (ih hk.le).union_of_isClosed (((((continuous_const.sub
        ((continuous_id.sub continuous_const).div_const h)).mul continuous_const).add
        (((continuous_id.sub continuous_const).div_const h).mul continuous_const)).continuousOn
        ).congr fun τ hτ ↦ piecewiseLinearAge_cell U hh hk hτ) isClosed_Icc isClosed_Icc
  · rw [show piecewiseLinearAge h N₂ U = fun _ ↦ 0 by
      ext τ; rw [piecewiseLinearAge_apply]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2.1⟩ hcond]; exact continuousOn_const
/-- `piecewiseLinearAge h N₂ U` belongs to `L¹([0, N₂ * h])`. -/
theorem memLp_piecewiseLinearAge (h : ℝ) (N₂ : ℕ) (U : ℕ → ℝ) :
    MemLp (piecewiseLinearAge h N₂ U) 1 (AgeMeasure ((N₂ : ℝ) * h)) :=
  memLp_one_iff_integrable.mpr (continuousOn_piecewiseLinearAge h N₂ U).integrableOn_Icc
/-- Exact trapezoidal quadrature on `Icc (a_idx * h) (b_idx * h)`. -/
theorem integral_piecewiseLinearAge_Icc {h : ℝ} {N₂ a_idx b_idx : ℕ} (U : ℕ → ℝ)
    (hh : 0 < h) (hab : a_idx ≤ b_idx) (hb : b_idx ≤ N₂) :
    ∫ τ in Icc ((a_idx : ℝ) * h) ((b_idx : ℝ) * h), piecewiseLinearAge h N₂ U τ =
      discreteTrap h a_idx b_idx U := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh.le)]
  induction b_idx with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; simp
  | succ j ih =>
    rcases eq_or_lt_of_le hab with rfl | haj
    · simp
    · have hj : j < N₂ := Nat.lt_of_succ_le hb
      have hint : ∀ {p q : ℕ}, p ≤ q → q ≤ N₂ →
          IntervalIntegrable (piecewiseLinearAge h N₂ U) volume ((p : ℝ) * h) ((q : ℝ) * h) :=
        fun hpq hq ↦ ((continuousOn_piecewiseLinearAge h N₂ U).mono
          (Icc_subset_Icc (by positivity)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hh.le))).intervalIntegrable_of_Icc
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq) hh.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Nat.le_of_lt_succ haj) hj.le)
        (hint (Nat.le_succ j) hb), ih (Nat.le_of_lt_succ haj) hj.le]
      let c : ℝ := (U (j + 1) - U j) / h; let d : ℝ := U j - c * ((j : ℝ) * h)
      rw [intervalIntegral.integral_congr (g := fun τ ↦ c * τ + d) fun τ hτ ↦ by
        rw [uIcc_of_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh.le)] at hτ
        rw [piecewiseLinearAge_cell U hh hj hτ]; dsimp [c, d]; field_simp [hh.ne']; ring]
      rw [← intervalIntegral.trapezoidalRule_affine, intervalIntegral.trapezoidalRule_def,
        ← discreteTrap_add_adjacent h (Nat.le_of_lt_succ haj) (Nat.le_succ j) U]; congr 1
      rw [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton]
      dsimp [c, d]; push_cast; field_simp [hh.ne']; ring
/-- Exact juvenile quadrature identity for `piecewiseLinearAge` on `[0, N₁ * h)`. -/
theorem integral_piecewiseLinearAge_juvenile {h : ℝ} {N₁ N₂ : ℕ} (U : ℕ → ℝ)
    (hh : 0 < h) (hN : N₁ ≤ N₂) :
    ∫ τ in Ico 0 ((N₁ : ℝ) * h) ∩ Icc 0 ((N₂ : ℝ) * h), piecewiseLinearAge h N₂ U τ =
      discreteY1 h N₁ U := by
  have hsub : Ico (0 : ℝ) ((N₁ : ℝ) * h) ⊆ Icc 0 ((N₂ : ℝ) * h) := fun _ hτ ↦
    ⟨hτ.1, hτ.2.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hh.le)⟩
  rw [inter_eq_self_of_subset_left hsub, setIntegral_congr_set Ico_ae_eq_Icc]
  simpa using integral_piecewiseLinearAge_Icc U hh (Nat.zero_le N₁) hN
/-- Exact adult quadrature identity for `piecewiseLinearAge` on `[N₁ * h, N₂ * h]`. -/
theorem integral_piecewiseLinearAge_adult {h : ℝ} {N₁ N₂ : ℕ} (U : ℕ → ℝ)
    (hh : 0 < h) (hN : N₁ ≤ N₂) :
    ∫ τ in Ici ((N₁ : ℝ) * h) ∩ Icc 0 ((N₂ : ℝ) * h), piecewiseLinearAge h N₂ U τ =
      discreteY2 h N₁ N₂ U := by
  rw [show Ici ((N₁ : ℝ) * h) ∩ Icc 0 ((N₂ : ℝ) * h) = Icc ((N₁ : ℝ) * h) ((N₂ : ℝ) * h) by
    ext τ; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_trans (by positivity) h1, h2⟩⟩,
    integral_piecewiseLinearAge_Icc U hh hN le_rfl, discreteY2_apply]

/-- Embedding of a discrete state `(X, U)` into `PreyPredatorSpace (N₂ * h)`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerStateLp (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    PreyPredatorSpace ((N₂ : ℝ) * h) :=
  WithLp.toLp 1 (X, (memLp_piecewiseLinearAge h N₂ U).toLp (piecewiseLinearAge h N₂ U))
/-- Function-level unfolding of `eulerStateLp`. -/
theorem eulerStateLp_def (h : ℝ) (N₂ : ℕ) : eulerStateLp h N₂ = fun X U ↦
    WithLp.toLp 1 (X, (memLp_piecewiseLinearAge h N₂ U).toLp (piecewiseLinearAge h N₂ U)) := by
  rfl
/-- Explicit formula for `eulerStateLp`. -/
theorem eulerStateLp_apply (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) : eulerStateLp h N₂ X U =
    WithLp.toLp 1 (X, (memLp_piecewiseLinearAge h N₂ U).toLp (piecewiseLinearAge h N₂ U)) := by
  rfl
/-- First coordinate of `eulerStateLp`. -/
@[simp] theorem eulerStateLp_fst (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    (eulerStateLp h N₂ X U).fst = X := by rfl
/-- Second coordinate of `eulerStateLp`. -/
@[simp] theorem eulerStateLp_snd (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    (eulerStateLp h N₂ X U).snd =
      (memLp_piecewiseLinearAge h N₂ U).toLp (piecewiseLinearAge h N₂ U) := by rfl
/-- Almost-everywhere representative of `(eulerStateLp h N₂ X U).snd` on `[0, N₂ * h]`. -/
theorem eulerStateLp_snd_coe_ae (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    ((eulerStateLp h N₂ X U).snd : ℝ → ℝ) =ᵐ[AgeMeasure ((N₂ : ℝ) * h)]
      piecewiseLinearAge h N₂ U := (memLp_piecewiseLinearAge h N₂ U).coeFn_toLp

section TrajectoryLp
variable (r a s b k g ζ μ_M ρ ν τ_star : ℝ) (B_tilde μ_B : ℝ → ℝ) (h : ℝ) (N₁ N₂ : ℕ)
  (x₀ : ℝ) (u₀ : ℝ → ℝ)
/-- Embedding of the `n`-th Forward-Euler iterate into `PreyPredatorSpace (N₂ * h)`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerTrajectoryLp (n : ℕ) : PreyPredatorSpace ((N₂ : ℝ) * h) :=
  eulerStateLp h N₂ (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
    (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
/-- Function-level unfolding of `eulerTrajectoryLp`. -/
theorem eulerTrajectoryLp_def :
    eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ = fun n ↦
      eulerStateLp h N₂ (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) := by rfl
/-- Explicit formula for `eulerTrajectoryLp`. -/
@[simp] theorem eulerTrajectoryLp_apply (n : ℕ) :
    eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n =
      eulerStateLp h N₂ (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) := by rfl
end TrajectoryLp

/-- Exact bridge between `eulerPreyStep` and `rhsF1` evaluated at `eulerStateLp`. -/
theorem eulerPreyStep_eq_add_mul_rhsF1 (r a s b : ℝ) {h : ℝ} {N₁ N₂ : ℕ} (hh : 0 < h)
    (hN : N₁ ≤ N₂) (X : ℝ) (U : ℕ → ℝ) : eulerPreyStep r a s b h N₁ N₂ X U =
      X + h * rhsF1 r a s b ((N₁ : ℝ) * h) ((N₂ : ℝ) * h) (eulerStateLp h N₂ X U) := by
  have hint : ∀ S : Set ℝ, S ⊆ Icc 0 ((N₂ : ℝ) * h) →
      (∫ τ in S, (eulerStateLp h N₂ X U).snd τ) = ∫ τ in S, piecewiseLinearAge h N₂ U τ :=
    fun S hS ↦ integral_congr_ae (ae_mono (Measure.restrict_mono hS le_rfl)
      (eulerStateLp_snd_coe_ae h N₂ X U))
  rw [rhsF1_apply, eulerStateLp_fst, hint _ inter_subset_right, hint _ inter_subset_right,
    integral_piecewiseLinearAge_juvenile U hh hN, integral_piecewiseLinearAge_adult U hh hN,
    eulerPreyStep_apply]; ring
/-- `L¹` norm bound `‖(eulerStateLp h N₂ X U).snd‖ ≤ discreteAbsNorm h N₂ U`. -/
theorem norm_eulerStateLp_snd_le {h : ℝ} (hh : 0 < h) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    ‖(eulerStateLp h N₂ X U).snd‖ ≤ discreteAbsNorm h N₂ U := by
  have hint := integral_piecewiseLinearAge_Icc (fun j ↦ |U j|) hh (Nat.zero_le N₂) le_rfl
  rw [Nat.cast_zero, zero_mul] at hint
  rw [norm_ageLpSpace_eq, integral_congr_ae ((eulerStateLp_snd_coe_ae h N₂ X U).mono
    fun _ hτ ↦ congrArg abs hτ), discreteAbsNorm_apply, ← hint]
  exact integral_mono (continuousOn_piecewiseLinearAge h N₂ U).abs.integrableOn_Icc
    (continuousOn_piecewiseLinearAge h N₂ (fun j ↦ |U j|)).integrableOn_Icc
    (abs_piecewiseLinearAge_le h N₂ U)
/-- Exact `L¹` norm identity `‖(eulerStateLp h N₂ X U).snd‖ = discreteAbsNorm h N₂ U` for
nonnegative nodal profiles. -/
theorem norm_eulerStateLp_snd_eq_of_nonneg {h : ℝ} (hh : 0 < h) {N₂ : ℕ} (X : ℝ) {U : ℕ → ℝ}
    (hU : ∀ j ≤ N₂, 0 ≤ U j) : ‖(eulerStateLp h N₂ X U).snd‖ = discreteAbsNorm h N₂ U := by
  have hint := integral_piecewiseLinearAge_Icc U hh (Nat.zero_le N₂) le_rfl
  rw [Nat.cast_zero, zero_mul] at hint
  rw [norm_ageLpSpace_eq, integral_congr_ae ((eulerStateLp_snd_coe_ae h N₂ X U).mono fun τ hτ ↦ by
    rw [hτ, abs_of_nonneg (piecewiseLinearAge_nonneg h hU τ)]),
    discreteAbsNorm_eq_discreteTrap_of_nonneg h hU, hint]
/-- Product norm bound `‖eulerStateLp h N₂ X U‖ ≤ discreteTotalNorm h N₂ X U`. -/
theorem norm_eulerStateLp_le {h : ℝ} (hh : 0 < h) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    ‖eulerStateLp h N₂ X U‖ ≤ discreteTotalNorm h N₂ X U := by
  rw [norm_preyPredatorSpace_eq, eulerStateLp_fst, discreteTotalNorm_apply]
  exact add_le_add le_rfl (norm_eulerStateLp_snd_le hh N₂ X U)
/-- Exact product norm identity `‖eulerStateLp h N₂ X U‖ = discreteTotalNorm h N₂ X U` for
nonnegative nodal profiles. -/
theorem norm_eulerStateLp_eq_of_nonneg {h : ℝ} (hh : 0 < h) {N₂ : ℕ} (X : ℝ) {U : ℕ → ℝ}
    (hU : ∀ j ≤ N₂, 0 ≤ U j) : ‖eulerStateLp h N₂ X U‖ = discreteTotalNorm h N₂ X U := by
  rw [norm_preyPredatorSpace_eq, eulerStateLp_fst, discreteTotalNorm_apply,
    norm_eulerStateLp_snd_eq_of_nonneg hh X hU]

/-! ## Appendix A.4: Uniform Minimal Ball-Retention Time (Lemma A.4) -/

private noncomputable def birthRateBound (k ζ B₀ R : ℝ) : ℝ :=
  |k| * max R 0 + max B₀ 0 * (1 + Real.exp (|ζ| * max R 0))
private noncomputable def deathRateBound (g μ_M ρ M_B R : ℝ) : ℝ :=
  |g| * max R 0 + max M_B 0 + |μ_M| * Real.exp (|ρ| * max R 0)
private lemma exp_neg_mul_le {c X R' : ℝ} (hX : |X| ≤ R') :
    Real.exp (-c * X) ≤ Real.exp (|c| * R') :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg c)))

/-- Explicit positive mesh-independent one-step growth constant for `discreteTotalNorm`. -/
@[nolint defsWithUnderscore]
noncomputable def mintimeGrowthConst (r a s b k g ζ μ_M ρ B₀ M_B R u₀_zero : ℝ) : ℝ :=
  let R' := max R 0
  let B_max := |k| * R' + max B₀ 0 * (1 + Real.exp (|ζ| * R'))
  let μ_max := |g| * R' + max M_B 0 + |μ_M| * Real.exp (|ρ| * R')
  R' * (|r| + |a| * R' + (|s| + |b|) * R') +
    B_max * R' / 2 + μ_max * R' + (1 + μ_max) * max |u₀_zero| (B_max * R') / 2 + 1
/-- Function-level unfolding of `mintimeGrowthConst`. -/
theorem mintimeGrowthConst_def :
    mintimeGrowthConst = fun r a s b k g ζ μ_M ρ B₀ M_B R u₀_zero ↦
      let R' := max R 0
      let B_max := |k| * R' + max B₀ 0 * (1 + Real.exp (|ζ| * R'))
      let μ_max := |g| * R' + max M_B 0 + |μ_M| * Real.exp (|ρ| * R')
      R' * (|r| + |a| * R' + (|s| + |b|) * R') +
        B_max * R' / 2 + μ_max * R' + (1 + μ_max) * max |u₀_zero| (B_max * R') / 2 + 1 := by rfl
/-- Strict positivity of `mintimeGrowthConst`. -/
theorem mintimeGrowthConst_pos (r a s b k g ζ μ_M ρ B₀ M_B R u₀_zero : ℝ) :
    0 < mintimeGrowthConst r a s b k g ζ μ_M ρ B₀ M_B R u₀_zero := by
  dsimp [mintimeGrowthConst]; have := le_max_right R 0; have := le_max_right B₀ 0
  have := le_max_right M_B 0; have := (abs_nonneg u₀_zero).trans (le_max_left |u₀_zero|
    ((|k| * max R 0 + max B₀ 0 * (1 + Real.exp (|ζ| * max R 0))) * max R 0)); positivity

private lemma abs_discreteBirth_le_bound (k ζ ν τ_star : ℝ) {τ_max B₀ R h : ℝ} {N₂ : ℕ}
    {B_tilde : ℝ → ℝ} {X : ℝ} (U : ℕ → ℝ) (hh : 0 ≤ h) (hτ_max : (N₂ : ℝ) * h ≤ τ_max)
    (hB : ∀ τ ∈ Icc 0 τ_max, |B_tilde τ| ≤ B₀) (hX : |X| ≤ R) :
    |discreteBirth k ζ ν τ_star B_tilde h N₂ X U| ≤
      birthRateBound k ζ B₀ R * discreteAbsNorm h N₂ U := by
  rw [discreteBirth_apply, discreteAbsNorm_apply, ← discreteTrap_const_mul]
  refine (abs_discreteTrap_le hh 0 N₂ _).trans (discreteTrap_mono hh fun j hj ↦ ?_)
  have hjh : (j : ℝ) * h ∈ Icc 0 τ_max := ⟨by positivity,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hh).trans hτ_max⟩
  have hx' : |X| ≤ max R 0 := hX.trans (le_max_left R 0)
  have hBτ : |B_tilde ((j : ℝ) * h)| ≤ max B₀ 0 := (hB _ hjh).trans (le_max_left B₀ 0)
  have hφ : |smoothAdultIndicator ν τ_star ((j : ℝ) * h)| ≤ 1 :=
    (abs_of_nonneg (smoothAdultIndicator_nonneg _ _ _)).trans_le
      (smoothAdultIndicator_le_one _ _ _)
  have hexp : |1 - Real.exp (-ζ * X)| ≤ 1 + Real.exp (|ζ| * max R 0) := (abs_sub _ _).trans
    (by rw [abs_one, abs_of_pos (Real.exp_pos _)]; exact add_le_add le_rfl (exp_neg_mul_le hx'))
  rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (U j))
  rw [birthRate_apply]; dsimp [birthRateBound]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]; exact (mul_le_of_le_one_right (by positivity) hφ).trans
      (mul_le_mul_of_nonneg_left hx' (abs_nonneg k))
  · rw [abs_mul]; exact mul_le_mul hBτ hexp (abs_nonneg _) (le_max_right B₀ 0)

private lemma discreteTrap_shift_le (h c : ℝ) {N₂ : ℕ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hN₂ : 0 < N₂)
    (V A : ℕ → ℝ) (hA : ∀ j ≤ N₂, 0 ≤ A j) (hshift : ∀ j < N₂, V (j + 1) ≤ c * A j) :
    discreteTrap h 0 N₂ V ≤ h * (V 0 / 2) + c * discreteTrap h 0 N₂ A + h * (c * A 0 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN₂.ne'
  have hsharp : discreteTrap h 0 (m + 1) V ≤
      h * (V 0 / 2) + c * discreteTrap h 0 m A + h * (c * A 0 / 2) := by
    induction m with
    | zero =>
      rw [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton,
        discreteTrap_of_ge h le_rfl A, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (by linarith [hshift 0 Nat.zero_lt_one] :
        (V 0 + V 1) / 2 ≤ V 0 / 2 + c * A 0 / 2) hh).trans_eq (by ring)
    | succ k ih =>
      have ih' := ih (Nat.succ_pos k) (fun j hj ↦ hA j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hshift j (Nat.lt_succ_of_lt hj))
      rw [← discreteTrap_add_adjacent h (Nat.zero_le (k + 1)) (Nat.le_succ (k + 1)) V,
        ← discreteTrap_add_adjacent h (Nat.zero_le k) (Nat.le_succ k) A]
      have hlast : discreteTrap h (k + 1) (k + 2) V ≤ c * discreteTrap h k (k + 1) A := by
        simp only [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hpt : (V (k + 1) + V (k + 2)) / 2 ≤ c * ((A k + A (k + 1)) / 2) := by
          linarith [hshift k (by omega), hshift (k + 1) (by omega)]
        exact (mul_le_mul_of_nonneg_left hpt hh).trans_eq (by ring)
      linarith
  rw [← discreteTrap_add_adjacent h (Nat.zero_le m) (Nat.le_succ m) A]
  have hnn := discreteTrap_nonneg hh (a_idx := m) (b_idx := m + 1)
    fun k hk ↦ hA k (Finset.mem_Icc.mp hk).2
  nlinarith

/-- One-step `discreteTotalNorm` linear growth estimate with mesh-independent constant
`mintimeGrowthConst`. -/
theorem discreteTotalNorm_eulerStep_le (r a s b k g ζ μ_M ρ ν τ_star : ℝ)
    {τ_max B₀ M_B R u₀_zero h : ℝ} {N₁ N₂ : ℕ} {B_tilde μ_B : ℝ → ℝ} {X : ℝ} {U : ℕ → ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hN : N₁ ≤ N₂) (hN₂ : 0 < N₂) (hτ_max : (N₂ : ℝ) * h ≤ τ_max)
    (hB : ∀ τ ∈ Icc 0 τ_max, |B_tilde τ| ≤ B₀) (hμB : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B)
    (hnorm : discreteTotalNorm h N₂ X U ≤ R)
    (hU0 : |U 0| ≤ max |u₀_zero|
      ((|k| * max R 0 + max B₀ 0 * (1 + Real.exp (|ζ| * max R 0))) * max R 0)) :
    discreteTotalNorm h N₂ (eulerPreyStep r a s b h N₁ N₂ X U)
        (eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ X U) ≤
      discreteTotalNorm h N₂ X U +
        mintimeGrowthConst r a s b k g ζ μ_M ρ B₀ M_B R u₀_zero * h := by
  set R' := max R 0; have hR' : 0 ≤ R' := le_max_right R 0
  have hnorm' : |X| + discreteAbsNorm h N₂ U ≤ R' := by
    have := hnorm.trans (le_max_left R 0); rwa [discreteTotalNorm_apply] at this
  have hX : |X| ≤ R' := by linarith [discreteAbsNorm_nonneg hh.le N₂ U]
  have hU_abs : discreteAbsNorm h N₂ U ≤ R' := by linarith [abs_nonneg X]
  have hy_adj := discreteTrap_add_adjacent h (Nat.zero_le N₁) hN (fun j ↦ |U j|)
  have hy1_nn := discreteTrap_nonneg hh.le (a_idx := N₁) (b_idx := N₂) fun k _ ↦ abs_nonneg (U k)
  have hy2_nn := discreteTrap_nonneg hh.le (a_idx := 0) (b_idx := N₁) fun k _ ↦ abs_nonneg (U k)
  have hy1 : |discreteY1 h N₁ U| ≤ R' :=
    (abs_discreteTrap_le hh.le 0 N₁ U).trans (by linarith [discreteAbsNorm_apply h N₂ U])
  have hy2 : |discreteY2 h N₁ N₂ U| ≤ R' :=
    (abs_discreteTrap_le hh.le N₁ N₂ U).trans (by linarith [discreteAbsNorm_apply h N₂ U])
  have hprey : |eulerPreyStep r a s b h N₁ N₂ X U| ≤
      |X| + h * (R' * (|r| + |a| * R' + (|s| + |b|) * R')) := by
    rw [eulerPreyStep_apply, show X * (1 + h * (r - a * X + s * discreteY1 h N₁ U -
      b * discreteY2 h N₁ N₂ U)) = X + h * (X * (r - a * X + s * discreteY1 h N₁ U -
      b * discreteY2 h N₁ N₂ U)) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos hh, abs_mul]; refine mul_le_mul_of_nonneg_left (mul_le_mul hX ?_
      (abs_nonneg _) hR') hh.le
    have h4 : |r - a * X + s * discreteY1 h N₁ U - b * discreteY2 h N₁ N₂ U| ≤
        |r| + |a * X| + |s * discreteY1 h N₁ U| + |b * discreteY2 h N₁ N₂ U| := by
      linarith [abs_sub (r - a * X + s * discreteY1 h N₁ U) (b * discreteY2 h N₁ N₂ U),
        abs_add_le (r - a * X) (s * discreteY1 h N₁ U), abs_sub r (a * X)]
    rw [abs_mul, abs_mul, abs_mul] at h4
    nlinarith [abs_nonneg a, abs_nonneg s, abs_nonneg b]
  let B_max := birthRateBound k ζ B₀ R; let μ_max := deathRateBound g μ_M ρ M_B R
  have hB_nn : 0 ≤ B_max := by
    dsimp [B_max, birthRateBound]; have := le_max_right B₀ 0; positivity
  have hμ_nn : 0 ≤ μ_max := by
    dsimp [μ_max, deathRateBound]; have := le_max_right M_B 0; positivity
  let U' := eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ X U
  have hshift_pt : ∀ j < N₂, |U' (j + 1)| ≤ (1 + h * μ_max) * |U j| := fun j hj ↦ by
    dsimp [U']; rw [eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ _ (Nat.succ_le_of_lt hj),
      abs_mul, mul_comm]
    have hjh : (j : ℝ) * h ∈ Icc 0 τ_max :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hh.le).trans hτ_max⟩
    have h1 : |g * X * smoothJuvenileIndicator ν τ_star ((j : ℝ) * h)| ≤ |g| * R' := by
      rw [abs_mul, abs_mul]; exact (mul_le_of_le_one_right (by positivity)
        ((abs_of_nonneg (smoothJuvenileIndicator_nonneg _ _ _)).trans_le
          (smoothJuvenileIndicator_le_one _ _ _))).trans (mul_le_mul_of_nonneg_left hX
        (abs_nonneg g))
    have h3 : |μ_M * Real.exp (-ρ * X)| ≤ |μ_M| * Real.exp (|ρ| * R') := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (exp_neg_mul_le hX) (abs_nonneg μ_M)
    have hd : |deathRate g μ_M ρ ν τ_star μ_B X ((j : ℝ) * h)| ≤ μ_max := by
      rw [deathRate_apply]; dsimp [μ_max, deathRateBound]
      linarith [(hμB _ hjh).trans (le_max_left M_B 0),
        abs_add_le (g * X * smoothJuvenileIndicator ν τ_star ((j : ℝ) * h) +
          μ_B ((j : ℝ) * h)) (μ_M * Real.exp (-ρ * X)),
        abs_add_le (g * X * smoothJuvenileIndicator ν τ_star ((j : ℝ) * h)) (μ_B ((j : ℝ) * h))]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg (U j))
    rw [abs_one, abs_mul, abs_of_pos hh]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hh.le)
  have htrap := discreteTrap_shift_le h (1 + h * μ_max) hh.le (by positivity) hN₂
    (fun j ↦ |U' j|) (fun j ↦ |U j|) (fun j _ ↦ abs_nonneg (U j)) hshift_pt
  have hX_R : |X| ≤ R := by
    have := discreteAbsNorm_nonneg hh.le N₂ U; rw [discreteTotalNorm_apply] at hnorm; linarith
  have hV0 : |U' 0| ≤ B_max * R' := (abs_discreteBirth_le_bound k ζ ν τ_star U hh.le hτ_max hB
    hX_R).trans (mul_le_mul_of_nonneg_left hU_abs hB_nn)
  have hc_le : 1 + h * μ_max ≤ 1 + μ_max := by linarith [mul_le_of_le_one_left hμ_nn hh1]
  have hu0_prod := mul_le_mul hc_le hU0 (abs_nonneg _) (by positivity)
  rw [← discreteAbsNorm_apply, ← discreteAbsNorm_apply] at htrap
  rw [discreteTotalNorm_apply, discreteTotalNorm_apply]
  dsimp [mintimeGrowthConst, B_max, μ_max, birthRateBound, deathRateBound, R'] at *
  nlinarith [mul_le_mul_of_nonneg_left hU_abs hμ_nn]

section Mintime
variable (r a s b k g ζ μ_M ρ ν τ_star τ_max x₀ : ℝ) (u₀ : ℝ → ℝ)
  {B₀ M_B R₀ R : ℝ} {B_tilde μ_B : ℝ → ℝ}

/-- Uniform minimal ball-retention time for the Forward-Euler numerical solution: there exists
`T_min > 0` independent of `h`, `N₁`, and `N₂` on which every numerical trajectory starting with
`discreteTotalNorm ≤ R₀` remains inside the ball of radius `R > R₀`. -/
theorem lemma_mintime (hR : R₀ < R)
    (hB : ∀ τ ∈ Icc 0 τ_max, |B_tilde τ| ≤ B₀) (hμB : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B) :
    ∃ T_min : ℝ, 0 < T_min ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₁ → N₁ < N₂ → (N₂ : ℝ) * h ≤ τ_max →
        discreteTotalNorm h N₂ x₀ (eulerInitPredator h N₂ u₀) ≤ R₀ →
        ∀ n : ℕ, (n : ℝ) * h ≤ T_min →
          ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n‖ ≤
            discreteTotalNorm h N₂
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
              (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) ∧
          discreteTotalNorm h N₂
            (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
            (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) ≤ R := by
  let C := mintimeGrowthConst r a s b k g ζ μ_M ρ B₀ M_B R (u₀ 0)
  have hC_pos : 0 < C := mintimeGrowthConst_pos _ _ _ _ _ _ _ _ _ _ _ _ _
  let T_min := min 1 ((R - R₀) / C)
  have hTC_le : T_min * C ≤ R - R₀ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    hC_pos.le).trans_eq (div_mul_cancel₀ _ hC_pos.ne')
  refine ⟨T_min, lt_min zero_lt_one (div_pos (sub_pos.mpr hR) hC_pos),
    fun {h N₁ N₂} hh hN₁ hN hτ_max hinit n hn ↦ ?_⟩
  let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  have hind : ∀ m : ℕ, (m : ℝ) * h ≤ T_min →
      discreteTotalNorm h N₂ (X m) (U m) ≤ R₀ + (m : ℝ) * h * C ∧
        |U m 0| ≤ max |u₀ 0| (birthRateBound k ζ B₀ R * max R 0) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨by simpa [X, U] using hinit, ?_⟩
      rw [show U 0 0 = u₀ 0 by simp [U]]; exact le_max_left _ _
    | succ m ih =>
      intro hm1
      have hm_le : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      have hh_le_m : h ≤ ((m + 1 : ℕ) : ℝ) * h := by
        simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ _)
          hh.le
      obtain ⟨hnorm_m, hU0_m⟩ := ih (hm_le.trans hm1)
      have hnorm_R : discreteTotalNorm h N₂ (X m) (U m) ≤ R := by
        linarith [mul_le_mul_of_nonneg_right (hm_le.trans hm1) hC_pos.le]
      have hstep := discreteTotalNorm_eulerStep_le r a s b k g ζ μ_M ρ ν τ_star hh
        ((hh_le_m.trans hm1).trans (min_le_left _ _)) hN.le (hN₁.trans hN) hτ_max hB hμB
        hnorm_R hU0_m
      refine ⟨?_, ?_⟩
      · change discreteTotalNorm h N₂ (eulerPreyStep r a s b h N₁ N₂ (X m) (U m))
          (eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ (X m) (U m)) ≤ _
        rw [show ((m + 1 : ℕ) : ℝ) * h * C = (m : ℝ) * h * C + C * h by push_cast; ring]
        exact hstep.trans (by dsimp [C]; linarith)
      · change |discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m)| ≤ _
        have hsum_m := hnorm_R; rw [discreteTotalNorm_apply] at hsum_m
        have hXm : |X m| ≤ R := by linarith [discreteAbsNorm_nonneg hh.le N₂ (U m)]
        have hUm : discreteAbsNorm h N₂ (U m) ≤ max R 0 :=
          (show discreteAbsNorm h N₂ (U m) ≤ R by
            linarith [abs_nonneg (X m)]).trans (le_max_left R 0)
        have hB_nn : 0 ≤ birthRateBound k ζ B₀ R := by
          dsimp [birthRateBound]; have := le_max_right R 0; have := le_max_right B₀ 0; positivity
        exact ((abs_discreteBirth_le_bound k ζ ν τ_star (U m) hh.le hτ_max hB hXm).trans
          (mul_le_mul_of_nonneg_left hUm hB_nn)).trans (le_max_right _ _)
  obtain ⟨hnorm_n, _⟩ := hind n hn
  exact ⟨by simpa [X, U] using norm_eulerStateLp_le hh N₂ (X n) (U n),
    by linarith [mul_le_mul_of_nonneg_right hn hC_pos.le]⟩

/-- Uniform minimal ball-retention time for nonnegative initial predator age densities `u₀`,
stated directly via the initial `PreyPredatorSpace` norm `‖eulerTrajectoryLp ... 0‖ ≤ R₀`. -/
theorem lemma_mintime_nonneg_init (hR : R₀ < R)
    (hB : ∀ τ ∈ Icc 0 τ_max, |B_tilde τ| ≤ B₀) (hμB : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_B)
    (hu₀ : ∀ τ ∈ Icc 0 τ_max, 0 ≤ u₀ τ) :
    ∃ T_min : ℝ, 0 < T_min ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → 0 < N₁ → N₁ < N₂ → (N₂ : ℝ) * h ≤ τ_max →
        ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0‖ ≤ R₀ →
        ∀ n : ℕ, (n : ℝ) * h ≤ T_min →
          ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n‖ ≤
            discreteTotalNorm h N₂
              (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
              (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) ∧
          discreteTotalNorm h N₂
            (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n)
            (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n) ≤ R := by
  obtain ⟨T_min, hT_pos, hball⟩ :=
    lemma_mintime r a s b k g ζ μ_M ρ ν τ_star τ_max x₀ u₀ hR hB hμB
  refine ⟨T_min, hT_pos, fun {h N₁ N₂} hh hN₁ hN hτ_max hinit0 n hn ↦ ?_⟩
  have hinit_eq : ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0‖ =
      discreteTotalNorm h N₂ x₀ (eulerInitPredator h N₂ u₀) := by
    rw [eulerTrajectoryLp_apply, eulerPrey_zero, eulerPredator_zero,
      norm_eulerStateLp_eq_of_nonneg hh x₀ fun j hj ↦ by
        rw [eulerInitPredator_of_le h hj]
        exact hu₀ _ ⟨by positivity,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le).trans hτ_max⟩]
  exact hball hh hN₁ hN hτ_max (hinit_eq ▸ hinit0) n hn
end Mintime

/-! ## Compiled Section 3.2 Lagged Recurrence Counterexample (Eqs. (3.5)–(3.11)) -/

section CompiledLiteralTrajectory

variable (r a s b k g ζ μ_M ρ ν τ_star : ℝ) (B_tilde μ_B : ℝ → ℝ) (h : ℝ) (N₁ N₂ : ℕ)
  (x₀ : ℝ) (u₀ : ℝ → ℝ)

/-- Literal compiled lagged Forward-Euler recurrence for `(X[n], U[n, ·], Y₁[n], Y₂[n])` in
which `Y₁[n + 1]` and `Y₂[n + 1]` integrate `U[n, ·]` rather than `U[n + 1, ·]`. -/
@[nolint defsWithUnderscore]
noncomputable def compiledLiteralEulerTrajectory : ℕ → ℝ × (ℕ → ℝ) × ℝ × ℝ
  | 0 =>
      (x₀, eulerInitPredator h N₂ u₀,
        discreteY1 h N₁ (eulerInitPredator h N₂ u₀),
        discreteY2 h N₁ N₂ (eulerInitPredator h N₂ u₀))
  | n + 1 =>
      let prev := compiledLiteralEulerTrajectory n
      (prev.1 * (1 + h * (r - a * prev.1 + s * prev.2.2.1 - b * prev.2.2.2)),
        eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ prev.1 prev.2.1,
        discreteY1 h N₁ prev.2.1,
        discreteY2 h N₁ N₂ prev.2.1)

/-- Function-level unfolding of `compiledLiteralEulerTrajectory`. -/
theorem compiledLiteralEulerTrajectory_def :
    compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ =
      Nat.rec
        (x₀, eulerInitPredator h N₂ u₀, discreteY1 h N₁ (eulerInitPredator h N₂ u₀),
          discreteY2 h N₁ N₂ (eulerInitPredator h N₂ u₀))
        (fun _ prev ↦
          (prev.1 * (1 + h * (r - a * prev.1 + s * prev.2.2.1 - b * prev.2.2.2)),
            eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ prev.1 prev.2.1,
            discreteY1 h N₁ prev.2.1, discreteY2 h N₁ N₂ prev.2.1)) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun prev : ℝ × (ℕ → ℝ) × ℝ × ℝ ↦
      (prev.1 * (1 + h * (r - a * prev.1 + s * prev.2.2.1 - b * prev.2.2.2)),
        eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ prev.1 prev.2.1,
        discreteY1 h N₁ prev.2.1, discreteY2 h N₁ N₂ prev.2.1)) ih

/-- Initial state of `compiledLiteralEulerTrajectory`. -/
@[simp] theorem compiledLiteralEulerTrajectory_zero :
    compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0 =
      (x₀, eulerInitPredator h N₂ u₀, discreteY1 h N₁ (eulerInitPredator h N₂ u₀),
        discreteY2 h N₁ N₂ (eulerInitPredator h N₂ u₀)) := by rfl

/-- One-step recursion of `compiledLiteralEulerTrajectory` at step `n + 1`. -/
@[simp] theorem compiledLiteralEulerTrajectory_succ (n : ℕ) :
    compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
        (n + 1) =
      ((compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          n).1 *
        (1 + h * (r -
          a * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).1 +
          s * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).2.2.1 -
          b * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).2.2.2)),
        eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂
          (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
            n).1
          (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
            n).2.1,
        discreteY1 h N₁
          (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
            n).2.1,
        discreteY2 h N₁ N₂
          (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
            n).2.1) := by rfl

/-- Prey coordinate `X[n]` of the literal compiled lagged Forward-Euler trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def compiledLiteralEulerPrey (n : ℕ) : ℝ :=
  (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n).1

/-- Function-level unfolding of `compiledLiteralEulerPrey`. -/
theorem compiledLiteralEulerPrey_def :
    compiledLiteralEulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ = fun n ↦
      (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
        n).1 := by rfl

/-- Initial prey state of `compiledLiteralEulerPrey`. -/
@[simp] theorem compiledLiteralEulerPrey_zero :
    compiledLiteralEulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 0 = x₀ := by
  rfl

/-- One-step prey recursion of `compiledLiteralEulerPrey` at step `n + 1`. -/
@[simp] theorem compiledLiteralEulerPrey_succ (n : ℕ) :
    compiledLiteralEulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ (n + 1) =
      (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          n).1 *
        (1 + h * (r -
          a * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).1 +
          s * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).2.2.1 -
          b * (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀
            u₀ n).2.2.2)) := by rfl

end CompiledLiteralTrajectory

/-- Under concrete positive Theorem 1 parameters and commensurable mesh step `h = 1` with
`N₁ = 1`, `N₂ = 3`, and `T = 2` (`maxAge τ_0max T = N₂ * h = 3` and `(2 : ℝ) * h ≤ T`), all
standing continuous and discrete hypotheses hold while the literal compiled lagged recurrence
`compiledLiteralEulerTrajectory` lags at `n = 1` and strictly underestimates `eulerPrey` at
`n = 2`. -/
theorem compiled_discreteY_lag_counterexample :
    let r : ℝ := 1
    let a : ℝ := 1
    let s : ℝ := 10
    let b : ℝ := 1
    let k : ℝ := 10
    let g : ℝ := 0.1
    let ζ : ℝ := 1
    let μ_M : ℝ := 0.1
    let ρ : ℝ := 1
    let ν : ℝ := 1
    let τ_star : ℝ := 1
    let x₀ : ℝ := 1
    let T : ℝ := 2
    let τ_0max : ℝ := 1
    let B_tilde : ℝ → ℝ := fun _ ↦ 1
    let μ_B : ℝ → ℝ := fun _ ↦ 0.1
    let u₀ : ℝ → ℝ := (Icc 0 1).indicator (fun _ ↦ 1)
    let h : ℝ := 1
    let N₁ : ℕ := 1
    let N₂ : ℕ := 3
    (0 ≤ T ∧ 0 < τ_star ∧ 0 < ζ ∧ 0 < ν ∧ 0 < ρ ∧ 0 < x₀ ∧ 0 ≤ τ_0max ∧
        IsPiecewiseSmoothOn u₀ 0 τ_0max ∧ (∀ τ, τ_0max < τ → u₀ τ = 0) ∧
        (∀ τ ∈ Icc 0 τ_0max, 0 ≤ u₀ τ) ∧ 0 < r ∧ 0 < a ∧ 0 < s ∧ 0 < b ∧ 0 < μ_M ∧
        0 ≤ k ∧ 0 ≤ g ∧ Continuous B_tilde ∧ (∀ τ ≥ 0, 0 < B_tilde τ) ∧
        (∃ B₀, ∀ τ ≥ 0, |B_tilde τ| ≤ B₀) ∧ Continuous μ_B ∧ (∀ τ ≥ 0, 0 < μ_B τ) ∧
        0 < h ∧ 0 < N₁ ∧ N₁ < N₂ ∧ (N₁ : ℝ) * h = τ_star ∧ (N₂ : ℝ) * h = maxAge τ_0max T ∧
        (2 : ℝ) * h ≤ T) ∧
      (compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          1).2.2.1 <
        discreteY1 h N₁ (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 1) ∧
      compiledLiteralEulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 2 <
        eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 2 := by
  intro r a s b k g ζ μ_M ρ ν τ_star x₀ T τ_0max B_tilde μ_B u₀ h N₁ N₂
  have hps : IsPiecewiseSmoothOn u₀ 0 τ_0max := by
    dsimp [u₀, τ_0max]
    exact IsPiecewiseSmoothOn.of_contDiffOn
      (contDiffOn_const.congr fun τ hτ ↦ indicator_of_mem hτ _)
  let U₀ : ℕ → ℝ := eulerInitPredator h N₂ u₀
  have hU0_0 : U₀ 0 = 1 := by
    dsimp [U₀, u₀, h, N₂]
    rw [eulerInitPredator_of_le 1 (by decide : 0 ≤ 3)]
    simp
  have hU0_1 : U₀ 1 = 1 := by
    dsimp [U₀, u₀, h, N₂]
    rw [eulerInitPredator_of_le 1 (by decide : 1 ≤ 3)]
    simp
  have hU0_2 : U₀ 2 = 0 := by
    dsimp [U₀, u₀, h, N₂]
    rw [eulerInitPredator_of_le 1 (by decide : 2 ≤ 3), indicator_of_notMem]
    norm_num
  have hU0_3 : U₀ 3 = 0 := by
    dsimp [U₀, u₀, h, N₂]
    rw [eulerInitPredator_of_le 1 (by decide : 3 ≤ 3), indicator_of_notMem]
    norm_num
  have hY1_0 : discreteY1 h N₁ U₀ = 1 := by
    dsimp [h, N₁]
    rw [discreteY1_apply, discreteTrap_of_lt 1 (by decide : 0 < 1) U₀]
    simp [hU0_0, hU0_1]
  have hY2_0 : discreteY2 h N₁ N₂ U₀ = 1 / 2 := by
    dsimp [h, N₁, N₂]
    rw [discreteY2_apply, discreteTrap_of_lt 1 (by decide : 1 < 3) U₀,
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp [hU0_1, hU0_2, hU0_3]
  let U₁ : ℕ → ℝ := eulerPredatorStep k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₂ x₀ U₀
  have hU1_0 : 5 < U₁ 0 := by
    dsimp [U₁, k, ζ, ν, τ_star, h, N₂, x₀]
    rw [eulerPredatorStep_zero, discreteBirth_apply, discreteTrap_of_lt 1 (by decide : 0 < 3),
      show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      hU0_0, hU0_1, hU0_2, hU0_3]
    norm_num
    have hb0 : 0 ≤ birthRate 10 1 1 1 B_tilde 1 0 :=
      birthRate_nonneg 1 1 (by norm_num) (by norm_num) (by norm_num) (by dsimp [B_tilde]; norm_num)
    have hb1 : 5 < birthRate 10 1 1 1 B_tilde 1 1 := by
      rw [birthRate_apply, smoothAdultIndicator_self]
      dsimp [B_tilde]
      norm_num
    linarith
  have hU1_1_pos : 0 < U₁ 1 := by
    dsimp [U₁, g, μ_M, ρ, ν, τ_star, h, N₂, x₀]
    rw [eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ _ (by decide : 0 + 1 ≤ 3), hU0_0, one_mul,
      deathRate_apply]
    dsimp [μ_B]
    norm_num
    have hφ : smoothJuvenileIndicator 1 1 0 < 1 := smoothJuvenileIndicator_lt_one 1 1 0
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hU1_1_lt : U₁ 1 < 1 := by
    dsimp [U₁, g, μ_M, ρ, ν, τ_star, h, N₂, x₀]
    rw [eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ _ (by decide : 0 + 1 ≤ 3), hU0_0, one_mul]
    have hd : 0 < deathRate 0.1 0.1 1 1 1 μ_B 1 ((0 : ℕ) * 1) :=
      deathRate_pos 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by dsimp [μ_B]; norm_num)
    linarith
  have hU1_2_lt : U₁ 2 < 1 := by
    dsimp [U₁, g, μ_M, ρ, ν, τ_star, h, N₂, x₀]
    rw [eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ _ (by decide : 1 + 1 ≤ 3), hU0_1, one_mul]
    have hd : 0 < deathRate 0.1 0.1 1 1 1 μ_B 1 ((1 : ℕ) * 1) :=
      deathRate_pos 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by dsimp [μ_B]; norm_num)
    linarith
  have hU1_3 : U₁ 3 = 0 := by
    dsimp [U₁, h, N₂]
    rw [eulerPredatorStep_succ_of_le _ _ _ _ _ _ _ _ _ _ (by decide : 2 + 1 ≤ 3), hU0_2, zero_mul]
  have hY1_1 : 5 / 2 < discreteY1 h N₁ U₁ := by
    dsimp [h, N₁]
    rw [discreteY1_apply, discreteTrap_of_lt 1 (by decide : 0 < 1) U₁]
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, one_mul]
    linarith
  have hY2_1 : discreteY2 h N₁ N₂ U₁ < 3 / 2 := by
    dsimp [h, N₁, N₂]
    rw [discreteY2_apply, discreteTrap_of_lt 1 (by decide : 1 < 3) U₁,
      Nat.Ico_succ_singleton, Finset.sum_singleton, hU1_3]
    linarith
  have hlit_1 :
      compiledLiteralEulerTrajectory r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 1 =
        (21 / 2, U₁, 1, 1 / 2) := by
    rw [compiledLiteralEulerTrajectory_succ, compiledLiteralEulerTrajectory_zero]
    change (x₀ * (1 + h * (r - a * x₀ + s * discreteY1 h N₁ U₀ - b * discreteY2 h N₁ N₂ U₀)),
        U₁, discreteY1 h N₁ U₀, discreteY2 h N₁ N₂ U₀) = _
    rw [hY1_0, hY2_0]
    dsimp [r, a, s, b, h, x₀]
    norm_num
  have hlit_2 :
      compiledLiteralEulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 2 =
        21 / 2 := by
    rw [compiledLiteralEulerPrey_succ, hlit_1]
    dsimp [r, a, s, b, h]
    norm_num
  have heuler_1_prey :
      eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 1 = 21 / 2 := by
    rw [eulerPrey_succ, eulerPrey_zero, eulerPredator_zero, eulerPreyStep_apply]
    change x₀ * (1 + h * (r - a * x₀ + s * discreteY1 h N₁ U₀ - b * discreteY2 h N₁ N₂ U₀)) = _
    rw [hY1_0, hY2_0]
    dsimp [r, a, s, b, h, x₀]
    norm_num
  have heuler_1_pred :
      eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 1 = U₁ := by
    rw [eulerPredator_succ, eulerPrey_zero, eulerPredator_zero]
  have heuler_2 :
      21 / 2 < eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ 2 := by
    rw [eulerPrey_succ, heuler_1_prey, heuler_1_pred, eulerPreyStep_apply]
    dsimp [r, a, s, b, h]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, hps, ?_, ?_, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, continuous_const,
      fun _ _ ↦ by dsimp [B_tilde]; norm_num, ⟨1, fun _ _ ↦ by dsimp [B_tilde]; norm_num⟩,
      continuous_const, fun _ _ ↦ by dsimp [μ_B]; norm_num, by norm_num, by decide, by decide,
      by dsimp [N₁, h, τ_star]; norm_num, ?_, by dsimp [h, T]; norm_num⟩
    · intro τ hτ
      dsimp [u₀, τ_0max] at hτ ⊢
      rw [indicator_of_notMem]
      exact fun hm ↦ not_lt_of_ge hm.2 hτ
    · intro τ hτ
      dsimp [u₀, τ_0max] at hτ ⊢
      rw [indicator_of_mem hτ]
      norm_num
    · rw [maxAge_apply]
      dsimp [N₂, h, τ_0max, T]
      norm_num
  · rw [hlit_1, heuler_1_pred]
    linarith
  · rw [hlit_2]
    exact heuler_2

end Papers.arxiv_2502_19748
