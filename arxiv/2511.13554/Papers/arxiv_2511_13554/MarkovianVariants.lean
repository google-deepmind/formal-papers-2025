module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.AppendixAKernels

/-!
# Markovian and Sum-of-Exponentials Recursions for the Hawkes iVi Scheme

This module formalizes Subsection 4.4 of Abi Jaber, Attal, and Sotnikov
(`arXiv:2511.13554`): exact equivalence between the quadratic Volterra pre-intensity sum
`quadAlphaFun` and the $\mathcal{O}(1)$ exponential recursion `expMarkovAlpha` (for both the
exponential kernel and its exponential resolvent), as well as the $\mathcal{O}(m)$ multifactor
Markovian recursion `sumExpMarkovAlpha` for sum-of-exponentials kernels (Equation (4.11)).

## Main declarations

* `Papers.«arxiv-2511.13554».stepWeight_expKernel_succ`
* `Papers.«arxiv-2511.13554».expMarkovAlpha`,
  `Papers.«arxiv-2511.13554».expMarkovAlpha_eq_quadAlpha`
* `Papers.«arxiv-2511.13554».sumExpKernel`,
  `Papers.«arxiv-2511.13554».stepWeight_sumExpKernel`,
  `Papers.«arxiv-2511.13554».sumExpFactorState`,
  `Papers.«arxiv-2511.13554».sumExpFactorState_eq_sum`,
  `Papers.«arxiv-2511.13554».sumExpMarkovAlpha`,
  `Papers.«arxiv-2511.13554».sumExpMarkovAlpha_eq_quadAlpha`

## Source correspondence

* Subsection 4.4 (Equation (4.10),
  Equation (4.11)): all declarations.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real

namespace Papers.arxiv_2511_13554

section MarkovianVariants

/-- Geometric decay of exponential weights (Equation (4.10)):
`k_{i+1}^n = exp(-b T / n) * k_i^n` for `n > 0`. -/
theorem stepWeight_expKernel_succ (b c T : ℝ) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    stepWeight (expKernel b c) T n (i + 1) =
      Real.exp (-b * T / (n : ℝ)) * stepWeight (expKernel b c) T n i := by
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsh (k : ℕ) : stepGridPt T n (k + 1) = stepGridPt T n k + T / (n : ℝ) := by
    simp only [stepGridPt_def, Nat.cast_add, Nat.cast_one]; ring
  rw [stepWeight_def, stepWeight_def, hsh (i + 1), hsh i,
    ← intervalIntegral.integral_comp_add_right (expKernel b c) (T / (n : ℝ))
      (a := stepGridPt T n i) (b := stepGridPt T n i + T / (n : ℝ)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [expKernel_def]
  rw [show -b * (s + T / (n : ℝ)) = (-b * T / (n : ℝ)) + (-b * s) by ring, Real.exp_add]; ring

/-- `O(1)`-per-step Markovian recursion for `expKernel b c` (Equation (4.10)). -/
@[nolint defsWithUnderscore]
def expMarkovAlpha {Ω : Type*} (g₀ : ℝ → ℝ) (b c T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => stepWeight g₀ T n 0
  | i + 1, ω =>
      stepWeight g₀ T n (i + 1) +
        Real.exp (-b * T / (n : ℝ)) * (expMarkovAlpha g₀ b c T n X i ω - stepWeight g₀ T n i) +
        stepWeight (expKernel b c) T n 1 * X i ω

theorem expMarkovAlpha_eq_quadAlpha {Ω : Type*} (g₀ : ℝ → ℝ) (b c T : ℝ) {n : ℕ} (hn : 0 < n)
    (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    expMarkovAlpha g₀ b c T n X i ω = quadAlphaFun g₀ (expKernel b c) T n X i ω := by
  induction i with
  | zero => simp [expMarkovAlpha, quadAlphaFun_def]
  | succ i ih =>
    simp only [expMarkovAlpha, ih, quadAlphaFun_def, add_sub_cancel_left, Finset.sum_range_succ,
      Finset.mul_sum]
    have hs : ∑ x ∈ Finset.range i,
        Real.exp (-b * T / (n : ℝ)) * (stepWeight (expKernel b c) T n (i - x) * X x ω) =
        ∑ x ∈ Finset.range i, stepWeight (expKernel b c) T n (i + 1 - x) * X x ω := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.mp hj)),
        stepWeight_expKernel_succ b c T hn (i - j), mul_assoc]
    rw [hs, Nat.add_sub_cancel_left]; ring

/-- Sum-of-exponentials Volterra kernel (Equation (4.11)):
`K(t) = ∑ k : Fin m, c k * exp (-b k * t)`. -/
@[nolint defsWithUnderscore]
def sumExpKernel {m : ℕ} (b c : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin m, expKernel (b k) (c k) t

theorem sumExpKernel_def {m : ℕ} (b c : Fin m → ℝ) (t : ℝ) :
    sumExpKernel b c t = ∑ k : Fin m, expKernel (b k) (c k) t := by
  unfold sumExpKernel; rfl

theorem stepWeight_sumExpKernel {m : ℕ} (b c : Fin m → ℝ) (T : ℝ) (n j : ℕ) :
    stepWeight (sumExpKernel b c) T n j =
      ∑ k : Fin m, stepWeight (expKernel (b k) (c k)) T n j := by
  simp only [stepWeight_def, sumExpKernel_def, expKernel_def]
  exact intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- `m`-dimensional Markovian factor state `S_i^n(k)` for `sumExpKernel`. -/
@[nolint defsWithUnderscore]
def sumExpFactorState {m : ℕ} {Ω : Type*} (b c : Fin m → ℝ) (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) :
    ℕ → Ω → (Fin m → ℝ)
  | 0, _, _ => 0
  | i + 1, ω, k =>
      Real.exp (-b k * T / (n : ℝ)) * sumExpFactorState b c T n X i ω k +
        stepWeight (expKernel (b k) (c k)) T n 1 * X i ω

theorem sumExpFactorState_eq_sum {m : ℕ} {Ω : Type*} (b c : Fin m → ℝ) (T : ℝ) {n : ℕ}
    (hn : 0 < n) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) (k : Fin m) :
    sumExpFactorState b c T n X i ω k =
      ∑ j ∈ Finset.range i, stepWeight (expKernel (b k) (c k)) T n (i - j) * X j ω := by
  induction i with
  | zero => simp [sumExpFactorState]
  | succ i ih =>
    simp only [sumExpFactorState, ih, Finset.sum_range_succ, Finset.mul_sum,
      Nat.add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.mp hj)),
      stepWeight_expKernel_succ (b k) (c k) T hn (i - j), mul_assoc]

/-- `O(m)`-per-step Markovian recursion for `sumExpKernel` (Equation (4.11)). -/
@[nolint defsWithUnderscore]
def sumExpMarkovAlpha {m : ℕ} {Ω : Type*} (g₀ : ℝ → ℝ) (b c : Fin m → ℝ) (T : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  stepWeight g₀ T n i + ∑ k : Fin m, sumExpFactorState b c T n X i ω k

theorem sumExpMarkovAlpha_eq_quadAlpha {m : ℕ} {Ω : Type*} (g₀ : ℝ → ℝ) (b c : Fin m → ℝ) (T : ℝ)
    {n : ℕ} (hn : 0 < n) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    sumExpMarkovAlpha g₀ b c T n X i ω = quadAlphaFun g₀ (sumExpKernel b c) T n X i ω := by
  simp only [sumExpMarkovAlpha, quadAlphaFun_def, stepWeight_sumExpKernel, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ sumExpFactorState_eq_sum b c T hn X i ω k

end MarkovianVariants

end Papers.arxiv_2511_13554
