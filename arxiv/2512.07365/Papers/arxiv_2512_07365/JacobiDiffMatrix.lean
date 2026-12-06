module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07365.JacobiWFunctions

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Explicit Differentiation Matrix for Jacobi W-Functions

Formalizes Section 2 of Arieh Iserles, *On semi-separability and differentiation matrices*
(`arXiv:2512.07365v1`), deriving closed-form Gamma, Pochhammer, and factorial representations for
the pre-differentiation matrix `jacobiPreDiffMatrix` (`𝒟̃`) and differentiation matrix
`jacobiDiffMatrix` (`𝒟`) of the Jacobi W-functions on `(-1, 1)` for `0 < α` and `0 < β`.

## Main declarations

* `Papers.arxiv_2512_07365.jacobiPoly_three_term_iserles`,
  `Papers.arxiv_2512_07365.jacobiPoly_param_shift_beta_all`,
  `Papers.arxiv_2512_07365.jacobiPoly_param_shift_alpha_all`: cleared three-term recurrence and
  `α`/`β` parameter-shift identities for all `n : ℕ` (with `P_{-1} ≡ 0`).
* `Papers.arxiv_2512_07365.jacobiShiftedIntegralT`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralT_def`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralS`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralS_def`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralT_eq`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralS_eq_neg_one_pow_mul`,
  `Papers.arxiv_2512_07365.jacobiShiftedIntegralS_eq`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_apply_zero_of_pos`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_apply_zero`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_apply_zero_pochhammer`: shifted Jacobi weight
  integrals `𝔱_m^{(α, β)}` and `𝔰_m^{(α, β)}`, Gamma closed forms, and initial column
  `𝒟̃_{m, 0}`.
* `Papers.arxiv_2512_07365.jacobiBilateralC`, `Papers.arxiv_2512_07365.jacobiBilateralC_def`,
  `Papers.arxiv_2512_07365.jacobiBilateralD`, `Papers.arxiv_2512_07365.jacobiBilateralD_def`,
  `Papers.arxiv_2512_07365.jacobiBilateralE`, `Papers.arxiv_2512_07365.jacobiBilateralE_def`,
  `Papers.arxiv_2512_07365.jacobiBilateralE_pos`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_bilateral_recurrence`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_eq_of_gt`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_eq_pochhammer_of_gt`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_eq_of_lt`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_self_eq_zero_of_even`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_self_eq_zero_of_even`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_natCast_eq_of_lt`: bilateral recurrence for `𝒟̃`,
  explicit off-diagonal formulas for `𝒟̃` and `𝒟`, ultraspherical even-parity vanishing, and
  factorial specialization for positive integer parameters.
* `Papers.arxiv_2512_07365.jacobiKappa_one_one_two`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_one_one_bilateral_ne`,
  `Papers.arxiv_2512_07365.jacobiPreDiffMatrix_one_two_two_one`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_one_one_zero_one`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_one_two_one_two`,
  `Papers.arxiv_2512_07365.jacobiDiffMatrix_one_two_one_two_ne_paper`: concrete benchmark
  evaluations and witnesses on `(α, β) = (1, 1)` and `(α, β) = (1, 2)`.

## Source correspondence

* `SemiSeparability_paper.tex` (`arXiv:2512.07365v1`, Section 2,
  lines 156–167 and 190–317):
  - Lines 156–167 and 190–197:
    `jacobiPoly_three_term_iserles`, `jacobiPoly_param_shift_beta_all`,
    `jacobiPoly_param_shift_alpha_all`.
  - Lines 201–260 (`Eq. (2.7)`, Lemma 2.1 / `Eq. (2.8)`):
    `jacobiShiftedIntegralT` through `jacobiPreDiffMatrix_apply_zero_pochhammer`.
  - Lines 261–317 (`Eq. (2.10)`, and lines 309–317):
    `jacobiBilateralC` through `jacobiDiffMatrix_natCast_eq_of_lt`.

## Formalization Notes

Four display/statement discrepancies in Section 2 of `arXiv:2512.07365v1` are repaired and
witnessed on concrete parameters `0 < α, β`:

1. `Eq. (2.2)` (line 154) omits the factor `n!` in the numerator inside the square root (compare
   DLMF Table 18.3.1 cited on line 156); repaired in `jacobiKappa_eq_gamma` and witnessed at
   `(α, β, n) = (1, 1, 2)` in `jacobiKappa_one_one_two`.
2. `Eq. (2.10)` (line 278) writes `c_m 𝒟_{m - 1, n}` on the right-hand side in place of
   `c_m 𝒟̃_{m - 1, n}` (derived on line 273); repaired in
   `jacobiPreDiffMatrix_bilateral_recurrence` and witnessed at `(α, β, m, n) = (1, 1, 2, 0)` in
   `jacobiPreDiffMatrix_one_one_bilateral_ne`.
3. Lines 302–305 (proof of Theorem 2.2) swap `m` and `n` in the formula for `𝒟̃_{m, n}`
   (`m ≥ n + 1`) and place `-(-1)^{n - m} Γ(n + α + 1) Γ(m + β + 1)` inside the denominator;
   repaired in `jacobiPreDiffMatrix_eq_of_gt` and `jacobiPreDiffMatrix_eq_pochhammer_of_gt`, and
   witnessed at `(α, β, m, n) = (1, 2, 2, 1)` in `jacobiPreDiffMatrix_one_two_two_one`.
4. Theorem 2.2 (`Eq. (2.11)`, lines 291–296) and its integer-parameter specialization (lines
   312–316) omit the minus sign from skew-symmetry `𝒟_{m, n} = -𝒟_{n, m}` when passing from
   `m ≥ n + 1` to `m ≤ n - 1`, and carry `1 / m!` in place of `√(n! / m!)` due to the omitted
   factorials in `Eq. (2.2)`; repaired in `jacobiDiffMatrix_eq_of_lt` and
   `jacobiDiffMatrix_natCast_eq_of_lt`, and witnessed in `jacobiDiffMatrix_one_one_zero_one` and
   `jacobiDiffMatrix_one_two_one_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_07365

open MeasureTheory Polynomial Set
open scoped Matrix Nat

section RecurrenceIdentities

/-- Cleared three-term recurrence relation for classical Jacobi polynomials evaluated at any
`x : ℝ`, valid for all `α β : ℝ` and all `n : ℕ` (with `P_{-1} ≡ 0` at `n = 0`). -/
theorem jacobiPoly_three_term_iserles (α β x : ℝ) (n : ℕ) :
    2 * ((n : ℝ) + 1) * ((n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β) *
        (jacobiPoly ℝ α β (n + 1)).eval x -
      (α ^ 2 - β ^ 2) * (2 * (n : ℝ) + α + β + 1) * (jacobiPoly ℝ α β n).eval x +
      2 * ((n : ℝ) + α) * ((n : ℝ) + β) * (2 * (n : ℝ) + α + β + 2) *
        (if n = 0 then 0 else (jacobiPoly ℝ α β (n - 1)).eval x) =
      (2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2) *
        x * (jacobiPoly ℝ α β n).eval x := by
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_zero, add_zero, jacobiPoly_zero,
      jacobiPoly_one, eval_one, eval_add, eval_mul, eval_C, eval_X]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg (eval x) (jacobiPoly_three_term_cleared ℝ α β k)
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X] at h
    push_cast at h ⊢
    linear_combination h

/-- Cleared `β`-parameter-shift identity
`(2n + α + β) P_n^{(α, β - 1)}(x) = (n + α + β) P_n^{(α, β)}(x) + (n + α) P_{n - 1}^{(α, β)}(x)`
for all `α β x : ℝ` and all `n : ℕ` (with `P_{-1} ≡ 0` at `n = 0`). -/
theorem jacobiPoly_param_shift_beta_all (α β x : ℝ) (n : ℕ) :
    (2 * (n : ℝ) + α + β) * (jacobiPoly ℝ α (β - 1) n).eval x =
      ((n : ℝ) + α + β) * (jacobiPoly ℝ α β n).eval x +
        ((n : ℝ) + α) * (if n = 0 then 0 else (jacobiPoly ℝ α β (n - 1)).eval x) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg (eval x) (jacobiPoly_param_shift_beta_cleared ℝ α β k)
    simp only [eval_add, eval_mul, eval_C] at h
    push_cast at h ⊢
    linear_combination h

/-- Cleared `α`-parameter-shift identity
`(2n + α + β) P_n^{(α - 1, β)}(x) = (n + α + β) P_n^{(α, β)}(x) - (n + β) P_{n - 1}^{(α, β)}(x)`
for all `α β x : ℝ` and all `n : ℕ` (with `P_{-1} ≡ 0` at `n = 0`). -/
theorem jacobiPoly_param_shift_alpha_all (α β x : ℝ) (n : ℕ) :
    (2 * (n : ℝ) + α + β) * (jacobiPoly ℝ (α - 1) β n).eval x =
      ((n : ℝ) + α + β) * (jacobiPoly ℝ α β n).eval x -
        ((n : ℝ) + β) * (if n = 0 then 0 else (jacobiPoly ℝ α β (n - 1)).eval x) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg (eval x) (jacobiPoly_param_shift_alpha_cleared ℝ α β k)
    simp only [eval_sub, eval_mul, eval_C] at h
    push_cast at h ⊢
    linear_combination h

end RecurrenceIdentities

section ShiftedIntegralsAndInitialColumn

private lemma gamma_mul_ascPochhammer_eval {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma x * (ascPochhammer ℝ n).eval x = Real.Gamma (x + (n : ℝ)) := by
  have hne : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← Real.Gamma_add_nat_div_Gamma_eq x hne,
    mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']

private lemma intervalIntegrable_jacobiWeight_mul_cont {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    IntervalIntegrable (fun x ↦ jacobiWeight α β x * f x) volume (-1) 1 :=
  (intervalIntegrable_jacobiWeight_mul hα hβ hf).congr fun x _ ↦ by rw [jacobiWeight_def]

/-- Shifted-`α` Jacobi weight integral
`𝔱_m^{(α, β)} = ∫ x in (-1)..1, w_{α - 1, β}(x) * P_m^{(α, β)}(x)`. -/
@[nolint defsWithUnderscore]
def jacobiShiftedIntegralT (α β : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β m).eval x

/-- Definitional integral formula for `jacobiShiftedIntegralT`. -/
theorem jacobiShiftedIntegralT_def (α β : ℝ) (m : ℕ) :
    jacobiShiftedIntegralT α β m =
      ∫ x in (-1 : ℝ)..1, jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β m).eval x :=
  (rfl)

/-- Shifted-`β` Jacobi weight integral
`𝔰_m^{(α, β)} = ∫ x in (-1)..1, w_{α, β - 1}(x) * P_m^{(α, β)}(x)`. -/
@[nolint defsWithUnderscore]
def jacobiShiftedIntegralS (α β : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 1) x * (jacobiPoly ℝ α β m).eval x

/-- Definitional integral formula for `jacobiShiftedIntegralS`. -/
theorem jacobiShiftedIntegralS_def (α β : ℝ) (m : ℕ) :
    jacobiShiftedIntegralS α β m =
      ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 1) x * (jacobiPoly ℝ α β m).eval x :=
  (rfl)

/-- Closed-form Gamma formula for the shifted-`α` Jacobi weight integral `jacobiShiftedIntegralT`
for all `0 < α`, `0 < β`, and `m : ℕ`:
`𝔱_m^{(α, β)} = 2^{α + β} * Γ(α) * Γ(m + β + 1) / Γ(m + α + β + 1)`. -/
theorem jacobiShiftedIntegralT_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiShiftedIntegralT α β m =
      2 ^ (α + β) *
        (Real.Gamma α * Real.Gamma ((m : ℝ) + β + 1) /
          Real.Gamma ((m : ℝ) + α + β + 1)) := by
  induction m with
  | zero =>
    have h0 : jacobiShiftedIntegralT α β 0 = jacobiNormSq (α - 1) β 0 := by
      rw [jacobiShiftedIntegralT_def, jacobiNormSq_def]
      simp [jacobiPoly_zero]
    rw [h0, jacobiNormSq_eq (by linarith) (by linarith) 0 (Or.inr (by linarith))]
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hpow : (α - 1) + β + 1 = α + β := by ring
    have hα1 : (α - 1) + 1 = α := by ring
    have hΓ : (α + β) * Real.Gamma (α + β) = Real.Gamma (α + β + 1) :=
      (Real.Gamma_add_one (by linarith)).symm
    have hne1 : α + β ≠ 0 := by linarith
    have hne2 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hpow, hα1, ← hΓ]
    field_simp [hne1, hne2]
  | succ k ih =>
    have horth : ∫ x in (-1 : ℝ)..1,
        jacobiWeight (α - 1) β x * (jacobiPoly ℝ (α - 1) β (k + 1)).eval x = 0 := by
      have h := integral_jacobiPoly_mul_eq_zero (α := α - 1) (β := β)
        (by linarith) (by linarith) (Nat.succ_ne_zero k)
      rw [← h]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [jacobiWeight_def, jacobiPoly_zero]
    have hshift : ∀ x : ℝ,
        ((k : ℝ) + 1 + α + β) *
            (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β (k + 1)).eval x) -
          ((k : ℝ) + 1 + β) *
            (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β k).eval x) =
          (2 * ((k : ℝ) + 1) + α + β) *
            (jacobiWeight (α - 1) β x * (jacobiPoly ℝ (α - 1) β (k + 1)).eval x) := fun x ↦ by
      have hp := jacobiPoly_param_shift_alpha_all α β x (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        at hp
      linear_combination -jacobiWeight (α - 1) β x * hp
    have hint1 : IntervalIntegrable
        (fun x ↦ ((k : ℝ) + 1 + α + β) *
          (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β (k + 1)).eval x)) volume (-1) 1 :=
      (intervalIntegrable_jacobiWeight_mul_cont (by linarith) (by linarith)
        (jacobiPoly ℝ α β (k + 1)).continuous.continuousOn).const_mul _
    have hint2 : IntervalIntegrable
        (fun x ↦ ((k : ℝ) + 1 + β) *
          (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β k).eval x)) volume (-1) 1 :=
      (intervalIntegrable_jacobiWeight_mul_cont (by linarith) (by linarith)
        (jacobiPoly ℝ α β k).continuous.continuousOn).const_mul _
    have hrec : ((k : ℝ) + 1 + α + β) * jacobiShiftedIntegralT α β (k + 1) =
        ((k : ℝ) + 1 + β) * jacobiShiftedIntegralT α β k := by
      have hsub := intervalIntegral.integral_congr (μ := volume) (a := (-1 : ℝ)) (b := 1)
        fun x _ ↦ hshift x
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, horth, mul_zero,
        ← jacobiShiftedIntegralT_def, ← jacobiShiftedIntegralT_def] at hsub
      linarith
    have hden : (k : ℝ) + 1 + α + β ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓ1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + β + 1) =
        ((k : ℝ) + 1 + β) * Real.Gamma ((k : ℝ) + β + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + β + 1 = ((k : ℝ) + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      ring
    have hΓ2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 1) =
        ((k : ℝ) + 1 + α + β) * Real.Gamma ((k : ℝ) + α + β + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + α + β + 1 = ((k : ℝ) + α + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      ring
    have hΓne : Real.Gamma ((k : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    apply mul_left_cancel₀ hden
    rw [hrec, ih, hΓ1, hΓ2]
    field_simp [hden, hΓne]

/-- Reflection symmetry `𝔰_m^{(α, β)} = (-1)^m * 𝔱_m^{(β, α)}` relating the two shifted Jacobi
weight integrals via `x ↦ -x` and `P_m^{(α, β)}(-x) = (-1)^m P_m^{(β, α)}(x)`. -/
theorem jacobiShiftedIntegralS_eq_neg_one_pow_mul (α β : ℝ) (m : ℕ) :
    jacobiShiftedIntegralS α β m = (-1 : ℝ) ^ m * jacobiShiftedIntegralT β α m := by
  rw [jacobiShiftedIntegralS_def, jacobiShiftedIntegralT_def,
    ← intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x ↦ jacobiWeight α (β - 1) x * (jacobiPoly ℝ α β m).eval x)
  rw [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [jacobiWeight_def, jacobiWeight_def, jacobiPoly_eval_neg]
  simp only [sub_neg_eq_add]
  rw [show 1 + -x = 1 - x by ring]
  ring

/-- Closed-form Gamma formula for the shifted-`β` Jacobi weight integral `jacobiShiftedIntegralS`
for all `0 < α`, `0 < β`, and `m : ℕ`:
`𝔰_m^{(α, β)} = (-1)^m * 2^{α + β} * Γ(m + α + 1) * Γ(β) / Γ(m + α + β + 1)`. -/
theorem jacobiShiftedIntegralS_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiShiftedIntegralS α β m =
      (-1 : ℝ) ^ m * 2 ^ (α + β) *
        (Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma β /
          Real.Gamma ((m : ℝ) + α + β + 1)) := by
  rw [jacobiShiftedIntegralS_eq_neg_one_pow_mul, jacobiShiftedIntegralT_eq hβ hα m,
    add_comm β α, show (m : ℝ) + β + α + 1 = (m : ℝ) + α + β + 1 by ring]
  ring

/-- Decomposition `𝒟̃_{m, 0} = (α / 2) * 𝔱_m^{(α, β)} - (β / 2) * 𝔰_m^{(α, β)}` of the initial
column of `jacobiPreDiffMatrix α β` for `0 < α`, `0 < β`, and `1 ≤ m`. -/
theorem jacobiPreDiffMatrix_apply_zero_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) :
    jacobiPreDiffMatrix α β m 0 =
      (α / 2) * jacobiShiftedIntegralT α β m - (β / 2) * jacobiShiftedIntegralS α β m := by
  have hlt : ¬ m < 0 := Nat.not_lt_zero m
  have hne : m ≠ 0 := by omega
  rw [jacobiPreDiffMatrix_def, diffMatrixOn_jacobiPreWFunction_eq hα hβ m 0,
    ite_eq_right hlt, ite_eq_right hne, jacobiShiftedIntegralT_def, jacobiShiftedIntegralS_def]
  have hae : (fun x ↦ deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β 0).eval x) =ᵐ[volume.restrict (uIoc (-1 : ℝ) 1)]
      fun x ↦ (-α * (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β m).eval x)) +
        β * (jacobiWeight α (β - 1) x * (jacobiPoly ℝ α β m).eval x) := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [deriv_jacobiWeight α β hx, jacobiPoly_zero, eval_one, mul_one]
    ring
  have hint1 : IntervalIntegrable
      (fun x ↦ -α * (jacobiWeight (α - 1) β x * (jacobiPoly ℝ α β m).eval x)) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul_cont (by linarith) (by linarith)
      (jacobiPoly ℝ α β m).continuous.continuousOn).const_mul (-α)
  have hint2 : IntervalIntegrable
      (fun x ↦ β * (jacobiWeight α (β - 1) x * (jacobiPoly ℝ α β m).eval x)) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul_cont (by linarith) (by linarith)
      (jacobiPoly ℝ α β m).continuous.continuousOn).const_mul β
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae),
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Decomposition `𝒟̃_{m, 0} = (α / 2) * 𝔱_m^{(α, β)} - (β / 2) * 𝔰_m^{(α, β)}` of the initial
column of `jacobiPreDiffMatrix α β` for all `0 < α`, `0 < β`, and `m : ℕ` (including `m = 0`). -/
theorem jacobiPreDiffMatrix_apply_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiPreDiffMatrix α β m 0 =
      (α / 2) * jacobiShiftedIntegralT α β m - (β / 2) * jacobiShiftedIntegralS α β m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [jacobiPreDiffMatrix_diag hα hβ 0, jacobiShiftedIntegralT_eq hα hβ 0,
      jacobiShiftedIntegralS_eq hα hβ 0]
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul]
    rw [Real.Gamma_add_one hα.ne', Real.Gamma_add_one hβ.ne']
    ring
  · exact jacobiPreDiffMatrix_apply_zero_of_pos hα hβ (Nat.pos_of_ne_zero hm0)

/-- Closed-form Pochhammer formula for every entry `𝒟̃_{m, 0}` (`m : ℕ`) in column zero of
`jacobiPreDiffMatrix α β` when `0 < α` and `0 < β`. -/
theorem jacobiPreDiffMatrix_apply_zero_pochhammer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    jacobiPreDiffMatrix α β m 0 =
      2 ^ (α + β - 1) *
        (Real.Gamma (α + 1) * Real.Gamma (β + 1) /
          Real.Gamma (α + β + (m : ℝ) + 1)) *
        ((ascPochhammer ℝ m).eval (β + 1) -
          (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (α + 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [jacobiPreDiffMatrix_diag hα hβ 0]; simp
  · rw [jacobiPreDiffMatrix_apply_zero_of_pos hα hβ (Nat.pos_of_ne_zero hm0),
      jacobiShiftedIntegralT_eq hα hβ m, jacobiShiftedIntegralS_eq hα hβ m]
    have hpow : (2 : ℝ) ^ (α + β) = 2 * 2 ^ (α + β - 1) := by
      conv_lhs => rw [show α + β = 1 + (α + β - 1) by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hΓα : α * Real.Gamma α = Real.Gamma (α + 1) := (Real.Gamma_add_one hα.ne').symm
    have hΓβ : β * Real.Gamma β = Real.Gamma (β + 1) := (Real.Gamma_add_one hβ.ne').symm
    have hpβ : Real.Gamma ((m : ℝ) + β + 1) =
        Real.Gamma (β + 1) * (ascPochhammer ℝ m).eval (β + 1) := by
      rw [show (m : ℝ) + β + 1 = (β + 1) + (m : ℝ) by ring,
        ← gamma_mul_ascPochhammer_eval (by linarith) m]
    have hpα : Real.Gamma ((m : ℝ) + α + 1) =
        Real.Gamma (α + 1) * (ascPochhammer ℝ m).eval (α + 1) := by
      rw [show (m : ℝ) + α + 1 = (α + 1) + (m : ℝ) by ring,
        ← gamma_mul_ascPochhammer_eval (by linarith) m]
    rw [hpow, hpβ, hpα, show (m : ℝ) + α + β + 1 = α + β + (m : ℝ) + 1 by ring]
    linear_combination
      (2 ^ (α + β - 1) * Real.Gamma (β + 1) * (ascPochhammer ℝ m).eval (β + 1) /
        Real.Gamma (α + β + (m : ℝ) + 1)) * hΓα -
      ((-1 : ℝ) ^ m * 2 ^ (α + β - 1) * Real.Gamma (α + 1) * (ascPochhammer ℝ m).eval (α + 1) /
        Real.Gamma (α + β + (m : ℝ) + 1)) * hΓβ

end ShiftedIntegralsAndInitialColumn

section BilateralRecurrenceAndClosedForm

/-- Lower bilateral recurrence coefficient
`c_n = (n + α)(n + β) / ((2n + α + β)(2n + α + β + 1))` for `jacobiPreDiffMatrix`. -/
@[nolint defsWithUnderscore]
def jacobiBilateralC (α β : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + α) * ((n : ℝ) + β) /
    ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 1))

/-- Definitional formula for `jacobiBilateralC`. -/
theorem jacobiBilateralC_def (α β : ℝ) (n : ℕ) :
    jacobiBilateralC α β n =
      ((n : ℝ) + α) * ((n : ℝ) + β) /
        ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 1)) :=
  (rfl)

/-- Diagonal bilateral recurrence coefficient
`d_n = -((α^2 - β^2) / 2) * (1 / ((2n + α + β)(2n + α + β + 2)))` for `jacobiPreDiffMatrix`. -/
@[nolint defsWithUnderscore]
def jacobiBilateralD (α β : ℝ) (n : ℕ) : ℝ :=
  -(α ^ 2 - β ^ 2) / 2 *
    (1 / ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2)))

/-- Definitional formula for `jacobiBilateralD`. -/
theorem jacobiBilateralD_def (α β : ℝ) (n : ℕ) :
    jacobiBilateralD α β n =
      -(α ^ 2 - β ^ 2) / 2 *
        (1 / ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2))) :=
  (rfl)

/-- Upper bilateral recurrence coefficient
`e_n = (n + 1)(n + α + β + 1) / ((2n + α + β + 1)(2n + α + β + 2))` for `jacobiPreDiffMatrix`. -/
@[nolint defsWithUnderscore]
def jacobiBilateralE (α β : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((n : ℝ) + α + β + 1) /
    ((2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2))

/-- Definitional formula for `jacobiBilateralE`. -/
theorem jacobiBilateralE_def (α β : ℝ) (n : ℕ) :
    jacobiBilateralE α β n =
      ((n : ℝ) + 1) * ((n : ℝ) + α + β + 1) /
        ((2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2)) :=
  (rfl)

/-- Strict positivity `0 < jacobiBilateralE α β n` for all `0 < α`, `0 < β`, and `n : ℕ`. -/
theorem jacobiBilateralE_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    0 < jacobiBilateralE α β n := by
  rw [jacobiBilateralE_def]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma integral_deriv_jacobiWeight_mul_sq_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
      deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β m).eval x = 0 := by
  let P := jacobiPoly ℝ α β m
  let F : ℝ → ℝ := fun x ↦ jacobiWeight α β x * P.eval x * P.eval x
  have hw_cont : ContinuousOn (jacobiWeight α β) (Icc (-1 : ℝ) 1) := by
    have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β := by
      ext x; exact jacobiWeight_def α β x
    rw [hfun]
    exact ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ.le)
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    (hw_cont.mul P.continuous.continuousOn).mul P.continuous.continuousOn
  have hF_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (deriv (jacobiWeight α β) x * P.eval x * P.eval x +
        2 * (jacobiWeight α β x * P.derivative.eval x * P.eval x)) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hwd : DifferentiableAt ℝ (jacobiWeight α β) x := by
      have hfun : jacobiWeight α β = fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β := by
        ext t; exact jacobiWeight_def α β t
      rw [hfun]
      exact (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).rpow_const
        (Or.inl h1x.ne')).mul
        (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).rpow_const (Or.inl hx1.ne'))
    refine ((hwd.hasDerivAt.mul (P.hasDerivAt x)).mul (P.hasDerivAt x)).congr_deriv ?_
    dsimp only [Pi.mul_apply]; ring
  have hint1 : IntervalIntegrable
      (fun x ↦ deriv (jacobiWeight α β) x * P.eval x * P.eval x) volume (-1) 1 := by
    have hp : ContinuousOn (fun x ↦ P.eval x * P.eval x) (uIcc (-1 : ℝ) 1) :=
      (P.continuous.mul P.continuous).continuousOn
    exact ((intervalIntegrable_deriv_jacobiWeight hα hβ).mul_continuousOn hp).congr fun _ _ ↦
      by ring
  have hint2 : IntervalIntegrable
      (fun x ↦ 2 * (jacobiWeight α β x * P.derivative.eval x * P.eval x)) volume (-1) 1 :=
    ((hw_cont.mul P.derivative.continuous.continuousOn).mul
      P.continuous.continuousOn).intervalIntegrable_of_Icc (by norm_num) |>.const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF_cont
    hF_deriv (hint1.add hint2)
  have hF1 : F 1 = 0 := by
    simp [F, jacobiWeight_def, Real.zero_rpow hα.ne']
  have hFm1 : F (-1) = 0 := by
    simp [F, jacobiWeight_def, Real.zero_rpow hβ.ne']
  have horth : ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * P.derivative.eval x * P.eval x = 0 := by
    have hdeg : P.derivative.degree < (m : WithBot ℕ) := by
      rcases eq_or_ne P 0 with hP0 | hP0
      · rw [hP0, derivative_zero, degree_zero]; exact WithBot.bot_lt_coe m
      · exact (degree_derivative_lt hP0).trans_le (degree_jacobiPoly_le ℝ α β m)
    have h0 := integral_jacobiWeight_mul_poly_eq_zero (α := α) (β := β)
      (by linarith) (by linarith) m hdeg
    rw [← h0]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [jacobiWeight_def]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, horth,
    mul_zero, add_zero, hF1, hFm1, sub_zero] at hftc
  exact hftc

private lemma jacobiPreDiffMatrix_eq_neg_half_integral_of_le {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {m k : ℕ} (hkm : k ≤ m) :
    jacobiPreDiffMatrix α β m k =
      -(1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
        deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
          (jacobiPoly ℝ α β k).eval x := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · rw [jacobiPreDiffMatrix_diag hα hβ k, integral_deriv_jacobiWeight_mul_sq_eq_zero hα hβ k,
      mul_zero]
  · rw [jacobiPreDiffMatrix_def, diffMatrixOn_jacobiPreWFunction_eq hα hβ m k,
      ite_eq_right (by omega : ¬ m < k), ite_eq_right (by omega : m ≠ k)]

private lemma jacobiBilateral_poly_eval {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) (x : ℝ) :
    jacobiBilateralC α β k * (if k = 0 then 0 else (jacobiPoly ℝ α β (k - 1)).eval x) +
      jacobiBilateralD α β k * (jacobiPoly ℝ α β k).eval x +
      jacobiBilateralE α β k * (jacobiPoly ℝ α β (k + 1)).eval x =
      (1 / 2 : ℝ) * x * (jacobiPoly ℝ α β k).eval x := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0 : 2 * (k : ℝ) + α + β ≠ 0 := by linarith
  have hd1 : 2 * (k : ℝ) + α + β + 1 ≠ 0 := by linarith
  have hd2 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
  have hrec := jacobiPoly_three_term_iserles α β x k
  rw [jacobiBilateralC_def, jacobiBilateralD_def, jacobiBilateralE_def]
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℝ)) hd0) hd1) hd2)
  field_simp [hd0, hd1, hd2]
  linear_combination hrec

private lemma intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (c : ℝ) (P Q : ℝ[X]) :
    IntervalIntegrable
      (fun x ↦ -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x * P.eval x * (c * Q.eval x))
      volume (-1) 1 := by
  have hcont : Continuous (fun x ↦ -(1 / 2 : ℝ) * P.eval x * (c * Q.eval x)) :=
    ((continuous_const (y := -(1 / 2 : ℝ))).mul P.continuous).mul
      ((continuous_const (y := c)).mul Q.continuous)
  exact ((intervalIntegrable_deriv_jacobiWeight hα hβ).mul_continuousOn
    hcont.continuousOn).congr fun _ _ ↦ by ring

private lemma jacobiBilateral_col_eq_quarter_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : n + 1 ≤ m) :
    jacobiBilateralC α β n * (if n = 0 then 0 else jacobiPreDiffMatrix α β m (n - 1)) +
      jacobiBilateralD α β n * jacobiPreDiffMatrix α β m n +
      jacobiBilateralE α β n * jacobiPreDiffMatrix α β m (n + 1) =
    -(1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1,
      deriv (jacobiWeight α β) x * (x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β n).eval x) := by
  have hc_term : jacobiBilateralC α β n *
      (if n = 0 then 0 else jacobiPreDiffMatrix α β m (n - 1)) =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β m).eval x *
        (jacobiBilateralC α β n *
          (if n = 0 then 0 else (jacobiPoly ℝ α β (n - 1)).eval x)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte]
      rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ (by omega : n - 1 ≤ m),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hd_term : jacobiBilateralD α β n * jacobiPreDiffMatrix α β m n =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β m).eval x *
        (jacobiBilateralD α β n * (jacobiPoly ℝ α β n).eval x) := by
    rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ (by omega : n ≤ m),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have he_term : jacobiBilateralE α β n * jacobiPreDiffMatrix α β m (n + 1) =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β m).eval x *
        (jacobiBilateralE α β n * (jacobiPoly ℝ α β (n + 1)).eval x) := by
    rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ hmn,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hint_c : IntervalIntegrable
      (fun x ↦ -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
        (jacobiBilateralC α β n *
          (if n = 0 then 0 else (jacobiPoly ℝ α β (n - 1)).eval x))) volume (-1) 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte]
      exact intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
        (jacobiBilateralC α β n) (jacobiPoly ℝ α β m) (jacobiPoly ℝ α β (n - 1))
  have hint_d := intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
    (jacobiBilateralD α β n) (jacobiPoly ℝ α β m) (jacobiPoly ℝ α β n)
  have hint_e := intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
    (jacobiBilateralE α β n) (jacobiPoly ℝ α β m) (jacobiPoly ℝ α β (n + 1))
  rw [hc_term, hd_term, he_term, ← intervalIntegral.integral_add hint_c hint_d,
    ← intervalIntegral.integral_add (hint_c.add hint_d) hint_e,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  linear_combination
    -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β m).eval x *
      jacobiBilateral_poly_eval hα hβ n x

private lemma jacobiBilateral_row_eq_quarter_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : n + 1 ≤ m) :
    jacobiBilateralC α β m * jacobiPreDiffMatrix α β (m - 1) n +
      jacobiBilateralD α β m * jacobiPreDiffMatrix α β m n +
      jacobiBilateralE α β m * jacobiPreDiffMatrix α β (m + 1) n =
    -(1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1,
      deriv (jacobiWeight α β) x * (x * (jacobiPoly ℝ α β m).eval x *
        (jacobiPoly ℝ α β n).eval x) := by
  have hm0 : m ≠ 0 := by omega
  have hc_term : jacobiBilateralC α β m * jacobiPreDiffMatrix α β (m - 1) n =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β n).eval x *
        (jacobiBilateralC α β m * (jacobiPoly ℝ α β (m - 1)).eval x) := by
    rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ (by omega : n ≤ m - 1),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hd_term : jacobiBilateralD α β m * jacobiPreDiffMatrix α β m n =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β n).eval x *
        (jacobiBilateralD α β m * (jacobiPoly ℝ α β m).eval x) := by
    rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ (by omega : n ≤ m),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have he_term : jacobiBilateralE α β m * jacobiPreDiffMatrix α β (m + 1) n =
      ∫ x in (-1 : ℝ)..1, -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x *
        (jacobiPoly ℝ α β n).eval x *
        (jacobiBilateralE α β m * (jacobiPoly ℝ α β (m + 1)).eval x) := by
    rw [jacobiPreDiffMatrix_eq_neg_half_integral_of_le hα hβ (by omega : n ≤ m + 1),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hint_c := intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
    (jacobiBilateralC α β m) (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β (m - 1))
  have hint_d := intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
    (jacobiBilateralD α β m) (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β m)
  have hint_e := intervalIntegrable_neg_half_deriv_jacobiWeight_mul_poly hα hβ
    (jacobiBilateralE α β m) (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β (m + 1))
  rw [hc_term, hd_term, he_term, ← intervalIntegral.integral_add hint_c hint_d,
    ← intervalIntegral.integral_add (hint_c.add hint_d) hint_e,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hp := jacobiBilateral_poly_eval hα hβ m x
  rw [ite_eq_right hm0] at hp
  linear_combination
    -(1 / 2 : ℝ) * deriv (jacobiWeight α β) x * (jacobiPoly ℝ α β n).eval x * hp

/-- Bilateral five-point recurrence relation for the Jacobi pre-differentiation matrix
`jacobiPreDiffMatrix α β` for all `0 < α`, `0 < β`, and `n + 1 ≤ m` (with `𝒟̃_{m, -1} = 0` at
`n = 0`). -/
theorem jacobiPreDiffMatrix_bilateral_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : n + 1 ≤ m) :
    jacobiBilateralC α β n * (if n = 0 then 0 else jacobiPreDiffMatrix α β m (n - 1)) +
      jacobiBilateralD α β n * jacobiPreDiffMatrix α β m n +
      jacobiBilateralE α β n * jacobiPreDiffMatrix α β m (n + 1) =
    jacobiBilateralC α β m * jacobiPreDiffMatrix α β (m - 1) n +
      jacobiBilateralD α β m * jacobiPreDiffMatrix α β m n +
      jacobiBilateralE α β m * jacobiPreDiffMatrix α β (m + 1) n := by
  rw [jacobiBilateral_col_eq_quarter_integral hα hβ hmn,
    jacobiBilateral_row_eq_quarter_integral hα hβ hmn]

private def preDiffRowFactor (α β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) + β + 1) / Real.Gamma ((m : ℝ) + α + β + 1)

private def preDiffColFactor (α : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)

private def preDiffModel (α β : ℝ) (m n : ℕ) : ℝ :=
  2 ^ (α + β - 1) *
    (preDiffRowFactor α β m * preDiffColFactor α n -
      (-1 : ℝ) ^ m * preDiffRowFactor β α m * ((-1 : ℝ) ^ n * preDiffColFactor β n))

private lemma preDiffColFactor_eigen {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    jacobiBilateralC α β n * (if n = 0 then 0 else preDiffColFactor α (n - 1)) +
      jacobiBilateralD α β n * preDiffColFactor α n +
      jacobiBilateralE α β n * preDiffColFactor α (n + 1) =
      (1 / 2 : ℝ) * preDiffColFactor α n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 : 2 * (n : ℝ) + α + β ≠ 0 := by linarith
  have hd1 : 2 * (n : ℝ) + α + β + 1 ≠ 0 := by linarith
  have hd2 : 2 * (n : ℝ) + α + β + 2 ≠ 0 := by linarith
  have hc_eq : jacobiBilateralC α β n * (if n = 0 then 0 else preDiffColFactor α (n - 1)) =
      (n : ℝ) * ((n : ℝ) + β) / ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 1)) *
        preDiffColFactor α n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      simp only [Nat.succ_ne_zero, ↓reduceIte, preDiffColFactor,
        jacobiBilateralC_def, Nat.factorial_succ]
      have hΓ : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) =
          (((k : ℝ) + 1) + α) * Real.Gamma ((k : ℝ) + α + 1) := by
        rw [show ((k + 1 : ℕ) : ℝ) + α + 1 = ((k : ℝ) + α + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        ring
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkα : (k : ℝ) + 1 + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hΓ]
      push_cast at hd0 hd1 ⊢
      field_simp [hd0, hd1, hkf, hk1, hkα]
  have he_eq : jacobiBilateralE α β n * preDiffColFactor α (n + 1) =
      ((n : ℝ) + α + 1) * ((n : ℝ) + α + β + 1) /
        ((2 * (n : ℝ) + α + β + 1) * (2 * (n : ℝ) + α + β + 2)) *
        preDiffColFactor α n := by
    simp only [preDiffColFactor, jacobiBilateralE_def, Nat.factorial_succ]
    have hΓ : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + 1) =
        ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) := by
      rw [show ((n + 1 : ℕ) : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [hΓ]
    push_cast
    field_simp [hd1, hd2, hnf, hn1]
  rw [hc_eq, he_eq, jacobiBilateralD_def]
  field_simp [hd0, hd1, hd2]
  ring

private lemma preDiffRowFactor_eigen {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : ℕ}
    (hm : 1 ≤ m) :
    jacobiBilateralC α β m * preDiffRowFactor α β (m - 1) +
      jacobiBilateralD α β m * preDiffRowFactor α β m +
      jacobiBilateralE α β m * preDiffRowFactor α β (m + 1) =
      (1 / 2 : ℝ) * preDiffRowFactor α β m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0 : 2 * ((k + 1 : ℕ) : ℝ) + α + β ≠ 0 := by push_cast; linarith
  have hd1 : 2 * ((k + 1 : ℕ) : ℝ) + α + β + 1 ≠ 0 := by push_cast; linarith
  have hd2 : 2 * ((k + 1 : ℕ) : ℝ) + α + β + 2 ≠ 0 := by push_cast; linarith
  have hc_eq : jacobiBilateralC α β (k + 1) * preDiffRowFactor α β k =
      (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + α + β) /
        ((2 * ((k + 1 : ℕ) : ℝ) + α + β) * (2 * ((k + 1 : ℕ) : ℝ) + α + β + 1))) *
        preDiffRowFactor α β (k + 1) := by
    simp only [preDiffRowFactor, jacobiBilateralC_def]
    have hΓ1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + β + 1) =
        ((k : ℝ) + 1 + β) * Real.Gamma ((k : ℝ) + β + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + β + 1 = ((k : ℝ) + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
      ring
    have hΓ2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 1) =
        ((k : ℝ) + 1 + α + β) * Real.Gamma ((k : ℝ) + α + β + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + α + β + 1 = ((k : ℝ) + α + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
      ring
    have hne1 : Real.Gamma ((k : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hne2 : Real.Gamma ((k : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hkβ : (k : ℝ) + 1 + β ≠ 0 := by linarith
    have hkαβ : (k : ℝ) + 1 + α + β ≠ 0 := by linarith
    rw [hΓ1, hΓ2]
    push_cast at hd0 hd1 ⊢
    field_simp [hd0, hd1, hne1, hne2, hkβ, hkαβ]
  have he_eq : jacobiBilateralE α β (k + 1) * preDiffRowFactor α β (k + 2) =
      (((k : ℝ) + 2) * ((k : ℝ) + 2 + β) /
        ((2 * ((k + 1 : ℕ) : ℝ) + α + β + 1) * (2 * ((k + 1 : ℕ) : ℝ) + α + β + 2))) *
        preDiffRowFactor α β (k + 1) := by
    simp only [preDiffRowFactor, jacobiBilateralE_def]
    have hΓ1 : Real.Gamma (((k + 2 : ℕ) : ℝ) + β + 1) =
        ((k : ℝ) + 2 + β) * Real.Gamma (((k + 1 : ℕ) : ℝ) + β + 1) := by
      rw [show ((k + 2 : ℕ) : ℝ) + β + 1 = (((k + 1 : ℕ) : ℝ) + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by push_cast; linarith)]
      push_cast; ring
    have hΓ2 : Real.Gamma (((k + 2 : ℕ) : ℝ) + α + β + 1) =
        (((k + 1 : ℕ) : ℝ) + α + β + 1) * Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 1) := by
      rw [show ((k + 2 : ℕ) : ℝ) + α + β + 1 = (((k + 1 : ℕ) : ℝ) + α + β + 1) + 1 by
          push_cast; ring,
        Real.Gamma_add_one (by push_cast; linarith)]
    have hne2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by push_cast; linarith)).ne'
    have hkαβ : ((k + 1 : ℕ) : ℝ) + α + β + 1 ≠ 0 := by push_cast; linarith
    rw [hΓ1, hΓ2]
    push_cast at hd1 hd2 hkαβ ⊢
    field_simp [hd1, hd2, hne2, hkαβ]
    ring
  rw [Nat.add_sub_cancel, hc_eq, he_eq, jacobiBilateralD_def]
  push_cast at hd0 hd1 hd2 ⊢
  field_simp [hd0, hd1, hd2]
  ring

private lemma jacobiBilateral_swap (α β : ℝ) (k : ℕ) :
    jacobiBilateralC β α k = jacobiBilateralC α β k ∧
      jacobiBilateralD β α k = -jacobiBilateralD α β k ∧
      jacobiBilateralE β α k = jacobiBilateralE α β k := by
  simp only [jacobiBilateralC_def, jacobiBilateralD_def, jacobiBilateralE_def]
  exact ⟨by ring, by ring, by ring⟩

private lemma preDiffModel_bilateral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    jacobiBilateralC α β n * (if n = 0 then 0 else preDiffModel α β m (n - 1)) +
      jacobiBilateralD α β n * preDiffModel α β m n +
      jacobiBilateralE α β n * preDiffModel α β m (n + 1) =
    jacobiBilateralC α β m * preDiffModel α β (m - 1) n +
      jacobiBilateralD α β m * preDiffModel α β m n +
      jacobiBilateralE α β m * preDiffModel α β (m + 1) n := by
  rcases jacobiBilateral_swap α β n with ⟨hcn, hdn, hen⟩
  rcases jacobiBilateral_swap α β m with ⟨hcm, hdm, hem⟩
  have hcol1 := preDiffColFactor_eigen hα hβ n
  have hcol2 := preDiffColFactor_eigen hβ hα n
  have hrow1 := preDiffRowFactor_eigen hα hβ hm
  have hrow2 := preDiffRowFactor_eigen hβ hα hm
  rw [hcn, hdn, hen] at hcol2
  rw [hcm, hdm, hem] at hrow2
  have hpow_m1 : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hpow_n1 : (if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) * preDiffColFactor β (n - 1)) =
      -((-1 : ℝ) ^ n * (if n = 0 then 0 else preDiffColFactor β (n - 1))) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      ring
  have hif : (if n = 0 then 0 else preDiffModel α β m (n - 1)) =
      2 ^ (α + β - 1) *
        (preDiffRowFactor α β m * (if n = 0 then 0 else preDiffColFactor α (n - 1)) -
          (-1 : ℝ) ^ m * preDiffRowFactor β α m *
            (if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) * preDiffColFactor β (n - 1))) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0, preDiffModel]
  rw [hif, hpow_n1]
  dsimp only [preDiffModel]
  rw [hpow_m1, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) m]
  linear_combination
    2 ^ (α + β - 1) * preDiffRowFactor α β m * hcol1 +
      2 ^ (α + β - 1) * (-1 : ℝ) ^ m * preDiffRowFactor β α m * (-1 : ℝ) ^ n * hcol2 -
      2 ^ (α + β - 1) * preDiffColFactor α n * hrow1 -
      2 ^ (α + β - 1) * (-1 : ℝ) ^ n * preDiffColFactor β n * (-1 : ℝ) ^ m * hrow2

private lemma jacobiPreDiffMatrix_eq_preDiffModel_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ (n m : ℕ), n ≤ m → jacobiPreDiffMatrix α β m n = preDiffModel α β m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hnm
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [jacobiPreDiffMatrix_apply_zero_pochhammer hα hβ m]
      dsimp only [preDiffModel, preDiffRowFactor, preDiffColFactor]
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
        one_mul]
      have hpβ := gamma_mul_ascPochhammer_eval (by linarith : 0 < β + 1) m
      have hpα := gamma_mul_ascPochhammer_eval (by linarith : 0 < α + 1) m
      rw [show (β + 1) + (m : ℝ) = (m : ℝ) + β + 1 by ring] at hpβ
      rw [show (α + 1) + (m : ℝ) = (m : ℝ) + α + 1 by ring] at hpα
      rw [← hpβ, ← hpα, show (m : ℝ) + β + α + 1 = α + β + (m : ℝ) + 1 by ring,
        show (m : ℝ) + α + β + 1 = α + β + (m : ℝ) + 1 by ring]
      ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hrec1 := jacobiPreDiffMatrix_bilateral_recurrence hα hβ hnm
      have hrec2 := preDiffModel_bilateral hα hβ (by omega : 1 ≤ m) k
      have hk1 : (if k = 0 then 0 else jacobiPreDiffMatrix α β m (k - 1)) =
          if k = 0 then 0 else preDiffModel α β m (k - 1) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rfl
        · simp only [hk0, ↓reduceIte]
          exact ih (k - 1) (by omega) m (by omega)
      rw [hk1, ih k (Nat.lt_succ_self k) m (by omega),
        ih k (Nat.lt_succ_self k) (m - 1) (by omega),
        ih k (Nat.lt_succ_self k) (m + 1) (by omega)] at hrec1
      apply mul_left_cancel₀ (jacobiBilateralE_pos hα hβ k).ne'
      linarith

/-- Closed-form Gamma expression for the subdiagonal entries (`n < m`) of the Jacobi
pre-differentiation matrix `jacobiPreDiffMatrix α β` for all `0 < α` and `0 < β`. -/
theorem jacobiPreDiffMatrix_eq_of_gt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : n < m) :
    jacobiPreDiffMatrix α β m n =
      2 ^ (α + β - 1) / ((n ! : ℝ) * Real.Gamma ((m : ℝ) + α + β + 1)) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + β + 1) -
          (-1 : ℝ) ^ (m - n) * Real.Gamma ((m : ℝ) + α + 1) *
            Real.Gamma ((n : ℝ) + β + 1)) := by
  rw [jacobiPreDiffMatrix_eq_preDiffModel_of_le hα hβ n m hmn.le]
  dsimp only [preDiffModel, preDiffRowFactor, preDiffColFactor]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (m - n) := by
    rw [← pow_add, show m + n = (m - n) + 2 * n by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ : Real.Gamma ((m : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  rw [show (m : ℝ) + β + α + 1 = (m : ℝ) + α + β + 1 by ring]
  have hmul : (-1 : ℝ) ^ m * (Real.Gamma ((m : ℝ) + α + 1) / Real.Gamma ((m : ℝ) + α + β + 1)) *
      ((-1 : ℝ) ^ n * (Real.Gamma ((n : ℝ) + β + 1) / (n ! : ℝ))) =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) *
        (Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1)) /
        ((n ! : ℝ) * Real.Gamma ((m : ℝ) + α + β + 1)) := by ring
  rw [hmul, hpow]
  field_simp [hnf, hΓ]

/-- Closed-form ascending-Pochhammer expression for the subdiagonal entries (`n < m`) of the
Jacobi pre-differentiation matrix `jacobiPreDiffMatrix α β` for all `0 < α` and `0 < β`. -/
theorem jacobiPreDiffMatrix_eq_pochhammer_of_gt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : n < m) :
    jacobiPreDiffMatrix α β m n =
      2 ^ (α + β - 1) * (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1)) /
        ((n ! : ℝ) * Real.Gamma ((m : ℝ) + α + β + 1)) *
        ((ascPochhammer ℝ (m - n)).eval ((n : ℝ) + β + 1) -
          (-1 : ℝ) ^ (m - n) * (ascPochhammer ℝ (m - n)).eval ((n : ℝ) + α + 1)) := by
  rw [jacobiPreDiffMatrix_eq_of_gt hα hβ hmn]
  have hpβ := gamma_mul_ascPochhammer_eval
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (n : ℝ) + β + 1) (m - n)
  have hpα := gamma_mul_ascPochhammer_eval
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (n : ℝ) + α + 1) (m - n)
  rw [Nat.cast_sub hmn.le, show (n : ℝ) + β + 1 + ((m : ℝ) - n) = (m : ℝ) + β + 1 by ring]
    at hpβ
  rw [Nat.cast_sub hmn.le, show (n : ℝ) + α + 1 + ((m : ℝ) - n) = (m : ℝ) + α + 1 by ring]
    at hpα
  rw [← hpβ, ← hpα]
  ring

/-- Explicit closed-form Gamma expression for all superdiagonal entries (`m < n`) of the Jacobi
W-function differentiation matrix `jacobiDiffMatrix α β` when `0 < α` and `0 < β`. -/
theorem jacobiDiffMatrix_eq_of_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m n : ℕ} (hmn : m < n) :
    jacobiDiffMatrix α β m n =
      -(1 / 4 : ℝ) * Real.sqrt (((n ! : ℝ) / (m ! : ℝ)) *
        (Real.Gamma ((m : ℝ) + α + β + 1) / Real.Gamma ((n : ℝ) + α + β + 1)) *
        (2 * (n : ℝ) + α + β + 1) * (2 * (m : ℝ) + α + β + 1)) *
      (Real.sqrt ((Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1)) /
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + β + 1))) -
        (-1 : ℝ) ^ (n - m) *
          Real.sqrt ((Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + β + 1)) /
            (Real.Gamma ((m : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1)))) := by
  have hsym : jacobiDiffMatrix α β m n = -jacobiDiffMatrix α β n m := by
    linarith [jacobiDiffMatrix_symm hα hβ m n]
  rw [hsym, jacobiDiffMatrix_eq_jacobiKappa_mul α β n m,
    jacobiKappa_eq_gamma_of_pos hα hβ n, jacobiKappa_eq_gamma_of_pos hα hβ m,
    jacobiPreDiffMatrix_eq_of_gt hα hβ hmn]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFm : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hFn : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have hSm : 0 < 2 * (m : ℝ) + α + β + 1 := by linarith
  have hSn : 0 < 2 * (n : ℝ) + α + β + 1 := by linarith
  have hGm : 0 < Real.Gamma ((m : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGn : 0 < Real.Gamma ((n : ℝ) + α + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hAm : 0 < Real.Gamma ((m : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hAn : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hBm : 0 < Real.Gamma ((m : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hBn : 0 < Real.Gamma ((n : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hP : (0 : ℝ) < 2 ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have hpow : (2 : ℝ) ^ (α + β - 1) = 2 ^ (α + β + 1) / 4 := by
    have h4 : (2 : ℝ) ^ (α + β + 1) = 2 ^ (α + β - 1) * 4 := by
      rw [show α + β + 1 = (α + β - 1) + 2 by ring, Real.rpow_add two_pos]
      norm_num
    linarith
  rw [hpow]
  repeat rw [Real.sqrt_div (by positivity)]
  repeat rw [Real.sqrt_mul (by positivity)]
  repeat rw [Real.sqrt_div (by positivity)]
  set fm := Real.sqrt (m ! : ℝ)
  set fn := Real.sqrt (n ! : ℝ)
  set sm := Real.sqrt (2 * (m : ℝ) + α + β + 1)
  set sn := Real.sqrt (2 * (n : ℝ) + α + β + 1)
  set gm := Real.sqrt (Real.Gamma ((m : ℝ) + α + β + 1))
  set gn := Real.sqrt (Real.Gamma ((n : ℝ) + α + β + 1))
  set am := Real.sqrt (Real.Gamma ((m : ℝ) + α + 1))
  set an := Real.sqrt (Real.Gamma ((n : ℝ) + α + 1))
  set bm := Real.sqrt (Real.Gamma ((m : ℝ) + β + 1))
  set bn := Real.sqrt (Real.Gamma ((n : ℝ) + β + 1))
  set p := Real.sqrt (2 ^ (α + β + 1))
  have hfm_sq : (m ! : ℝ) = fm * fm := (Real.mul_self_sqrt hFm.le).symm
  have hgn_sq : Real.Gamma ((n : ℝ) + α + β + 1) = gn * gn := (Real.mul_self_sqrt hGn.le).symm
  have ham_sq : Real.Gamma ((m : ℝ) + α + 1) = am * am := (Real.mul_self_sqrt hAm.le).symm
  have han_sq : Real.Gamma ((n : ℝ) + α + 1) = an * an := (Real.mul_self_sqrt hAn.le).symm
  have hbm_sq : Real.Gamma ((m : ℝ) + β + 1) = bm * bm := (Real.mul_self_sqrt hBm.le).symm
  have hbn_sq : Real.Gamma ((n : ℝ) + β + 1) = bn * bn := (Real.mul_self_sqrt hBn.le).symm
  have hp_sq : (2 : ℝ) ^ (α + β + 1) = p * p := (Real.mul_self_sqrt hP.le).symm
  rw [hfm_sq, hgn_sq, ham_sq, han_sq, hbm_sq, hbn_sq, hp_sq]
  have hfm_ne : fm ≠ 0 := (Real.sqrt_pos.mpr hFm).ne'
  have hgn_ne : gn ≠ 0 := (Real.sqrt_pos.mpr hGn).ne'
  have ham_ne : am ≠ 0 := (Real.sqrt_pos.mpr hAm).ne'
  have han_ne : an ≠ 0 := (Real.sqrt_pos.mpr hAn).ne'
  have hbm_ne : bm ≠ 0 := (Real.sqrt_pos.mpr hBm).ne'
  have hbn_ne : bn ≠ 0 := (Real.sqrt_pos.mpr hBn).ne'
  have hp_ne : p ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  field_simp [hfm_ne, hgn_ne, ham_ne, han_ne, hbm_ne, hbn_ne, hp_ne]

/-- Ultraspherical (`α = β`) even-parity vanishing `𝒟̃_{m, n} = 0` whenever `0 < α` and
`Even (m + n)`. -/
theorem jacobiPreDiffMatrix_self_eq_zero_of_even {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (hmn : Even (m + n)) :
    jacobiPreDiffMatrix α α m n = 0 := by
  have hsub : ∀ {i j : ℕ}, j < i → Even (i + j) → jacobiPreDiffMatrix α α i j = 0 := by
    intro i j hji hev
    rw [jacobiPreDiffMatrix_eq_of_gt hα hα hji]
    have hev_sub : Even (i - j) := by
      rcases hev with ⟨r, hr⟩
      exact ⟨r - j, by omega⟩
    rw [hev_sub.neg_one_pow]
    ring
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h := jacobiPreDiffMatrix_symm hα hα m n
    rw [hsub hlt (by rwa [add_comm])] at h
    linarith
  · exact jacobiPreDiffMatrix_diag hα hα m
  · exact hsub hgt hmn

/-- Ultraspherical (`α = β`) even-parity vanishing `𝒟_{m, n} = 0` whenever `0 < α` and
`Even (m + n)`. -/
theorem jacobiDiffMatrix_self_eq_zero_of_even {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (hmn : Even (m + n)) :
    jacobiDiffMatrix α α m n = 0 := by
  rw [jacobiDiffMatrix_eq_jacobiKappa_mul, jacobiPreDiffMatrix_self_eq_zero_of_even hα hmn,
    mul_zero]

/-- Explicit factorial formula for all superdiagonal entries (`m < n`) of the Jacobi W-function
differentiation matrix `jacobiDiffMatrix (a : ℝ) (b : ℝ)` when `a, b : ℕ` satisfy `1 ≤ a` and
`1 ≤ b`. -/
theorem jacobiDiffMatrix_natCast_eq_of_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {m n : ℕ} (hmn : m < n) :
    jacobiDiffMatrix (a : ℝ) (b : ℝ) m n =
      -(1 / 4 : ℝ) * Real.sqrt (((n ! : ℝ) / (m ! : ℝ)) *
        (((m + a + b)! : ℝ) / ((n + a + b)! : ℝ)) *
        (2 * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1) *
        (2 * (m : ℝ) + (a : ℝ) + (b : ℝ) + 1)) *
      (Real.sqrt ((((m + a)! : ℝ) * ((n + b)! : ℝ)) /
          (((n + a)! : ℝ) * ((m + b)! : ℝ))) -
        (-1 : ℝ) ^ (n - m) *
          Real.sqrt ((((n + a)! : ℝ) * ((m + b)! : ℝ)) /
            (((m + a)! : ℝ) * ((n + b)! : ℝ)))) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  rw [jacobiDiffMatrix_eq_of_lt ha_pos hb_pos hmn]
  have hγ : ∀ k : ℕ, Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial
  rw [show (m : ℝ) + (a : ℝ) + (b : ℝ) + 1 = ((m + a + b : ℕ) : ℝ) + 1 by push_cast; ring,
    show (n : ℝ) + (a : ℝ) + (b : ℝ) + 1 = ((n + a + b : ℕ) : ℝ) + 1 by push_cast; ring,
    show (m : ℝ) + (a : ℝ) + 1 = ((m + a : ℕ) : ℝ) + 1 by push_cast; ring,
    show (n : ℝ) + (b : ℝ) + 1 = ((n + b : ℕ) : ℝ) + 1 by push_cast; ring,
    show (n : ℝ) + (a : ℝ) + 1 = ((n + a : ℕ) : ℝ) + 1 by push_cast; ring,
    show (m : ℝ) + (b : ℝ) + 1 = ((m + b : ℕ) : ℝ) + 1 by push_cast; ring,
    hγ, hγ, hγ, hγ, hγ, hγ]

end BilateralRecurrenceAndClosedForm

section BenchmarksAndCounterexamples

/-- Concrete evaluation at `(α, β, n) = (1, 1, 2)`: `jacobiKappa 1 1 2 = √(7 / 6)`, whereas
omitting `2!` inside the square root yields `√(7 / 12) ≠ jacobiKappa 1 1 2`. -/
theorem jacobiKappa_one_one_two :
    jacobiKappa 1 1 2 = Real.sqrt (7 / 6) ∧
      jacobiKappa 1 1 2 ≠
        Real.sqrt (((2 * (2 : ℝ) + 1 + 1 + 1) * Real.Gamma ((2 : ℝ) + 1 + 1 + 1)) /
          (2 ^ ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 1 + 1) *
            Real.Gamma ((2 : ℝ) + 1 + 1))) := by
  have hval : jacobiKappa 1 1 2 = Real.sqrt (7 / 6) := by
    rw [jacobiKappa_def, jacobiNormSq_one_one 2, ← Real.sqrt_inv]
    congr 1; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  have h5 : Real.Gamma ((2 : ℝ) + 1 + 1 + 1) = (4 ! : ℝ) := by
    rw [show (2 : ℝ) + 1 + 1 + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h4 : Real.Gamma ((2 : ℝ) + 1 + 1) = (3 ! : ℝ) := by
    rw [show (2 : ℝ) + 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hrhs : ((2 * (2 : ℝ) + 1 + 1 + 1) * Real.Gamma ((2 : ℝ) + 1 + 1 + 1)) /
      (2 ^ ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 1 + 1) *
        Real.Gamma ((2 : ℝ) + 1 + 1)) = 7 / 12 := by
    rw [h5, h4, show (2 : ℝ) ^ ((1 : ℝ) + 1 + 1) = 8 by norm_num]
    norm_num [Nat.factorial]
  rw [hrhs]
  intro heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 6),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 12)] at hsq
  norm_num at hsq

/-- Concrete evaluation at `(α, β, m, n) = (1, 1, 0, 1)`: `jacobiDiffMatrix 1 1 0 1 = -√5 / 2 < 0`.
-/
theorem jacobiDiffMatrix_one_one_zero_one :
    jacobiDiffMatrix 1 1 0 1 = -Real.sqrt 5 / 2 ∧ jacobiDiffMatrix 1 1 0 1 < 0 := by
  have hval : jacobiDiffMatrix 1 1 0 1 = -Real.sqrt 5 / 2 := by
    have h := jacobiDiffMatrix_natCast_eq_of_lt (a := 1) (b := 1) le_rfl le_rfl Nat.zero_lt_one
    rw [Nat.cast_one] at h
    rw [h]
    norm_num [Nat.factorial]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Concrete evaluation at `(α, β) = (1, 1)`: `jacobiPreDiffMatrix 1 1 1 0 = 4 / 3` whereas
`jacobiDiffMatrix 1 1 1 0 = √5 / 2`, so substituting `jacobiDiffMatrix` for `jacobiPreDiffMatrix`
in the `c_m` term of the bilateral recurrence at `(m, n) = (2, 0)` breaks equality. -/
theorem jacobiPreDiffMatrix_one_one_bilateral_ne :
    jacobiPreDiffMatrix 1 1 1 0 = 4 / 3 ∧
      jacobiDiffMatrix 1 1 1 0 = Real.sqrt 5 / 2 ∧
      jacobiBilateralC 1 1 0 * 0 +
          jacobiBilateralD 1 1 0 * jacobiPreDiffMatrix 1 1 2 0 +
          jacobiBilateralE 1 1 0 * jacobiPreDiffMatrix 1 1 2 1 ≠
        jacobiBilateralC 1 1 2 * jacobiDiffMatrix 1 1 1 0 +
          jacobiBilateralD 1 1 2 * jacobiPreDiffMatrix 1 1 2 0 +
          jacobiBilateralE 1 1 2 * jacobiPreDiffMatrix 1 1 3 0 := by
  have hpre : jacobiPreDiffMatrix 1 1 1 0 = 4 / 3 := by
    rw [jacobiPreDiffMatrix_eq_of_gt one_pos one_pos Nat.zero_lt_one]
    push_cast
    have h2 : Real.Gamma ((0 : ℝ) + 1 + 1) = (1 ! : ℝ) := by
      rw [show (0 : ℝ) + 1 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have h3 : Real.Gamma ((1 : ℝ) + 1 + 1) = (2 ! : ℝ) := by
      rw [show (1 : ℝ) + 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have h4 : Real.Gamma ((1 : ℝ) + 1 + 1 + 1) = (3 ! : ℝ) := by
      rw [show (1 : ℝ) + 1 + 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    rw [h2, h3, h4, show (2 : ℝ) ^ ((1 : ℝ) + 1 - 1) = 2 by norm_num]
    norm_num [Nat.factorial]
  have hdiff01 : jacobiDiffMatrix 1 1 0 1 = -Real.sqrt 5 / 2 :=
    jacobiDiffMatrix_one_one_zero_one.1
  have hdiff10 : jacobiDiffMatrix 1 1 1 0 = Real.sqrt 5 / 2 := by
    have hsym := jacobiDiffMatrix_symm one_pos one_pos 1 0
    linarith
  refine ⟨hpre, hdiff10, ?_⟩
  have hbil := jacobiPreDiffMatrix_bilateral_recurrence one_pos one_pos (m := 2) (n := 0)
    (by omega)
  simp only [↓reduceIte, Nat.reduceSub] at hbil
  rw [hbil]
  intro heq
  have hc2 : jacobiBilateralC 1 1 2 ≠ 0 := by
    rw [jacobiBilateralC_def]; norm_num
  have heq' : jacobiPreDiffMatrix 1 1 1 0 = jacobiDiffMatrix 1 1 1 0 :=
    mul_left_cancel₀ hc2 (by linarith)
  rw [hpre, hdiff10] at heq'
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq'
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

/-- Concrete evaluation at `(α, β, m, n) = (1, 2, 2, 1)`: `jacobiPreDiffMatrix 1 2 2 1 = 14 / 5`,
distinct from both the swapped-`(m, n)` Gamma expression (`= 7`) and the denominator-grouped
expression (`= 3 / 2`). -/
theorem jacobiPreDiffMatrix_one_two_two_one :
    jacobiPreDiffMatrix 1 2 2 1 = 14 / 5 ∧
      jacobiPreDiffMatrix 1 2 2 1 ≠
        2 ^ ((1 : ℝ) + 2 - 1) / ((2 ! : ℝ) * Real.Gamma ((1 : ℝ) + 1 + 2 + 1)) *
          (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1) -
            (-1 : ℝ) ^ ((1 : ℤ) - 2) * Real.Gamma ((1 : ℝ) + 1 + 1) *
              Real.Gamma ((2 : ℝ) + 2 + 1)) ∧
      jacobiPreDiffMatrix 1 2 2 1 ≠
        2 ^ ((1 : ℝ) + 2 - 1) *
          (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1) /
            ((2 ! : ℝ) * Real.Gamma ((1 : ℝ) + 1 + 2 + 1) -
              (-1 : ℝ) ^ ((1 : ℤ) - 2) * Real.Gamma ((1 : ℝ) + 1 + 1) *
                Real.Gamma ((2 : ℝ) + 2 + 1))) := by
  have h3 : Real.Gamma ((1 : ℝ) + 1 + 1) = (2 ! : ℝ) := by
    rw [show (1 : ℝ) + 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h4a : Real.Gamma ((2 : ℝ) + 1 + 1) = (3 ! : ℝ) := by
    rw [show (2 : ℝ) + 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h4b : Real.Gamma ((1 : ℝ) + 2 + 1) = (3 ! : ℝ) := by
    rw [show (1 : ℝ) + 2 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h5a : Real.Gamma ((2 : ℝ) + 2 + 1) = (4 ! : ℝ) := by
    rw [show (2 : ℝ) + 2 + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h5b : Real.Gamma ((1 : ℝ) + 1 + 2 + 1) = (4 ! : ℝ) := by
    rw [show (1 : ℝ) + 1 + 2 + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have h6 : Real.Gamma ((2 : ℝ) + 1 + 2 + 1) = (5 ! : ℝ) := by
    rw [show (2 : ℝ) + 1 + 2 + 1 = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hval : jacobiPreDiffMatrix 1 2 2 1 = 14 / 5 := by
    rw [jacobiPreDiffMatrix_eq_of_gt one_pos two_pos Nat.one_lt_two]
    push_cast
    rw [h3, h4a, h4b, h5a, h6, show (2 : ℝ) ^ ((1 : ℝ) + 2 - 1) = 4 by norm_num]
    norm_num [Nat.factorial]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, h3, h4a, h4b, h5a, h5b, show (2 : ℝ) ^ ((1 : ℝ) + 2 - 1) = 4 by norm_num]
    norm_num [Nat.factorial]
  · rw [hval, h3, h4a, h4b, h5a, h5b, show (2 : ℝ) ^ ((1 : ℝ) + 2 - 1) = 4 by norm_num]
    norm_num [Nat.factorial]

/-- Concrete evaluation at `(α, β, m, n) = (1, 2, 1, 2)`:
`jacobiDiffMatrix 1 2 1 2 = -7 / √10`, distinct from `(1 / 4) * (-7 / √20)` and `+7 / √10`. -/
theorem jacobiDiffMatrix_one_two_one_two :
    jacobiDiffMatrix 1 2 1 2 = -7 / Real.sqrt 10 ∧
      jacobiDiffMatrix 1 2 1 2 ≠ 7 / Real.sqrt 10 ∧
      jacobiDiffMatrix 1 2 1 2 ≠ -7 / Real.sqrt 20 := by
  have hval : jacobiDiffMatrix 1 2 1 2 = -7 / Real.sqrt 10 := by
    have h := jacobiDiffMatrix_natCast_eq_of_lt (a := 1) (b := 2) le_rfl (by omega) Nat.one_lt_two
    rw [Nat.cast_one, Nat.cast_ofNat] at h
    rw [h]
    have ha : ((2 ! : ℝ) / (1 ! : ℝ)) * (((1 + 1 + 2)! : ℝ) / ((2 + 1 + 2)! : ℝ)) *
        (2 * (2 : ℝ) + 1 + 2 + 1) * (2 * (1 : ℝ) + 1 + 2 + 1) = 96 / 5 := by
      norm_num [Nat.factorial]
    have hb : (((1 + 1)! : ℝ) * ((2 + 2)! : ℝ)) / (((2 + 1)! : ℝ) * ((1 + 2)! : ℝ)) = 4 / 3 := by
      norm_num [Nat.factorial]
    have hc : (((2 + 1)! : ℝ) * ((1 + 2)! : ℝ)) / (((1 + 1)! : ℝ) * ((2 + 2)! : ℝ)) = 3 / 4 := by
      norm_num [Nat.factorial]
    rw [ha, hb, hc, show 2 - 1 = 1 by rfl, pow_one]
    have hp1 : Real.sqrt (96 / 5 : ℝ) * Real.sqrt (4 / 3 : ℝ) = 16 / Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num),
        show (96 / 5 : ℝ) * (4 / 3) = (16 : ℝ) ^ 2 / 10 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hp2 : Real.sqrt (96 / 5 : ℝ) * Real.sqrt (3 / 4 : ℝ) = 12 / Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num),
        show (96 / 5 : ℝ) * (3 / 4) = (12 : ℝ) ^ 2 / 10 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    calc -(1 / 4 : ℝ) * Real.sqrt (96 / 5) * (Real.sqrt (4 / 3) - (-1) * Real.sqrt (3 / 4))
        = -(1 / 4 : ℝ) * (Real.sqrt (96 / 5) * Real.sqrt (4 / 3) +
            Real.sqrt (96 / 5) * Real.sqrt (3 / 4)) := by ring
      _ = -(1 / 4 : ℝ) * (16 / Real.sqrt 10 + 12 / Real.sqrt 10) := by rw [hp1, hp2]
      _ = -7 / Real.sqrt 10 := by ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    have hs10 : 0 < Real.sqrt (10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    intro heq
    have : (-7 : ℝ) = 7 := (div_left_inj₀ hs10.ne').mp heq
    norm_num at this
  · rw [hval]
    intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Refutation of the literal `Eq. (2.11)` expression (with `+1 / (4 * m!)` and no `√(n! / m!)`,
which evaluates to `7 / √20`) at `(α, β, m, n) = (1, 2, 1, 2)` against
`jacobiDiffMatrix 1 2 1 2 = -7 / √10`. -/
theorem jacobiDiffMatrix_one_two_one_two_ne_paper :
    jacobiDiffMatrix 1 2 1 2 ≠
      (1 / (4 * (1 ! : ℝ))) *
        Real.sqrt ((Real.Gamma ((1 : ℝ) + 1 + 2 + 1) / Real.Gamma ((2 : ℝ) + 1 + 2 + 1)) *
          (2 * (2 : ℝ) + 1 + 2 + 1) * (2 * (1 : ℝ) + 1 + 2 + 1)) *
        (Real.sqrt ((Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)) /
            (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1))) -
          (-1 : ℝ) ^ (2 - 1) *
            Real.sqrt ((Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1)) /
              (Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)))) := by
  have h1 : 0 < Real.Gamma ((1 : ℝ) + 1 + 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma ((2 : ℝ) + 1 + 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.Gamma ((1 : ℝ) + 1 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have h4 : 0 < Real.Gamma ((2 : ℝ) + 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have h5 : 0 < Real.Gamma ((2 : ℝ) + 1 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have h6 : 0 < Real.Gamma ((1 : ℝ) + 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hsA : 0 < Real.sqrt
      ((Real.Gamma ((1 : ℝ) + 1 + 2 + 1) / Real.Gamma ((2 : ℝ) + 1 + 2 + 1)) *
        (2 * (2 : ℝ) + 1 + 2 + 1) * (2 * (1 : ℝ) + 1 + 2 + 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsB : 0 < Real.sqrt
      ((Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)) /
        (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsC : 0 < Real.sqrt
      ((Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1)) /
        (Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hrhs : 0 <
      (1 / (4 * (1 ! : ℝ))) *
        Real.sqrt ((Real.Gamma ((1 : ℝ) + 1 + 2 + 1) / Real.Gamma ((2 : ℝ) + 1 + 2 + 1)) *
          (2 * (2 : ℝ) + 1 + 2 + 1) * (2 * (1 : ℝ) + 1 + 2 + 1)) *
        (Real.sqrt ((Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)) /
            (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1))) -
          (-1 : ℝ) ^ (2 - 1) *
            Real.sqrt ((Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1)) /
              (Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)))) := by
    rw [show 2 - 1 = 1 by rfl, pow_one]
    have hsum : 0 <
        Real.sqrt ((Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1)) /
          (Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1))) -
        (-1 : ℝ) *
          Real.sqrt ((Real.Gamma ((2 : ℝ) + 1 + 1) * Real.Gamma ((1 : ℝ) + 2 + 1)) /
            (Real.Gamma ((1 : ℝ) + 1 + 1) * Real.Gamma ((2 : ℝ) + 2 + 1))) := by
      linarith
    positivity
  have hlhs : jacobiDiffMatrix 1 2 1 2 < 0 := by
    rw [jacobiDiffMatrix_one_two_one_two.1]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  linarith

end BenchmarksAndCounterexamples

end Papers.arxiv_2512_07365
