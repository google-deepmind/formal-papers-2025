module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26597.SaddlePointBounds

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Saddle-Point Limit of the Laguerre-Laplace Integral

This module evaluates the exact asymptotic limit of the rescaled Laguerre-Laplace integral
`asymptoticScale m n * ∫ t in Set.Ioi 0, laplaceIntegrand m n t` and of the corresponding Laplace
polynomial functional `asymptoticScale m n * laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2))`
as `n → ∞` for fixed `m ≥ 3`, working under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_26597.normLagP`, `Papers.arxiv_2510_26597.normLagQ`: saddle-rescaled 1D
  Laguerre factors evaluated at `t = saddleTime m n + √n * u`.
* `Papers.arxiv_2510_26597.tendsto_normLagP`, `Papers.arxiv_2510_26597.tendsto_normLagQ`:
  pointwise 1D Gaussian limits via rescaled Fourier contour integration and dominated convergence.
* `Papers.arxiv_2510_26597.normalizedIntegrand_eq_mul_normLag`,
  `Papers.arxiv_2510_26597.tendsto_normalizedIntegrand`: exact factorization of the centered
  Laplace integrand into 1D factors and its pointwise Gaussian limit.
* `Papers.arxiv_2510_26597.tendsto_asymptoticScale_mul_centralIntegral`: central-window limit on
  `[t₀ - η * n, t₀ + η * n]` via the uniform continuous-saddle Gaussian envelope.
* `Papers.arxiv_2510_26597.tendsto_asymptoticScale_mul_laplaceIntegral`,
  `Papers.arxiv_2510_26597.tendsto_asymptoticScale_mul_laplaceFunctional`: full asymptotic limit
  combining the central window with the exponentially small outer tails.

## Source correspondence

* Formalizes the rigorous saddle-point asymptotic evaluation underlying Section 5
  (`\label{sec:Asymptotic}`, and
  `\label{eq:AsymptoticHm}`) of `arXiv:2510.26597v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26597

/-! ### Section 1: Normalized 1D Factors and Algebraic Mobius Expansion -/

/-- Saddle-rescaled 1D factor for `lagPReal n` at `t = saddleTime m n + √n * u`. -/
noncomputable def normLagP (m n : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * (n : ℝ)) * saddleRadius m ^ n *
    Real.exp (-(saddleTime m n + Real.sqrt (n : ℝ) * u) / (m : ℝ)) *
    lagPReal n (saddleTime m n + Real.sqrt (n : ℝ) * u)

/-- Saddle-rescaled 1D factor for `lagQReal n` at `t = saddleTime m n + √n * u`. -/
noncomputable def normLagQ (m n : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * (n : ℝ)) * saddleRadius m ^ n *
    Real.exp (-(saddleTime m n + Real.sqrt (n : ℝ) * u) / (m : ℝ)) *
    lagQReal n (saddleTime m n + Real.sqrt (n : ℝ) * u)

/-- Definitional expansion of `normLagP`. -/
theorem normLagP_def (m n : ℕ) (u : ℝ) :
    normLagP m n u =
      Real.sqrt (2 * Real.pi * (n : ℝ)) * saddleRadius m ^ n *
        Real.exp (-(saddleTime m n + Real.sqrt (n : ℝ) * u) / (m : ℝ)) *
        lagPReal n (saddleTime m n + Real.sqrt (n : ℝ) * u) := by
  rfl

/-- Definitional expansion of `normLagQ`. -/
theorem normLagQ_def (m n : ℕ) (u : ℝ) :
    normLagQ m n u =
      Real.sqrt (2 * Real.pi * (n : ℝ)) * saddleRadius m ^ n *
        Real.exp (-(saddleTime m n + Real.sqrt (n : ℝ) * u) / (m : ℝ)) *
        lagQReal n (saddleTime m n + Real.sqrt (n : ℝ) * u) := by
  rfl

private lemma saddleRadius_div_one_add {m : ℕ} (hm : 3 ≤ m) :
    saddleRadius m / (1 + saddleRadius m) = 1 / (m : ℝ) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm_pos : 0 < (m : ℝ) := by linarith
  have h1 : 1 + saddleRadius m = (m : ℝ) / ((m : ℝ) - 1) := by
    rw [saddleRadius_def, eq_div_iff hm1_pos.ne']
    linarith [one_div_mul_cancel hm1_pos.ne']
  rw [h1, saddleRadius_def, div_div_div_cancel_right₀ hm1_pos.ne']

private lemma saddleRadius_div_one_sub {m : ℕ} (hm : 3 ≤ m) :
    saddleRadius m / (1 - saddleRadius m) = 1 / ((m : ℝ) - 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h1 : 1 - saddleRadius m = ((m : ℝ) - 2) / ((m : ℝ) - 1) := by
    rw [saddleRadius_def, eq_div_iff hm1_pos.ne']
    linarith [one_div_mul_cancel hm1_pos.ne']
  rw [h1, saddleRadius_def, div_div_div_cancel_right₀ hm1_pos.ne']

private lemma cexp_ofReal_mul_I_sub_one_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| := by
  set x : ℂ := (θ : ℂ) * Complex.I
  have hx_norm : ‖x‖ = |θ| := by
    simp [x, Complex.norm_real, Real.norm_eq_abs]
  have hbd := Complex.exp_bound (hx_norm.trans_le hθ) (by decide : 0 < 1)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, mul_one, hx_norm] at hbd
  linarith

private lemma cexp_ofReal_mul_I_taylor_one_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ |θ| ^ 2 := by
  set x : ℂ := (θ : ℂ) * Complex.I
  have hx_norm : ‖x‖ = |θ| := by
    simp [x, Complex.norm_real, Real.norm_eq_abs]
  have hbd := Complex.exp_bound (hx_norm.trans_le hθ) (by decide : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.cast_ofNat, hx_norm] at hbd
  have hsub : Complex.exp x - (1 + x) = Complex.exp x - 1 - x := by ring
  rw [hsub] at hbd
  have hsq : 0 ≤ |θ| ^ 2 := sq_nonneg |θ|
  linarith

private lemma cexp_ofReal_mul_I_taylor_two_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2‖ ≤
      |θ| ^ 3 := by
  set x : ℂ := (θ : ℂ) * Complex.I
  have hx_norm : ‖x‖ = |θ| := by
    simp [x, Complex.norm_real, Real.norm_eq_abs]
  have hx_sq : x ^ 2 = -(θ : ℂ) ^ 2 := by
    dsimp only [x]
    rw [mul_pow, Complex.I_sq]
    ring
  have hbd := Complex.exp_bound (hx_norm.trans_le hθ) (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_succ,
    Nat.mul_one, Nat.cast_mul, Nat.cast_ofNat, hx_norm, hx_sq] at hbd
  have hsub : Complex.exp x - (1 + x + -(θ : ℂ) ^ 2 / 2) =
      Complex.exp x - 1 - x + (θ : ℂ) ^ 2 / 2 := by ring
  rw [hsub] at hbd
  have hcube : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  linarith

private lemma one_le_norm_natCast_add_cexp_sub_one {m : ℕ} (hm : 3 ≤ m) (θ : ℝ) :
    1 ≤ ‖(m : ℂ) + (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith
  have heq : (m : ℂ) + (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
      (((m : ℝ) - 1 : ℝ) : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [heq]
  have htri := norm_sub_norm_le (((m : ℝ) - 1 : ℝ) : ℂ) (-Complex.exp ((θ : ℂ) * Complex.I))
  rw [Complex.norm_real, Real.norm_of_nonneg hm1_nn, norm_neg,
    Complex.norm_exp_ofReal_mul_I] at htri
  linarith

private lemma mobiusCircle_saddleRadius_eq_div {m : ℕ} (hm : 3 ≤ m) (θ : ℝ) :
    mobiusCircle (saddleRadius m) θ =
      (1 + (Complex.exp ((θ : ℂ) * Complex.I) - 1)) /
        ((m : ℂ) + (Complex.exp ((θ : ℂ) * Complex.I) - 1)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_ne : ((m : ℂ) - 1) ≠ 0 := by
    have : ((m : ℝ) - 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hden_ne : (m : ℂ) + (z - 1) ≠ 0 :=
    norm_ne_zero_iff.mp
      (lt_of_lt_of_le one_pos (one_le_norm_natCast_add_cexp_sub_one hm θ)).ne'
  have heq_den :
      1 + ((1 / ((m : ℝ) - 1) : ℝ) : ℂ) * z = ((m : ℂ) + (z - 1)) / ((m : ℂ) - 1) := by
    rw [eq_div_iff hm1_ne]
    push_cast
    linear_combination z * inv_mul_cancel₀ hm1_ne
  rw [mobiusCircle_def, saddleRadius_def]
  change (((1 / ((m : ℝ) - 1) : ℝ) : ℂ) * z) / (1 + ((1 / ((m : ℝ) - 1) : ℝ) : ℂ) * z) =
    (1 + (z - 1)) / ((m : ℂ) + (z - 1))
  rw [heq_den]
  have hnum : (((1 / ((m : ℝ) - 1) : ℝ) : ℂ) * z) = (1 + (z - 1)) / ((m : ℂ) - 1) := by
    push_cast
    ring
  rw [hnum, div_div_div_cancel_right₀ hm1_ne]

private lemma mobiusCircle_saddleRadius_taylor_identity {m : ℕ} (hm : 3 ≤ m) (θ : ℝ) :
    let δ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
    mobiusCircle (saddleRadius m) θ -
        (1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * (θ : ℂ) -
          (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * (θ : ℂ) ^ 2) =
      (((m : ℂ) - 1) / (m : ℂ) ^ 2) * (δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2) -
        (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (δ ^ 2 + (θ : ℂ) ^ 2) +
        ((((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3) / ((m : ℂ) + δ) := by
  intro δ
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3_ne : (m : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 hm_ne
  have hden_ne : (m : ℂ) + δ ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_natCast_add_cexp_sub_one hm θ)).ne'
  rw [mobiusCircle_saddleRadius_eq_div hm θ]
  change (1 + δ) / ((m : ℂ) + δ) -
      (1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * (θ : ℂ) -
        (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * (θ : ℂ) ^ 2) = _
  have hrat :
      (1 + δ) / ((m : ℂ) + δ) =
        1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * δ -
          (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 2 +
          ((((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3) / ((m : ℂ) + δ) := by
    have hpoly :
        1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * δ -
            (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 2 =
          ((m : ℂ) ^ 2 + ((m : ℂ) - 1) * (m : ℂ) * δ - ((m : ℂ) - 1) * δ ^ 2) /
            (m : ℂ) ^ 3 := by
      rw [eq_div_iff hm3_ne]
      have h1 : (1 / (m : ℂ)) * (m : ℂ) ^ 3 = (m : ℂ) ^ 2 := by
        rw [show (m : ℂ) ^ 3 = (m : ℂ) * (m : ℂ) ^ 2 by ring, ← mul_assoc,
          one_div_mul_cancel hm_ne, one_mul]
      have h2 : (((m : ℂ) - 1) / (m : ℂ) ^ 2) * δ * (m : ℂ) ^ 3 =
          ((m : ℂ) - 1) * (m : ℂ) * δ := by
        calc (((m : ℂ) - 1) / (m : ℂ) ^ 2) * δ * (m : ℂ) ^ 3
            = (((m : ℂ) - 1) / (m : ℂ) ^ 2 * (m : ℂ) ^ 2) * (m : ℂ) * δ := by ring
          _ = ((m : ℂ) - 1) * (m : ℂ) * δ := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hm_ne)]
      have h3 : (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 2 * (m : ℂ) ^ 3 =
          ((m : ℂ) - 1) * δ ^ 2 := by
        calc (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 2 * (m : ℂ) ^ 3
            = (((m : ℂ) - 1) / (m : ℂ) ^ 3 * (m : ℂ) ^ 3) * δ ^ 2 := by ring
          _ = ((m : ℂ) - 1) * δ ^ 2 := by rw [div_mul_cancel₀ _ hm3_ne]
      linear_combination h1 + h2 - h3
    rw [hpoly]
    have hrhs_div :
        ((m : ℂ) ^ 2 + ((m : ℂ) - 1) * (m : ℂ) * δ - ((m : ℂ) - 1) * δ ^ 2) / (m : ℂ) ^ 3 +
            ((((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3) / ((m : ℂ) + δ) =
          (((m : ℂ) ^ 2 + ((m : ℂ) - 1) * (m : ℂ) * δ - ((m : ℂ) - 1) * δ ^ 2) *
              ((m : ℂ) + δ) + ((m : ℂ) - 1) * δ ^ 3) /
            ((m : ℂ) ^ 3 * ((m : ℂ) + δ)) := by
      rw [div_add_div _ _ hm3_ne hden_ne]
      congr 1
      have h4 : (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3 * (m : ℂ) ^ 3 =
          ((m : ℂ) - 1) * δ ^ 3 := by
        calc (((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3 * (m : ℂ) ^ 3
            = (((m : ℂ) - 1) / (m : ℂ) ^ 3 * (m : ℂ) ^ 3) * δ ^ 3 := by ring
          _ = ((m : ℂ) - 1) * δ ^ 3 := by rw [div_mul_cancel₀ _ hm3_ne]
      linear_combination h4
    rw [hrhs_div, div_eq_div_iff hden_ne (mul_ne_zero hm3_ne hden_ne)]
    ring
  rw [hrat]
  have htheta2 :
      (((m : ℂ) - 1) / (m : ℂ) ^ 2) * ((θ : ℂ) ^ 2 / 2) -
          (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (θ : ℂ) ^ 2 =
        (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * (θ : ℂ) ^ 2 := by
    have h2m3 : (2 * (m : ℂ) ^ 3) ≠ 0 := mul_ne_zero two_ne_zero hm3_ne
    have hlhs :
        (((m : ℂ) - 1) / (m : ℂ) ^ 2) * ((θ : ℂ) ^ 2 / 2) -
            (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (θ : ℂ) ^ 2 =
          (((m : ℂ) - 1) * (m : ℂ) * (θ : ℂ) ^ 2 - 2 * ((m : ℂ) - 1) * (θ : ℂ) ^ 2) /
            (2 * (m : ℂ) ^ 3) := by
      rw [eq_div_iff h2m3]
      have ha :
          (((m : ℂ) - 1) / (m : ℂ) ^ 2) * ((θ : ℂ) ^ 2 / 2) * (2 * (m : ℂ) ^ 3) =
            ((m : ℂ) - 1) * (m : ℂ) * (θ : ℂ) ^ 2 := by
        calc (((m : ℂ) - 1) / (m : ℂ) ^ 2) * ((θ : ℂ) ^ 2 / 2) * (2 * (m : ℂ) ^ 3)
            = (((m : ℂ) - 1) / (m : ℂ) ^ 2 * (m : ℂ) ^ 2) * ((θ : ℂ) ^ 2 / 2 * 2) * (m : ℂ) := by
              ring
          _ = ((m : ℂ) - 1) * (m : ℂ) * (θ : ℂ) ^ 2 := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hm_ne), div_mul_cancel₀ _ two_ne_zero]
              ring
      have hb :
          (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (θ : ℂ) ^ 2 * (2 * (m : ℂ) ^ 3) =
            2 * ((m : ℂ) - 1) * (θ : ℂ) ^ 2 := by
        calc (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (θ : ℂ) ^ 2 * (2 * (m : ℂ) ^ 3)
            = 2 * (((m : ℂ) - 1) / (m : ℂ) ^ 3 * (m : ℂ) ^ 3) * (θ : ℂ) ^ 2 := by ring
          _ = 2 * ((m : ℂ) - 1) * (θ : ℂ) ^ 2 := by rw [div_mul_cancel₀ _ hm3_ne]
      linear_combination ha - hb
    rw [hlhs]
    ring
  linear_combination -htheta2

private lemma norm_mobiusCircle_saddleRadius_taylor_le {m : ℕ} (hm : 3 ≤ m) {θ : ℝ}
    (hθ : |θ| ≤ 1) :
    ‖mobiusCircle (saddleRadius m) θ -
        (1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * (θ : ℂ) -
          (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * (θ : ℂ) ^ 2)‖ ≤
      12 * |θ| ^ 3 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm_pos : 0 < (m : ℝ) := by linarith
  set δ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hden_ge : 1 ≤ ‖(m : ℂ) + δ‖ := one_le_norm_natCast_add_cexp_sub_one hm θ
  rw [mobiusCircle_saddleRadius_taylor_identity hm θ]
  have hc2 : ‖((m : ℂ) - 1) / (m : ℂ) ^ 2‖ ≤ 1 := by
    have hcast : ((m : ℂ) - 1) / (m : ℂ) ^ 2 = ((((m : ℝ) - 1) / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    nlinarith
  have hc3 : ‖((m : ℂ) - 1) / (m : ℂ) ^ 3‖ ≤ 1 := by
    have hcast : ((m : ℂ) - 1) / (m : ℂ) ^ 3 = ((((m : ℝ) - 1) / (m : ℝ) ^ 3 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    have hm23 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hδ1 : ‖δ‖ ≤ 2 * |θ| := cexp_ofReal_mul_I_sub_one_le hθ
  have hδ2 : ‖δ - (θ : ℂ) * Complex.I‖ ≤ |θ| ^ 2 := by
    simpa only [δ] using cexp_ofReal_mul_I_taylor_one_le hθ
  have hδ3 : ‖δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2‖ ≤ |θ| ^ 3 := by
    simpa only [δ] using cexp_ofReal_mul_I_taylor_two_le hθ
  have hsq_diff : ‖δ ^ 2 + (θ : ℂ) ^ 2‖ ≤ 3 * |θ| ^ 3 := by
    have hfac : δ ^ 2 + (θ : ℂ) ^ 2 = (δ - (θ : ℂ) * Complex.I) * (δ + (θ : ℂ) * Complex.I) :=
      (calc (δ - (θ : ℂ) * Complex.I) * (δ + (θ : ℂ) * Complex.I)
          = δ ^ 2 - (θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = δ ^ 2 + (θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring).symm
    have hsum_bd : ‖δ + (θ : ℂ) * Complex.I‖ ≤ 3 * |θ| := by
      have htri := norm_add_le δ ((θ : ℂ) * Complex.I)
      have hI : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      linarith
    rw [hfac, Complex.norm_mul]
    calc ‖δ - (θ : ℂ) * Complex.I‖ * ‖δ + (θ : ℂ) * Complex.I‖
        ≤ |θ| ^ 2 * (3 * |θ|) :=
          mul_le_mul hδ2 hsum_bd (norm_nonneg _) (sq_nonneg _)
      _ = 3 * |θ| ^ 3 := by ring
  have hterm1 :
      ‖(((m : ℂ) - 1) / (m : ℂ) ^ 2) * (δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2)‖ ≤
        |θ| ^ 3 := by
    rw [Complex.norm_mul]
    calc ‖((m : ℂ) - 1) / (m : ℂ) ^ 2‖ * ‖δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2‖
        ≤ 1 * |θ| ^ 3 := mul_le_mul hc2 hδ3 (norm_nonneg _) zero_le_one
      _ = |θ| ^ 3 := one_mul _
  have hterm2 :
      ‖(((m : ℂ) - 1) / (m : ℂ) ^ 3) * (δ ^ 2 + (θ : ℂ) ^ 2)‖ ≤ 3 * |θ| ^ 3 := by
    rw [Complex.norm_mul]
    calc ‖((m : ℂ) - 1) / (m : ℂ) ^ 3‖ * ‖δ ^ 2 + (θ : ℂ) ^ 2‖
        ≤ 1 * (3 * |θ| ^ 3) := mul_le_mul hc3 hsq_diff (norm_nonneg _) zero_le_one
      _ = 3 * |θ| ^ 3 := one_mul _
  have hterm3 :
      ‖((((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3) / ((m : ℂ) + δ)‖ ≤ 8 * |θ| ^ 3 := by
    rw [Complex.norm_div, Complex.norm_mul, Complex.norm_pow]
    have hnum : ‖((m : ℂ) - 1) / (m : ℂ) ^ 3‖ * ‖δ‖ ^ 3 ≤ 8 * |θ| ^ 3 := by
      have hp3 : ‖δ‖ ^ 3 ≤ (2 * |θ|) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hδ1 3
      calc ‖((m : ℂ) - 1) / (m : ℂ) ^ 3‖ * ‖δ‖ ^ 3
          ≤ 1 * (2 * |θ|) ^ 3 := mul_le_mul hc3 hp3 (by positivity) zero_le_one
        _ = 8 * |θ| ^ 3 := by ring
    exact (div_le_self (by positivity) hden_ge).trans hnum
  have htri1 := norm_add_le
    ((((m : ℂ) - 1) / (m : ℂ) ^ 2) * (δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2) -
      (((m : ℂ) - 1) / (m : ℂ) ^ 3) * (δ ^ 2 + (θ : ℂ) ^ 2))
    (((((m : ℂ) - 1) / (m : ℂ) ^ 3) * δ ^ 3) / ((m : ℂ) + δ))
  have htri2 := norm_sub_le
    ((((m : ℂ) - 1) / (m : ℂ) ^ 2) * (δ - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2))
    ((((m : ℂ) - 1) / (m : ℂ) ^ 3) * (δ ^ 2 + (θ : ℂ) ^ 2))
  linarith

/-! ### Section 2: 1D Rescaled Fourier Integrals and Pointwise Gaussian Limits -/

private noncomputable def fourierPhase (m n : ℕ) (u φ : ℝ) : ℂ :=
  ((saddleTime m n + Real.sqrt (n : ℝ) * u : ℝ) : ℂ) *
      (mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ)) - 1 / (m : ℂ)) -
    (n : ℂ) * ((φ / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.I

private lemma continuous_mobiusCircle_saddleRadius {m : ℕ} (hm : 3 ≤ m) :
    Continuous (mobiusCircle (saddleRadius m)) := by
  have hr0 : 0 ≤ saddleRadius m := (saddleRadius_pos hm).le
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have h : mobiusCircle (saddleRadius m) = fun θ : ℝ ↦
      ((saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)) /
        (1 + (saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)) := by
    ext θ; exact mobiusCircle_def _ θ
  rw [h]
  refine (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).div
    (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))))
    fun θ ↦ ?_
  have hsub : 1 - saddleRadius m ≤
      ‖1 + (saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)‖ := by
    have hnorm : ‖(saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)‖ = saddleRadius m := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa only [norm_one, norm_neg, hnorm, sub_neg_eq_add] using
      norm_sub_norm_le (1 : ℂ) (-((saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)))
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le (sub_pos.mpr hr1) hsub).ne'

private lemma continuous_fourierPhase {m n : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    Continuous (fourierPhase m n u) := by
  unfold fourierPhase
  exact (continuous_const.mul
    (((continuous_mobiusCircle_saddleRadius hm).comp (continuous_id.div_const _)).sub
      continuous_const)).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul
      continuous_const)

private lemma normLag_scalar_cancel {m n : ℕ} (hm : 3 ≤ m) :
    ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) * (saddleRadius m : ℂ) ^ n) *
        (1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) := by
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (n : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul h2pi_pos.le (n : ℝ)
  have hsqrt_div : Real.sqrt (2 * Real.pi) / (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    field_simp [hne]
    exact Real.sq_sqrt h2pi_pos.le
  have hr_ne : (saddleRadius m : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne')
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hsqrt_mul, Complex.ofReal_mul]
  have h1 :
      ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * (saddleRadius m : ℂ) ^ n) *
          (1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) =
        ((Real.sqrt (2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) := by
    push_cast
    field_simp [hr_ne, h2pi_ne]
  rw [h1, hsqrt_div]
  push_cast
  rfl

private lemma normLagP_ofReal_eq_integral {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    (normLagP m n u : ℂ) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ φ : ℝ,
          Set.indicator (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))
            (fun φ ↦ Complex.exp (fourierPhase m n u φ)) φ := by
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set t : ℝ := saddleTime m n + Real.sqrt (n : ℝ) * u
  have hfour := lagPReal_eq_fourierIntegral hn t hr0 hr1
  rw [normLagP_def]
  push_cast
  rw [hfour, show -((saddleTime m n : ℂ) + (Real.sqrt (n : ℝ) : ℂ) * (u : ℂ)) / (m : ℂ) =
    ((-t / (m : ℝ) : ℝ) : ℂ) by dsimp only [t]; push_cast; ring, ← Complex.ofReal_exp]
  have hint_eq :
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((t : ℂ) * (((saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)) /
          (1 + (saddleRadius m : ℂ) * Complex.exp (θ * Complex.I))) -
            (n : ℂ) * θ * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [mobiusCircle_def]
  change ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) * (saddleRadius m : ℂ) ^ n *
      (Real.exp (-t / (m : ℝ)) : ℂ)) *
    ((1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) * _) = _
  rw [hint_eq]
  have hpref :
      ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) * (saddleRadius m : ℂ) ^ n *
          (Real.exp (-t / (m : ℝ)) : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) =
      ((1 / Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) *
        ((Real.exp (-t / (m : ℝ)) : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) :=
    by
      linear_combination
        (Real.exp (-t / (m : ℝ)) : ℂ) *
          (∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) *
          normLag_scalar_cancel (n := n) hm
  rw [hpref, ← intervalIntegral.integral_const_mul]
  have hpull :
      (∫ θ in (-Real.pi)..Real.pi,
        (Real.exp (-t / (m : ℝ)) : ℂ) *
          Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((t : ℂ) * (mobiusCircle (saddleRadius m) θ - 1 / (m : ℂ)) -
          (n : ℂ) * θ * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hpull]
  have hsub_div := intervalIntegral.integral_comp_div
    (f := fun θ : ℝ ↦
      Complex.exp ((t : ℂ) * (mobiusCircle (saddleRadius m) θ - 1 / (m : ℂ)) -
        (n : ℂ) * θ * Complex.I))
    (a := -Real.pi * Real.sqrt (n : ℝ)) (b := Real.pi * Real.sqrt (n : ℝ)) hsqrt_pos.ne'
  rw [mul_div_cancel_right₀ _ hsqrt_pos.ne', mul_div_cancel_right₀ _ hsqrt_pos.ne',
    Complex.real_smul] at hsub_div
  rw [mul_assoc (1 / Real.sqrt (2 * Real.pi) : ℂ), ← hsub_div,
    intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hsqrt_pos]),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  rfl

private lemma normLagQ_ofReal_eq_integral {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    (normLagQ m n u : ℂ) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ φ : ℝ,
          Set.indicator (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))
            (fun φ ↦ mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ)) *
              Complex.exp (fourierPhase m n u φ)) φ := by
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set t : ℝ := saddleTime m n + Real.sqrt (n : ℝ) * u
  have hfour := lagQReal_eq_fourierIntegral hn t hr0 hr1
  rw [normLagQ_def]
  push_cast
  rw [hfour, show -((saddleTime m n : ℂ) + (Real.sqrt (n : ℝ) : ℂ) * (u : ℂ)) / (m : ℂ) =
    ((-t / (m : ℝ) : ℝ) : ℂ) by dsimp only [t]; push_cast; ring, ← Complex.ofReal_exp]
  have hint_eq :
      (∫ θ in (-Real.pi)..Real.pi,
        (((saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)) /
          (1 + (saddleRadius m : ℂ) * Complex.exp (θ * Complex.I))) *
          Complex.exp ((t : ℂ) * (((saddleRadius m : ℂ) * Complex.exp (θ * Complex.I)) /
            (1 + (saddleRadius m : ℂ) * Complex.exp (θ * Complex.I))) -
              (n : ℂ) * θ * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi,
        mobiusCircle (saddleRadius m) θ *
          Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [mobiusCircle_def]
  change ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) * (saddleRadius m : ℂ) ^ n *
      (Real.exp (-t / (m : ℝ)) : ℂ)) *
    ((1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) * _) = _
  rw [hint_eq]
  have hpref :
      ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ) * (saddleRadius m : ℂ) ^ n *
          (Real.exp (-t / (m : ℝ)) : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ) * (saddleRadius m : ℂ) ^ n)) *
          ∫ θ in (-Real.pi)..Real.pi,
            mobiusCircle (saddleRadius m) θ *
              Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) =
      ((1 / Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) *
        ((Real.exp (-t / (m : ℝ)) : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            mobiusCircle (saddleRadius m) θ *
              Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) :=
    by
      linear_combination
        (Real.exp (-t / (m : ℝ)) : ℂ) *
          (∫ θ in (-Real.pi)..Real.pi,
            mobiusCircle (saddleRadius m) θ *
              Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I)) *
          normLag_scalar_cancel (n := n) hm
  rw [hpref, ← intervalIntegral.integral_const_mul]
  have hpull :
      (∫ θ in (-Real.pi)..Real.pi,
        (Real.exp (-t / (m : ℝ)) : ℂ) *
          (mobiusCircle (saddleRadius m) θ *
            Complex.exp ((t : ℂ) * mobiusCircle (saddleRadius m) θ - (n : ℂ) * θ * Complex.I))) =
      ∫ θ in (-Real.pi)..Real.pi,
        mobiusCircle (saddleRadius m) θ *
          Complex.exp ((t : ℂ) * (mobiusCircle (saddleRadius m) θ - 1 / (m : ℂ)) -
            (n : ℂ) * θ * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hpull]
  have hsub_div := intervalIntegral.integral_comp_div
    (f := fun θ : ℝ ↦
      mobiusCircle (saddleRadius m) θ *
        Complex.exp ((t : ℂ) * (mobiusCircle (saddleRadius m) θ - 1 / (m : ℂ)) -
          (n : ℂ) * θ * Complex.I))
    (a := -Real.pi * Real.sqrt (n : ℝ)) (b := Real.pi * Real.sqrt (n : ℝ)) hsqrt_pos.ne'
  rw [mul_div_cancel_right₀ _ hsqrt_pos.ne', mul_div_cancel_right₀ _ hsqrt_pos.ne',
    Complex.real_smul] at hsub_div
  rw [mul_assoc (1 / Real.sqrt (2 * Real.pi) : ℂ), ← hsub_div,
    intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hsqrt_pos]),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  rfl

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
  have h : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) = fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) := by
    ext n; exact Real.sqrt_eq_rpow (n : ℝ)
  rw [h]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_sqrt_natCast_zero :
    Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop

private lemma tendsto_fourierPhase {m : ℕ} (hm : 3 ≤ m) (u φ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ fourierPhase m n u φ) Filter.atTop
      (nhds (Complex.I * ((u * ((m : ℝ) - 1) / (m : ℝ) ^ 2 : ℝ) : ℂ) * (φ : ℂ) -
        (((m : ℝ) - 2) / (2 * (m : ℝ)) : ℂ) * (φ : ℂ) ^ 2)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  set L : ℂ := Complex.I * ((u * ((m : ℝ) - 1) / (m : ℝ) ^ 2 : ℝ) : ℂ) * (φ : ℂ) -
    (((m : ℝ) - 2) / (2 * (m : ℝ)) : ℂ) * (φ : ℂ) ^ 2
  let quadErr : ℕ → ℂ := fun n ↦
    -(((u * ((m : ℝ) - 2) * ((m : ℝ) - 1) / (2 * (m : ℝ) ^ 3) * φ ^ 2 : ℝ) : ℂ) *
      ((Real.sqrt (n : ℝ))⁻¹ : ℂ))
  let remErr : ℕ → ℂ := fun n ↦
    ((saddleTime m n + Real.sqrt (n : ℝ) * u : ℝ) : ℂ) *
      (mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ)) -
        (1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I *
            ((φ / Real.sqrt (n : ℝ) : ℝ) : ℂ) -
          (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) *
            ((φ / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2))
  have hdecomp : ∀ n : ℕ, 1 ≤ n → fourierPhase m n u φ = L + quadErr n + remErr n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hsq_sqrt : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt hn_pos.le
    have hm_cne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_cne : (m : ℂ) - 1 ≠ 0 := by exact_mod_cast hm1_pos.ne'
    unfold fourierPhase
    dsimp only [L, quadErr, remErr]
    rw [saddleTime_def]
    push_cast
    set s : ℂ := (Real.sqrt (n : ℝ) : ℂ)
    set w : ℂ := mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))
    have h1 :
        ((m : ℂ) ^ 2 / ((m : ℂ) - 1) * (n : ℂ) + s * (u : ℂ)) *
            ((((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * ((φ : ℂ) / s) -
              (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * ((φ : ℂ) / s) ^ 2) -
          (n : ℂ) * ((φ : ℂ) / s) * Complex.I =
        Complex.I * ((u : ℂ) * ((m : ℂ) - 1) / (m : ℂ) ^ 2) * (φ : ℂ) -
          (((m : ℂ) - 2) / (2 * (m : ℂ))) * (φ : ℂ) ^ 2 -
          ((u : ℂ) * ((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3) * (φ : ℂ) ^ 2) * s⁻¹ := by
      have ha :
          ((m : ℂ) ^ 2 / ((m : ℂ) - 1) * (n : ℂ)) *
              ((((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * ((φ : ℂ) / s)) =
            (n : ℂ) * ((φ : ℂ) / s) * Complex.I := by
        field_simp [hm_cne, hm1_cne, hsqrt_ne]
      have hb :
          (s * (u : ℂ)) * ((((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I * ((φ : ℂ) / s)) =
            Complex.I * ((u : ℂ) * ((m : ℂ) - 1) / (m : ℂ) ^ 2) * (φ : ℂ) := by
        field_simp [hm_cne, hsqrt_ne]
      have hc :
          ((m : ℂ) ^ 2 / ((m : ℂ) - 1) * (n : ℂ)) *
              ((((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * ((φ : ℂ) / s) ^ 2) =
            (((m : ℂ) - 2) / (2 * (m : ℂ))) * (φ : ℂ) ^ 2 := by
        rw [div_pow, hsq_sqrt]
        field_simp [hm_cne, hm1_cne, (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
      have hd :
          (s * (u : ℂ)) *
              ((((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) * ((φ : ℂ) / s) ^ 2) =
            ((u : ℂ) * ((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3) * (φ : ℂ) ^ 2) * s⁻¹ := by
        rw [div_pow]
        field_simp [hm_cne, hsqrt_ne]
      linear_combination ha + hb - hc - hd
    linear_combination h1
  have hquad_zero : Filter.Tendsto quadErr Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_sqrt_natCast_zero
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using hcomp
    simpa [quadErr] using (h0.const_mul _).neg
  have hrem_zero : Filter.Tendsto remErr Filter.atTop (nhds 0) := by
    let upper : ℕ → ℝ := fun n ↦
      12 * |φ| ^ 3 * (((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * (Real.sqrt (n : ℝ))⁻¹ +
        |u| * ((Real.sqrt (n : ℝ))⁻¹) ^ 2)
    have hupper_zero : Filter.Tendsto upper Filter.atTop (nhds 0) := by
      have h1 := tendsto_inv_sqrt_natCast_zero.const_mul ((m : ℝ) ^ 2 / ((m : ℝ) - 1))
      have h2 := (tendsto_inv_sqrt_natCast_zero.pow 2).const_mul |u|
      simpa [upper] using (h1.add h2).const_mul (12 * |φ| ^ 3)
    refine squeeze_zero_norm' ?_ hupper_zero
    have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    have hev2 : ∀ᶠ n : ℕ in Filter.atTop, |φ| ≤ Real.sqrt (n : ℝ) :=
      tendsto_sqrt_natCast_atTop.eventually_ge_atTop |φ|
    filter_upwards [hev1, hev2] with n hn hφn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hθ_le : |φ / Real.sqrt (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
      exact hφn
    have htaylor := norm_mobiusCircle_saddleRadius_taylor_le hm hθ_le
    dsimp only [remErr, upper]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs_t :
        |saddleTime m n + Real.sqrt (n : ℝ) * u| ≤
          ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * (n : ℝ) + Real.sqrt (n : ℝ) * |u| := by
      have htri := abs_add_le (saddleTime m n) (Real.sqrt (n : ℝ) * u)
      rw [abs_of_pos (saddleTime_pos hm hn), abs_mul, abs_of_pos hsqrt_pos] at htri
      exact htri.trans_eq (by rw [saddleTime_def])
    calc |saddleTime m n + Real.sqrt (n : ℝ) * u| *
          ‖mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ)) -
            (1 / (m : ℂ) + (((m : ℂ) - 1) / (m : ℂ) ^ 2) * Complex.I *
                ((φ / Real.sqrt (n : ℝ) : ℝ) : ℂ) -
              (((m : ℂ) - 2) * ((m : ℂ) - 1) / (2 * (m : ℂ) ^ 3)) *
                ((φ / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2)‖
        ≤ (((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * (n : ℝ) + Real.sqrt (n : ℝ) * |u|) *
            (12 * |φ / Real.sqrt (n : ℝ)| ^ 3) :=
          mul_le_mul habs_t htaylor (norm_nonneg _) (by positivity)
      _ = 12 * |φ| ^ 3 * (((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * (Real.sqrt (n : ℝ))⁻¹ +
            |u| * ((Real.sqrt (n : ℝ))⁻¹) ^ 2) := by
          rw [abs_div, abs_of_pos hsqrt_pos, div_pow]
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
          field_simp [hne, hm1_pos.ne']
          linear_combination -((m : ℝ) ^ 2 * |φ| ^ 3) * hsq
  have hsum : Filter.Tendsto (fun n : ℕ ↦ L + quadErr n + remErr n) Filter.atTop (nhds L) := by
    simpa using (tendsto_const_nhds.add hquad_zero).add hrem_zero
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hdecomp n hn).symm

private lemma norm_fourierPhase_cexp_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) {u φ : ℝ}
    (hu : |u| ≤ Real.sqrt (n : ℝ))
    (hφ : φ ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))) :
    ‖Complex.exp (fourierPhase m n u φ)‖ ≤
      Real.exp (-circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have hc_pos : 0 < circleDecayConst (saddleRadius m) (saddleRadius m) :=
    circleDecayConst_pos hr0 hr0.le hr1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hθ : |φ / Real.sqrt (n : ℝ)| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    exact abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩
  have hre_le := re_mobiusCircle_le_sub_sq hr0 le_rfl le_rfl hr1 hθ
  rw [saddleRadius_div_one_add hm] at hre_le
  set t : ℝ := saddleTime m n + Real.sqrt (n : ℝ) * u
  have ht_ge_n : (n : ℝ) ≤ t := by
    have h1 : 2 * (n : ℝ) ≤ saddleTime m n := by
      rw [saddleTime_def]
      have hcoef : (2 : ℝ) ≤ (m : ℝ) ^ 2 / ((m : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef hn_pos.le
    have h2 : -(n : ℝ) ≤ Real.sqrt (n : ℝ) * u := by
      have hlo : -Real.sqrt (n : ℝ) ≤ u := (abs_le.mp hu).1
      calc -(n : ℝ) = Real.sqrt (n : ℝ) * (-Real.sqrt (n : ℝ)) := by
            rw [mul_neg, Real.mul_self_sqrt hn_pos.le]
        _ ≤ Real.sqrt (n : ℝ) * u := mul_le_mul_of_nonneg_left hlo hsqrt_pos.le
    dsimp only [t]
    linarith
  have hre_phase :
      (fourierPhase m n u φ).re =
        t * ((mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))).re - 1 / (m : ℝ)) := by
    unfold fourierPhase
    have h1m : (1 / (m : ℂ)).re = 1 / (m : ℝ) := by
      rw [show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.natCast_re, Complex.natCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, h1m]
    rfl
  rw [Complex.norm_exp, hre_phase]
  refine Real.exp_le_exp.mpr ?_
  have hdiff_le :
      (mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))).re - 1 / (m : ℝ) ≤
        -circleDecayConst (saddleRadius m) (saddleRadius m) * (φ / Real.sqrt (n : ℝ)) ^ 2 := by
    linarith
  have hrhs_nonpos :
      -circleDecayConst (saddleRadius m) (saddleRadius m) * (φ / Real.sqrt (n : ℝ)) ^ 2 ≤ 0 := by
    have : 0 ≤ circleDecayConst (saddleRadius m) (saddleRadius m) *
        (φ / Real.sqrt (n : ℝ)) ^ 2 := by positivity
    linarith
  calc t * ((mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))).re - 1 / (m : ℝ))
      ≤ t * (-circleDecayConst (saddleRadius m) (saddleRadius m) *
          (φ / Real.sqrt (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_le (hn_pos.le.trans ht_ge_n)
    _ ≤ (n : ℝ) * (-circleDecayConst (saddleRadius m) (saddleRadius m) *
          (φ / Real.sqrt (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonpos_right ht_ge_n hrhs_nonpos
    _ = -circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']

private lemma fourierIntegral_gaussian_real {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫ φ : ℝ,
        Complex.exp (Complex.I * (t : ℂ) * (φ : ℂ)) *
          Complex.exp (-(b : ℂ) * (φ : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / b) * Real.exp (-t ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  rw [fourierIntegral_gaussian hb_re (t : ℂ)]
  have hpi_b_pos : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have h1 : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi_b_pos.le]
    push_cast
    rfl
  have h2 : Complex.exp (-(t : ℂ) ^ 2 / (4 * (b : ℂ))) =
      (Real.exp (-t ^ 2 / (4 * b)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.ofReal_mul]

private lemma normLag_gaussian_factor_eq {m : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (Real.pi / (((m : ℝ) - 2) / (2 * (m : ℝ)))) *
          Real.exp (-(u * ((m : ℝ) - 1) / (m : ℝ) ^ 2) ^ 2 /
            (4 * (((m : ℝ) - 2) / (2 * (m : ℝ)))))) =
      Real.sqrt ((m : ℝ) / ((m : ℝ) - 2)) *
        Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_b :
      Real.pi / (((m : ℝ) - 2) / (2 * (m : ℝ))) = (2 * Real.pi) * ((m : ℝ) / ((m : ℝ) - 2)) := by
    field_simp [hm_pos.ne', hm2_pos.ne']
  have hsqrt_cancel :
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (((m : ℝ) - 2) / (2 * (m : ℝ)))) =
        Real.sqrt ((m : ℝ) / ((m : ℝ) - 2)) := by
    rw [hpi_b, Real.sqrt_mul h2pi_pos.le]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    field_simp [hne]
  have hexp_eq :
      -(u * ((m : ℝ) - 1) / (m : ℝ) ^ 2) ^ 2 / (4 * (((m : ℝ) - 2) / (2 * (m : ℝ)))) =
        -(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2 := by
    field_simp [hm_pos.ne', hm2_pos.ne']
    ring
  rw [← mul_assoc, hsqrt_cancel, hexp_eq]

/-- Pointwise 1D Gaussian limit of `normLagP m n u` as `n → ∞` for fixed `m ≥ 3` and `u : ℝ`. -/
theorem tendsto_normLagP {m : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ normLagP m n u) Filter.atTop
      (nhds (Real.sqrt ((m : ℝ) / ((m : ℝ) - 2)) *
        Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2))) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have hc_pos : 0 < circleDecayConst (saddleRadius m) (saddleRadius m) :=
    circleDecayConst_pos hr0 hr0.le hr1
  let b : ℝ := ((m : ℝ) - 2) / (2 * (m : ℝ))
  let ξ : ℝ := u * ((m : ℝ) - 1) / (m : ℝ) ^ 2
  have hb_pos : 0 < b := div_pos hm2_pos (mul_pos two_pos hm_pos)
  let F : ℕ → ℝ → ℂ := fun n φ ↦
    Set.indicator (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))
      (fun ψ ↦ Complex.exp (fourierPhase m n u ψ)) φ
  let f : ℝ → ℂ := fun φ ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (φ : ℂ)) * Complex.exp (-(b : ℂ) * (φ : ℂ) ^ 2)
  let bound : ℝ → ℝ := fun φ ↦
    Real.exp (-circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2)
  have hF_meas : ∀ᶠ n : ℕ in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F n) :=
    Filter.Eventually.of_forall fun n ↦
      ((Complex.continuous_exp.comp (continuous_fourierPhase hm u)).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ φ : ℝ, ‖F n φ‖ ≤ bound φ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      tendsto_sqrt_natCast_atTop.eventually_ge_atTop |u|] with n hn hu
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    dsimp only [F, bound]
    by_cases hφ : φ ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))
    · rw [Set.indicator_of_mem hφ]
      exact norm_fourierPhase_cexp_le hm hn hu hφ
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact (Real.exp_pos _).le
  have h_lim : ∀ᵐ φ : ℝ, Filter.Tendsto (fun n ↦ F n φ) Filter.atTop (nhds (f φ)) := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    have hphase := (Complex.continuous_exp.tendsto _).comp (tendsto_fourierPhase hm u φ)
    have htarget :
        Complex.exp (Complex.I * ((u * ((m : ℝ) - 1) / (m : ℝ) ^ 2 : ℝ) : ℂ) * (φ : ℂ) -
            (((m : ℝ) - 2) / (2 * (m : ℝ)) : ℂ) * (φ : ℂ) ^ 2) = f φ := by
      dsimp only [f, b, ξ]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [htarget] at hphase
    refine hphase.congr' ?_
    have h2 :=
      (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_sqrt_natCast_atTop).eventually_gt_atTop
        |φ|
    filter_upwards [h2] with n hn_gt
    have hmem : φ ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) := by
      have hlt := abs_lt.mp hn_gt
      exact ⟨by linarith [hlt.1], hlt.2.le⟩
    dsimp only [F, Function.comp_def]
    rw [Set.indicator_of_mem hmem]
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas
    h_bound (integrable_exp_neg_mul_sq hc_pos) h_lim
  have hfourier_eval : ∫ φ : ℝ, f φ =
      ((Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ) :=
    fourierIntegral_gaussian_real hb_pos ξ
  rw [hfourier_eval] at hint_lim
  have hmul_lim := hint_lim.const_mul (1 / Real.sqrt (2 * Real.pi) : ℂ)
  have hlim_c : Filter.Tendsto (fun n : ℕ ↦ (normLagP m n u : ℂ)) Filter.atTop
      (nhds (((1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b))) : ℝ) : ℂ)) := by
    have hrhs :
        (1 / Real.sqrt (2 * Real.pi) : ℂ) *
            ((Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ) =
          (((1 / Real.sqrt (2 * Real.pi)) *
            (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hrhs] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (normLagP_ofReal_eq_integral hm hn u).symm
  have hlim_r : Filter.Tendsto (fun n : ℕ ↦ normLagP m n u) Filter.atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b))))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim_c
  rwa [normLag_gaussian_factor_eq hm u] at hlim_r

/-- Pointwise 1D Gaussian limit of `normLagQ m n u` as `n → ∞` for fixed `m ≥ 3` and `u : ℝ`. -/
theorem tendsto_normLagQ {m : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ normLagQ m n u) Filter.atTop
      (nhds ((1 / (m : ℝ)) * Real.sqrt ((m : ℝ) / ((m : ℝ) - 2)) *
        Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2))) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
  have hr0 : 0 < saddleRadius m := saddleRadius_pos hm
  have hr1 : saddleRadius m < 1 := saddleRadius_lt_one hm
  have hc_pos : 0 < circleDecayConst (saddleRadius m) (saddleRadius m) :=
    circleDecayConst_pos hr0 hr0.le hr1
  let b : ℝ := ((m : ℝ) - 2) / (2 * (m : ℝ))
  let ξ : ℝ := u * ((m : ℝ) - 1) / (m : ℝ) ^ 2
  have hb_pos : 0 < b := div_pos hm2_pos (mul_pos two_pos hm_pos)
  have hw_cont : Continuous (mobiusCircle (saddleRadius m)) :=
    continuous_mobiusCircle_saddleRadius hm
  let F : ℕ → ℝ → ℂ := fun n φ ↦
    Set.indicator (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))
      (fun ψ ↦ mobiusCircle (saddleRadius m) (ψ / Real.sqrt (n : ℝ)) *
        Complex.exp (fourierPhase m n u ψ)) φ
  let f : ℝ → ℂ := fun φ ↦
    (1 / (m : ℂ)) *
      (Complex.exp (Complex.I * (ξ : ℂ) * (φ : ℂ)) * Complex.exp (-(b : ℂ) * (φ : ℂ) ^ 2))
  let bound : ℝ → ℝ := fun φ ↦
    Real.exp (-circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2)
  have hF_meas : ∀ᶠ n : ℕ in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F n) :=
    Filter.Eventually.of_forall fun n ↦
      (((hw_cont.comp (continuous_id.div_const _)).mul
        (Complex.continuous_exp.comp (continuous_fourierPhase hm u))).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ φ : ℝ, ‖F n φ‖ ≤ bound φ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      tendsto_sqrt_natCast_atTop.eventually_ge_atTop |u|] with n hn hu
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    dsimp only [F, bound]
    by_cases hφ : φ ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))
    · rw [Set.indicator_of_mem hφ, Complex.norm_mul]
      have hw_le : ‖mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))‖ ≤ 1 := by
        have h1 : ‖mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))‖ ≤
            saddleRadius m / (1 - saddleRadius m) :=
          norm_mobius_circle_le hr0 hr1 _
        rw [saddleRadius_div_one_sub hm] at h1
        exact h1.trans ((div_le_one hm2_pos).mpr (by linarith))
      calc ‖mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))‖ *
            ‖Complex.exp (fourierPhase m n u φ)‖
          ≤ 1 * Real.exp (-circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2) :=
            mul_le_mul hw_le (norm_fourierPhase_cexp_le hm hn hu hφ) (norm_nonneg _) zero_le_one
        _ = Real.exp (-circleDecayConst (saddleRadius m) (saddleRadius m) * φ ^ 2) := one_mul _
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact (Real.exp_pos _).le
  have h_lim : ∀ᵐ φ : ℝ, Filter.Tendsto (fun n ↦ F n φ) Filter.atTop (nhds (f φ)) := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    have hθ_zero : Filter.Tendsto (fun n : ℕ ↦ φ / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_sqrt_natCast_zero.const_mul φ
    have hw_lim : Filter.Tendsto
        (fun n : ℕ ↦ mobiusCircle (saddleRadius m) (φ / Real.sqrt (n : ℝ))) Filter.atTop
        (nhds (1 / (m : ℂ))) := by
      have hw0 : mobiusCircle (saddleRadius m) 0 = 1 / (m : ℂ) := by
        rw [mobiusCircle_saddleRadius_eq_div hm 0]
        simp
      rw [← hw0]
      exact (hw_cont.tendsto 0).comp hθ_zero
    have hphase := (Complex.continuous_exp.tendsto _).comp (tendsto_fourierPhase hm u φ)
    have htarget :
        Complex.exp (Complex.I * ((u * ((m : ℝ) - 1) / (m : ℝ) ^ 2 : ℝ) : ℂ) * (φ : ℂ) -
            (((m : ℝ) - 2) / (2 * (m : ℝ)) : ℂ) * (φ : ℂ) ^ 2) =
          Complex.exp (Complex.I * (ξ : ℂ) * (φ : ℂ)) *
            Complex.exp (-(b : ℂ) * (φ : ℂ) ^ 2) := by
      dsimp only [b, ξ]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [htarget] at hphase
    have hprod := hw_lim.mul hphase
    refine hprod.congr' ?_
    have h2 :=
      (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_sqrt_natCast_atTop).eventually_gt_atTop
        |φ|
    filter_upwards [h2] with n hn_gt
    have hmem : φ ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) := by
      have hlt := abs_lt.mp hn_gt
      exact ⟨by linarith [hlt.1], hlt.2.le⟩
    dsimp only [F, Function.comp_def]
    rw [Set.indicator_of_mem hmem]
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas
    h_bound (integrable_exp_neg_mul_sq hc_pos) h_lim
  have hfourier_eval : ∫ φ : ℝ, f φ =
      (1 / (m : ℂ)) * ((Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, fourierIntegral_gaussian_real hb_pos ξ]
  rw [hfourier_eval] at hint_lim
  have hmul_lim := hint_lim.const_mul (1 / Real.sqrt (2 * Real.pi) : ℂ)
  have hlim_c : Filter.Tendsto (fun n : ℕ ↦ (normLagQ m n u : ℂ)) Filter.atTop
      (nhds (((1 / (m : ℝ)) * ((1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)))) : ℝ) : ℂ)) := by
    have hrhs :
        (1 / Real.sqrt (2 * Real.pi) : ℂ) *
            ((1 / (m : ℂ)) * ((Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ)) =
          (((1 / (m : ℝ)) * ((1 / Real.sqrt (2 * Real.pi)) *
            (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrhs] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (normLagQ_ofReal_eq_integral hm hn u).symm
  have hlim_r : Filter.Tendsto (fun n : ℕ ↦ normLagQ m n u) Filter.atTop
      (nhds ((1 / (m : ℝ)) * ((1 / Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)))))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim_c
  rw [normLag_gaussian_factor_eq hm u, ← mul_assoc] at hlim_r
  exact hlim_r

/-! ### Section 3: Product Factorization and Central Window Limit -/

/-- Exact factorization of `normalizedIntegrand m n u` into `normLagQ` and `normLagP` for
`3 ≤ m` and `1 ≤ n`. -/
theorem normalizedIntegrand_eq_mul_normLag {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    normalizedIntegrand m n u =
      (1 / Real.sqrt (2 * Real.pi)) * normLagQ m n u ^ 2 * normLagP m n u ^ (m - 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 2 + (m - 2) = m := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pin_pos : 0 < 2 * Real.pi * (n : ℝ) := mul_pos h2pi_pos hn_pos
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm_pos : 0 < (m : ℝ) := by linarith
  set t : ℝ := saddleTime m n + Real.sqrt (n : ℝ) * u
  set S : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ)) * saddleRadius m ^ n * Real.exp (-t / (m : ℝ))
  have hSm :
      (1 / Real.sqrt (2 * Real.pi)) * S ^ m =
        asymptoticScale m n * Real.sqrt (n : ℝ) * Real.exp (-t) := by
    dsimp only [S]
    rw [mul_pow, mul_pow]
    have hexp_m : (Real.exp (-t / (m : ℝ))) ^ m = Real.exp (-t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hm_pos.ne']
    have hrad_m : (saddleRadius m ^ n) ^ m = (((m : ℝ) - 1) ^ (m * n))⁻¹ := by
      rw [saddleRadius_def, one_div, ← pow_mul, mul_comm n m, inv_pow]
    have hsqrt_m :
        (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m =
          (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) * Real.sqrt (n : ℝ) := by
      have hpow_rpow :
          (Real.sqrt (2 * Real.pi * (n : ℝ))) ^ m =
            (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow (2 * Real.pi * (n : ℝ)), ← Real.rpow_natCast _ m,
          ← Real.rpow_mul h2pin_pos.le,
          show (1 / (2 : ℝ)) * (m : ℝ) = ((m : ℝ) - 1) / 2 + 1 / 2 by ring,
          Real.rpow_add h2pin_pos, ← Real.sqrt_eq_rpow, Real.sqrt_mul h2pi_pos.le]
      rw [hpow_rpow]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
      field_simp [hne]
    rw [hexp_m, hrad_m, ← mul_assoc (1 / Real.sqrt (2 * Real.pi)),
      ← mul_assoc (1 / Real.sqrt (2 * Real.pi)), hsqrt_m, asymptoticScale_def]
    ring
  rw [normalizedIntegrand_def, laplaceIntegrand_def, normLagQ_def, normLagP_def]
  change asymptoticScale m n * Real.sqrt (n : ℝ) *
      (Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)) =
    1 / Real.sqrt (2 * Real.pi) * (S * lagQReal n t) ^ 2 * (S * lagPReal n t) ^ (m - 2)
  have hpow_S : S ^ 2 * S ^ (m - 2) = S ^ m := by rw [← pow_add, hm2]
  calc asymptoticScale m n * Real.sqrt (n : ℝ) *
        (Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2))
      = (asymptoticScale m n * Real.sqrt (n : ℝ) * Real.exp (-t)) *
          (lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)) := by ring
    _ = ((1 / Real.sqrt (2 * Real.pi)) * S ^ m) *
          (lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)) := by rw [← hSm]
    _ = (1 / Real.sqrt (2 * Real.pi)) * (S ^ 2 * S ^ (m - 2)) *
          (lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)) := by rw [hpow_S]
    _ = 1 / Real.sqrt (2 * Real.pi) * (S * lagQReal n t) ^ 2 *
          (S * lagPReal n t) ^ (m - 2) := by ring

/-- Pointwise Gaussian limit of `normalizedIntegrand m n u` as `n → ∞` for fixed `m ≥ 3` and
`u : ℝ`. -/
theorem tendsto_normalizedIntegrand {m : ℕ} (hm : 3 ≤ m) (u : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ normalizedIntegrand m n u) Filter.atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) *
        ((m : ℝ) / ((m : ℝ) - 2)) ^ ((m : ℝ) / 2) *
        Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 2)) * u ^ 2))) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 2 + (m - 2) = m := by omega
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
  set G : ℝ := Real.sqrt ((m : ℝ) / ((m : ℝ) - 2)) *
    Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2)
  have hQ := (tendsto_normLagQ hm u).pow 2
  have hP := (tendsto_normLagP hm u).pow (m - 2)
  have hprod := ((tendsto_const_nhds (x := 1 / Real.sqrt (2 * Real.pi))).mul hQ).mul hP
  have htarget :
      1 / Real.sqrt (2 * Real.pi) * ((1 / (m : ℝ)) * G) ^ 2 * G ^ (m - 2) =
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) *
          ((m : ℝ) / ((m : ℝ) - 2)) ^ ((m : ℝ) / 2) *
          Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 2)) * u ^ 2) := by
    have hGm : G ^ 2 * G ^ (m - 2) = G ^ m := by rw [← pow_add, hm2]
    have hGm_eval :
        G ^ m = ((m : ℝ) / ((m : ℝ) - 2)) ^ ((m : ℝ) / 2) *
          Real.exp (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 2)) * u ^ 2) := by
      dsimp only [G]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hsqrt_pow :
          (Real.sqrt ((m : ℝ) / ((m : ℝ) - 2))) ^ m =
            ((m : ℝ) / ((m : ℝ) - 2)) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m,
          ← Real.rpow_mul (div_pos hm_pos hm2_pos).le]
        congr 1
        ring
      have hexp_pow :
          (m : ℝ) * (-(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 3)) * u ^ 2) =
            -(((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 2)) * u ^ 2 := by
        field_simp [hm_pos.ne', hm2_pos.ne']
      rw [hsqrt_pow, hexp_pow]
    calc 1 / Real.sqrt (2 * Real.pi) * ((1 / (m : ℝ)) * G) ^ 2 * G ^ (m - 2)
        = (1 / Real.sqrt (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) * (G ^ 2 * G ^ (m - 2)) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) * G ^ m := by rw [hGm]
      _ = _ := by rw [hGm_eval]; ring
  have hprod' :
      Filter.Tendsto
        (fun n : ℕ ↦ 1 / Real.sqrt (2 * Real.pi) * normLagQ m n u ^ 2 * normLagP m n u ^ (m - 2))
        Filter.atTop
        (nhds (1 / Real.sqrt (2 * Real.pi) * ((1 / (m : ℝ)) * G) ^ 2 * G ^ (m - 2))) := by
    simpa only [G, mul_assoc] using hprod
  rw [htarget] at hprod'
  refine hprod'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (normalizedIntegrand_eq_mul_normLag hm hn u).symm

private lemma central_window_eq_indicator_integral {m n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) :
    asymptoticScale m n *
        ∫ t in Set.Icc (saddleTime m n - η * (n : ℝ)) (saddleTime m n + η * (n : ℝ)),
          laplaceIntegrand m n t =
      ∫ u : ℝ,
        Set.indicator (Set.Icc (-(η * Real.sqrt (n : ℝ))) (η * Real.sqrt (n : ℝ)))
          (normalizedIntegrand m n) u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set a : ℝ := -(η * Real.sqrt (n : ℝ))
  set b : ℝ := η * Real.sqrt (n : ℝ)
  have hab : a ≤ b := by dsimp only [a, b]; linarith [mul_pos hη0 hsqrt_pos]
  have ha_map : Real.sqrt (n : ℝ) * a + saddleTime m n = saddleTime m n - η * (n : ℝ) := by
    dsimp only [a]
    calc Real.sqrt (n : ℝ) * -(η * Real.sqrt (n : ℝ)) + saddleTime m n
        = saddleTime m n - η * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = saddleTime m n - η * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hb_map : Real.sqrt (n : ℝ) * b + saddleTime m n = saddleTime m n + η * (n : ℝ) := by
    dsimp only [b]
    calc Real.sqrt (n : ℝ) * (η * Real.sqrt (n : ℝ)) + saddleTime m n
        = saddleTime m n + η * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = saddleTime m n + η * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hab_t : saddleTime m n - η * (n : ℝ) ≤ saddleTime m n + η * (n : ℝ) := by
    linarith [mul_pos hη0 hn_pos]
  have hcomp := intervalIntegral.mul_integral_comp_mul_add
    (a := a) (b := b) (c := Real.sqrt (n : ℝ)) (d := saddleTime m n) (f := laplaceIntegrand m n)
  rw [ha_map, hb_map] at hcomp
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_t,
    ← hcomp, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  have hcongr :
      (∫ u in a..b,
        asymptoticScale m n * Real.sqrt (n : ℝ) *
          laplaceIntegrand m n (Real.sqrt (n : ℝ) * u + saddleTime m n)) =
      ∫ u in a..b, normalizedIntegrand m n u :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [normalizedIntegrand_def, add_comm (saddleTime m n)]
  rw [hcongr, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_indicator measurableSet_Icc]

private lemma continuous_normalizedIntegrand (m n : ℕ) :
    Continuous (normalizedIntegrand m n) := by
  have hlap : Continuous (laplaceIntegrand m n) := by
    have h : laplaceIntegrand m n =
        fun t : ℝ ↦ Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2) := by
      ext t; exact laplaceIntegrand_def m n t
    rw [h]
    exact ((Real.continuous_exp.comp continuous_neg).mul
      ((continuous_lagQReal n).pow 2)).mul ((continuous_lagPReal n).pow (m - 2))
  have h : normalizedIntegrand m n = fun u : ℝ ↦
      asymptoticScale m n * Real.sqrt (n : ℝ) *
        laplaceIntegrand m n (saddleTime m n + Real.sqrt (n : ℝ) * u) := by
    ext u; exact normalizedIntegrand_def m n u
  rw [h]
  exact continuous_const.mul
    (hlap.comp (continuous_const.add (continuous_const.mul continuous_id)))

/-- Asymptotic limit of the rescaled central-window integral on
`[saddleTime m n - η * n, saddleTime m n + η * n]` as `n → ∞`. -/
theorem tendsto_asymptoticScale_mul_centralIntegral {m : ℕ} (hm : 3 ≤ m) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ (m : ℝ) / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦
        asymptoticScale m n *
          ∫ t in Set.Icc (saddleTime m n - η * (n : ℝ)) (saddleTime m n + η * (n : ℝ)),
            laplaceIntegrand m n t)
      Filter.atTop
      (nhds ((m : ℝ) ^ (((m : ℝ) - 2) / 2) /
        (((m : ℝ) - 1) * ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2)))) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm2_pos : 0 < (m : ℝ) - 2 := by linarith
  obtain ⟨C_dom, _, c₀, hc₀, hdom⟩ := abs_normalizedIntegrand_le_exp hm hη0 hη
  let A : ℝ := ((m : ℝ) - 1) ^ 2 / (2 * ((m : ℝ) - 2) * (m : ℝ) ^ 2)
  let K : ℝ := (1 / Real.sqrt (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) *
    ((m : ℝ) / ((m : ℝ) - 2)) ^ ((m : ℝ) / 2)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let F : ℕ → ℝ → ℝ := fun n u ↦
    Set.indicator (Set.Icc (-(η * Real.sqrt (n : ℝ))) (η * Real.sqrt (n : ℝ)))
      (normalizedIntegrand m n) u
  let f : ℝ → ℝ := fun u ↦ K * Real.exp (-A * u ^ 2)
  let bound : ℝ → ℝ := fun u ↦ C_dom * Real.exp (-c₀ * u ^ 2)
  have hF_meas : ∀ᶠ n : ℕ in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F n) :=
    Filter.Eventually.of_forall fun n ↦
      ((continuous_normalizedIntegrand m n).measurable.indicator
        measurableSet_Icc).aestronglyMeasurable
  have h_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ u : ℝ, ‖F n u‖ ≤ bound u := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp only [F, bound]
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Set.Icc (-(η * Real.sqrt (n : ℝ))) (η * Real.sqrt (n : ℝ))
    · rw [Set.indicator_of_mem hu]
      exact hdom n hn u (abs_le.mpr hu)
    · rw [Set.indicator_of_notMem hu, abs_zero]
      positivity
  have h_lim : ∀ᵐ u : ℝ, Filter.Tendsto (fun n ↦ F n u) Filter.atTop (nhds (f u)) := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hpt := tendsto_normalizedIntegrand hm u
    refine hpt.congr' ?_
    have hev := (Filter.Tendsto.const_mul_atTop hη0 tendsto_sqrt_natCast_atTop).eventually_ge_atTop
      |u|
    filter_upwards [hev] with n hnu
    have hmem : u ∈ Set.Icc (-(η * Real.sqrt (n : ℝ))) (η * Real.sqrt (n : ℝ)) :=
      abs_le.mp hnu
    dsimp only [F]
    rw [Set.indicator_of_mem hmem]
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas
    h_bound ((integrable_exp_neg_mul_sq hc₀).const_mul C_dom) h_lim
  have hf_int :
      ∫ u : ℝ, f u =
        (m : ℝ) ^ (((m : ℝ) - 2) / 2) /
          (((m : ℝ) - 1) * ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2)) := by
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, integral_gaussian A]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpi_A :
        Real.pi / A = (2 * Real.pi) * ((m : ℝ) - 2) * ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 := by
      dsimp only [A]
      field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']
    have hsqrt_A :
        Real.sqrt (Real.pi / A) =
          Real.sqrt (2 * Real.pi) * Real.sqrt ((m : ℝ) - 2) * ((m : ℝ) / ((m : ℝ) - 1)) := by
      rw [hpi_A, Real.sqrt_mul (mul_nonneg h2pi_pos.le hm2_pos.le),
        Real.sqrt_mul h2pi_pos.le, Real.sqrt_sq (div_pos hm_pos hm1_pos).le]
    rw [hsqrt_A]
    dsimp only [K]
    rw [Real.div_rpow hm_pos.le hm2_pos.le, Real.sqrt_eq_rpow ((m : ℝ) - 2)]
    have hsqrt2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    have hm_rpow :
        (m : ℝ) ^ ((m : ℝ) / 2) = (m : ℝ) ^ (((m : ℝ) - 2) / 2) * (m : ℝ) := by
      rw [show (m : ℝ) / 2 = (((m : ℝ) - 2) / 2) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
    have hm2_rpow :
        ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2) * ((m : ℝ) - 2) ^ (1 / (2 : ℝ)) =
          ((m : ℝ) - 2) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_add hm2_pos]
      congr 1; ring
    have hm2_rpow_ne : ((m : ℝ) - 2) ^ ((m : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hm2_pos _).ne'
    have hm2_rpow1_ne : ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hm2_pos _).ne'
    rw [hm_rpow, ← hm2_rpow]
    field_simp [hsqrt2pi_ne, hm_pos.ne', hm1_pos.ne', hm2_rpow_ne, hm2_rpow1_ne]
  rw [hf_int] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (central_window_eq_indicator_integral hn hη0).symm

/-! ### Section 4: Full Asymptotic Saddle-Point Limits -/

/-- Exact asymptotic limit of `asymptoticScale m n * ∫ t in Set.Ioi 0, laplaceIntegrand m n t`
as `n → ∞` for fixed `3 ≤ m`. -/
theorem tendsto_asymptoticScale_mul_laplaceIntegral {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦
        asymptoticScale m n * ∫ t in Set.Ioi (0 : ℝ), laplaceIntegrand m n t)
      Filter.atTop
      (nhds ((m : ℝ) ^ (((m : ℝ) - 2) / 2) /
        (((m : ℝ) - 1) * ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2)))) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let η : ℝ := (m : ℝ) / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hcent := tendsto_asymptoticScale_mul_centralIntegral hm hη0 le_rfl
  have htail := tendsto_outer_tail_zero hm hη0 le_rfl
  have hsum := hcent.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set W : Set ℝ := Set.Icc (saddleTime m n - η * (n : ℝ)) (saddleTime m n + η * (n : ℝ))
  have hW_sub : W ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    have hlo : 0 < saddleTime m n - η * (n : ℝ) := by
      rw [saddleTime_def]
      dsimp only [η]
      have hcoef : (m : ℝ) / 2 < (m : ℝ) ^ 2 / ((m : ℝ) - 1) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      nlinarith [mul_lt_mul_of_pos_right hcoef hn_pos]
    exact lt_of_lt_of_le hlo ht.1
  have hunion : W ∪ (Set.Ioi (0 : ℝ) \ W) = Set.Ioi (0 : ℝ) :=
    Set.union_sdiff_cancel hW_sub
  have hint_oi := integrableOn_laplaceIntegrand m n
  have hsplit :
      ∫ t in Set.Ioi (0 : ℝ), laplaceIntegrand m n t =
        (∫ t in W, laplaceIntegrand m n t) +
          (∫ t in Set.Ioi (0 : ℝ) \ W, laplaceIntegrand m n t) := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Icc) (hint_oi.mono_set hW_sub)
      (hint_oi.mono_set Set.sdiff_subset)
  rw [hsplit, mul_add]

/-- Exact asymptotic limit of
`asymptoticScale m n * (laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) : ℝ)` as `n → ∞`
for fixed `3 ≤ m`. -/
theorem tendsto_asymptoticScale_mul_laplaceFunctional {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦
        asymptoticScale m n * (laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) : ℝ))
      Filter.atTop
      (nhds ((m : ℝ) ^ (((m : ℝ) - 2) / 2) /
        (((m : ℝ) - 1) * ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2)))) := by
  refine (tendsto_asymptoticScale_mul_laplaceIntegral hm).congr fun n ↦ ?_
  rw [laplaceFunctional_sq_lagQ_mul_pow_lagP_eq_integral m n (by omega)]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    laplaceIntegrand_def m n t

end Papers.arxiv_2510_26597
