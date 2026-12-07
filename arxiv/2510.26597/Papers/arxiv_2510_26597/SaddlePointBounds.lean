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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_26597.GeneratingSeries

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saddle-Point Circle Bounds, Gaussian Envelope, and Outer Tail Decay

This module develops the rigorous analytic bounds needed for the Laplace-saddle asymptotic
evaluation of the Laguerre integral
`∫ t in Set.Ioi 0, Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)` for fixed `m ≥ 3`,
working under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_26597.saddleRadius`, `Papers.arxiv_2510_26597.saddleTime`,
  `Papers.arxiv_2510_26597.saddleExponent`, `Papers.arxiv_2510_26597.laplaceIntegrand`,
  `Papers.arxiv_2510_26597.asymptoticScale`, `Papers.arxiv_2510_26597.normalizedIntegrand`:
  saddle-point coordinates, exponent, and rescaled integrand.
* `Papers.arxiv_2510_26597.re_mobiusCircle_le_sub_sq`,
  `Papers.arxiv_2510_26597.abs_lagPReal_le_gaussCircleBound`,
  `Papers.arxiv_2510_26597.abs_lagQReal_le_gaussCircleBound`: quadratic circle decay from
  Jordan's inequality and the resulting `1 / √t` Gaussian circle bounds.
* `Papers.arxiv_2510_26597.saddleParam`, `Papers.arxiv_2510_26597.neg_log_saddleParam_le`,
  `Papers.arxiv_2510_26597.abs_normalizedIntegrand_le_exp`: continuous-saddle radius choice
  yielding a uniform Gaussian dominating envelope on `|u| ≤ η * √n`.
* `Papers.arxiv_2510_26597.outer_tail_abs_integral_le`,
  `Papers.arxiv_2510_26597.outer_tail_rescaled_abs_integral_le`,
  `Papers.arxiv_2510_26597.tendsto_outer_tail_abs_zero`,
  `Papers.arxiv_2510_26597.tendsto_outer_tail_zero`: exponential decay of the outer tails and
  vanishing of the rescaled outer integral as `n → ∞`.

## Source correspondence

* Analytic contour bounds and tail estimates supporting Section 5 of `main.tex`
  (`arXiv:2510.26597v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26597

/-! ### Section 1: Saddle-Point Parameters and Basic Properties -/

/-- Saddle-point contour radius `r_* = 1 / (m - 1)` for `m ≥ 3`. -/
noncomputable def saddleRadius (m : ℕ) : ℝ :=
  1 / ((m : ℝ) - 1)

/-- Saddle-point time `t₀ = m ^ 2 / (m - 1) * n` for `m ≥ 3`. -/
noncomputable def saddleTime (m n : ℕ) : ℝ :=
  (m : ℝ) ^ 2 / ((m : ℝ) - 1) * (n : ℝ)

/-- Saddle-point log-amplitude exponent `t * (m * r / (1 + r) - 1) - m * n * log r`. -/
noncomputable def saddleExponent (m n : ℕ) (t r : ℝ) : ℝ :=
  t * ((m : ℝ) * r / (1 + r) - 1) - (m : ℝ) * (n : ℝ) * Real.log r

/-- Laplace integrand `e^{-t} * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)`. -/
noncomputable def laplaceIntegrand (m n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)

/-- Asymptotic normalization factor `(2 * π * n) ^ ((m - 1) / 2) / (m - 1) ^ (m * n)`. -/
noncomputable def asymptoticScale (m n : ℕ) : ℝ :=
  (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) / ((m : ℝ) - 1) ^ (m * n)

/-- Rescaled Laplace integrand in the centered variable `u = (t - t₀) / √n`. -/
noncomputable def normalizedIntegrand (m n : ℕ) (u : ℝ) : ℝ :=
  asymptoticScale m n * Real.sqrt (n : ℝ) *
    laplaceIntegrand m n (saddleTime m n + Real.sqrt (n : ℝ) * u)

/-- Uniform quadratic decay constant `c₁` on `[r₁, r₂] ⊂ (0, 1)`. -/
noncomputable def circleDecayConst (r₁ r₂ : ℝ) : ℝ :=
  r₁ * (1 - r₂) * (2 / Real.pi ^ 2) / ((1 + r₂) * (1 + r₂) ^ 2)

/-- Continuous-saddle radius parameterization `r(s) = (1 + s) / (m - 1 - s)`. -/
noncomputable def saddleParam (m : ℕ) (s : ℝ) : ℝ :=
  (1 + s) / ((m : ℝ) - 1 - s)

/-- Definitional expansion of `saddleRadius`. -/
theorem saddleRadius_def (m : ℕ) : saddleRadius m = 1 / ((m : ℝ) - 1) := by rfl

/-- Definitional expansion of `saddleTime`. -/
theorem saddleTime_def (m n : ℕ) :
    saddleTime m n = (m : ℝ) ^ 2 / ((m : ℝ) - 1) * (n : ℝ) := by rfl

/-- Definitional expansion of `saddleExponent`. -/
theorem saddleExponent_def (m n : ℕ) (t r : ℝ) :
    saddleExponent m n t r =
      t * ((m : ℝ) * r / (1 + r) - 1) - (m : ℝ) * (n : ℝ) * Real.log r := by
  rfl

/-- Definitional expansion of `laplaceIntegrand`. -/
theorem laplaceIntegrand_def (m n : ℕ) (t : ℝ) :
    laplaceIntegrand m n t = Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2) := by
  rfl

/-- Definitional expansion of `asymptoticScale`. -/
theorem asymptoticScale_def (m n : ℕ) :
    asymptoticScale m n =
      (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) / ((m : ℝ) - 1) ^ (m * n) := by
  rfl

/-- Definitional expansion of `normalizedIntegrand`. -/
theorem normalizedIntegrand_def (m n : ℕ) (u : ℝ) :
    normalizedIntegrand m n u =
      asymptoticScale m n * Real.sqrt (n : ℝ) *
        laplaceIntegrand m n (saddleTime m n + Real.sqrt (n : ℝ) * u) := by
  rfl

/-- Definitional expansion of `circleDecayConst`. -/
theorem circleDecayConst_def (r₁ r₂ : ℝ) :
    circleDecayConst r₁ r₂ = r₁ * (1 - r₂) * (2 / Real.pi ^ 2) / ((1 + r₂) * (1 + r₂) ^ 2) := by
  rfl

/-- Definitional expansion of `saddleParam`. -/
theorem saddleParam_def (m : ℕ) (s : ℝ) :
    saddleParam m s = (1 + s) / ((m : ℝ) - 1 - s) := by
  rfl

/-- Positivity of `saddleRadius m` for `3 ≤ m`. -/
theorem saddleRadius_pos {m : ℕ} (hm : 3 ≤ m) : 0 < saddleRadius m := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  rw [saddleRadius_def]
  positivity

/-- Upper bound `saddleRadius m ≤ 1 / 2` for `3 ≤ m`. -/
theorem saddleRadius_le_half {m : ℕ} (hm : 3 ≤ m) : saddleRadius m ≤ 1 / 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [saddleRadius_def, one_div_le (by linarith) (by norm_num)]
  linarith

/-- Strict upper bound `saddleRadius m < 1` for `3 ≤ m`. -/
theorem saddleRadius_lt_one {m : ℕ} (hm : 3 ≤ m) : saddleRadius m < 1 :=
  (saddleRadius_le_half hm).trans_lt (by norm_num)

/-- Positivity of `saddleTime m n` for `3 ≤ m` and `1 ≤ n`. -/
theorem saddleTime_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) : 0 < saddleTime m n := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  rw [saddleTime_def]
  positivity

/-- Positivity of `asymptoticScale m n` for `3 ≤ m` and `1 ≤ n`. -/
theorem asymptoticScale_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) : 0 < asymptoticScale m n := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [asymptoticScale_def]
  have hpi : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  exact div_pos (Real.rpow_pos_of_pos hpi _) (pow_pos hm1 _)

/-- Nonnegativity of `asymptoticScale m n` for `3 ≤ m`. -/
theorem asymptoticScale_nonneg {m n : ℕ} (hm : 3 ≤ m) : 0 ≤ asymptoticScale m n := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [asymptoticScale_def]
  have h1 : 0 ≤ (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) :=
    Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ ((m : ℝ) - 1) ^ (m * n) := pow_nonneg (by linarith) _
  exact div_nonneg h1 h2

/-- Positivity of `circleDecayConst r₁ r₂` when `0 < r₁`, `0 ≤ r₂`, and `r₂ < 1`. -/
theorem circleDecayConst_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂₀ : 0 ≤ r₂) (hr₂ : r₂ < 1) :
    0 < circleDecayConst r₁ r₂ := by
  rw [circleDecayConst_def]
  have h1 : 0 < 1 - r₂ := sub_pos.mpr hr₂
  have h2 : 0 < 1 + r₂ := by linarith
  positivity

/-- At `s = 0`, `saddleParam m 0 = saddleRadius m`. -/
@[simp]
theorem saddleParam_zero (m : ℕ) : saddleParam m 0 = saddleRadius m := by
  simp [saddleParam_def, saddleRadius_def]

/-- Integrability of `laplaceIntegrand m n` on `Set.Ioi 0`. -/
theorem integrableOn_laplaceIntegrand (m n : ℕ) :
    MeasureTheory.IntegrableOn (laplaceIntegrand m n) (Set.Ioi 0) := by
  have h : laplaceIntegrand m n =
      fun t : ℝ ↦ Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2) := by
    ext t; exact laplaceIntegrand_def m n t
  rw [h]
  exact integrableOn_exp_neg_mul_sq_lagQReal_mul_pow_lagPReal m n

/-- Integrability of `fun t ↦ |laplaceIntegrand m n t|` on `Set.Ioi 0`. -/
theorem integrableOn_abs_laplaceIntegrand (m n : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ |laplaceIntegrand m n t|) (Set.Ioi 0) := by
  have h := (integrableOn_laplaceIntegrand m n).norm
  simp_rw [Real.norm_eq_abs] at h
  exact h

/-! ### Section 2: Circle Quadratic Decay and `1 / √t` Bounds -/

private lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  linarith [Real.cos_le_one_sub_mul_cos_sq hθ]

private lemma norm_r_mul_cexp_eq {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma one_add_r_cexp_ne_zero_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 + (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
  have hsub : 1 - r ≤ ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I)‖ := by
    simpa only [norm_one, norm_neg, norm_r_mul_cexp_eq hr0 θ, sub_neg_eq_add] using
      norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * Complex.exp (θ * Complex.I)))
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le (sub_pos.mpr hr1) hsub).ne'

private lemma continuous_mobiusCircle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (mobiusCircle r) := by
  have h : mobiusCircle r = fun θ : ℝ ↦
      ((r : ℂ) * Complex.exp (θ * Complex.I)) /
        (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) := by
    ext θ; exact mobiusCircle_def r θ
  rw [h]
  refine (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).div
    (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))))
    (one_add_r_cexp_ne_zero_of_lt_one hr0 hr1)

private lemma normSq_one_add_r_cexp_eq {r : ℝ} (θ : ℝ) :
    Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) =
      1 + 2 * r * Real.cos θ + r ^ 2 := by
  rw [Complex.normSq_apply]
  have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  rw [hre, him]
  linear_combination (r ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma normSq_one_add_r_cexp_le {r r₂ : ℝ} (hr0 : 0 < r) (h₂ : r ≤ r₂) (θ : ℝ) :
    Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) ≤ (1 + r₂) ^ 2 := by
  rw [normSq_one_add_r_cexp_eq]
  have hcos : 2 * r * Real.cos θ ≤ 2 * r := by
    have := Real.cos_le_one θ
    nlinarith
  have hsq : (1 + r) ^ 2 ≤ (1 + r₂) ^ 2 := by nlinarith
  linarith

private lemma pow_nat_mul_eq_exp_log {x : ℝ} (hx : 0 < x) (m n : ℕ) :
    x ^ (m * n) = Real.exp ((m : ℝ) * (n : ℝ) * Real.log x) := by
  rw [← Real.rpow_natCast x (m * n), Real.rpow_def_of_pos hx, Nat.cast_mul]
  congr 1; ring

/-- Uniform quadratic decay of `(mobiusCircle r θ).re` on `[-π, π]` for `r ∈ [r₁, r₂] ⊂ (0, 1)`.
-/
theorem re_mobiusCircle_le_sub_sq {r₁ r r₂ θ : ℝ} (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂)
    (hr₂ : r₂ < 1) (hθ : |θ| ≤ Real.pi) :
    (mobiusCircle r θ).re ≤ r / (1 + r) - circleDecayConst r₁ r₂ * θ ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ h₁
  have hr1 : r < 1 := lt_of_le_of_lt h₂ hr₂
  rw [re_mobius_circle hr0 hr1 θ, circleDecayConst_def]
  have hns_pos : 0 < Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) :=
    Complex.normSq_pos.mpr (one_add_r_cexp_ne_zero_of_lt_one hr0.le hr1 θ)
  have hns_le : Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) ≤ (1 + r₂) ^ 2 :=
    normSq_one_add_r_cexp_le hr0 h₂ θ
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r2_pos : 0 < 1 + r₂ := by linarith
  have hden_le :
      (1 + r) * Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) ≤
        (1 + r₂) * (1 + r₂) ^ 2 :=
    mul_le_mul (by linarith) hns_le hns_pos.le h1r2_pos.le
  have hden_pos :
      0 < (1 + r) * Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) :=
    mul_pos h1r_pos hns_pos
  have hnum_nn : 0 ≤ r * (1 - r) := mul_nonneg hr0.le (sub_nonneg.mpr hr1.le)
  have hnum_le :
      r₁ * (1 - r₂) * ((2 / Real.pi ^ 2) * θ ^ 2) ≤ r * (1 - r) * (1 - Real.cos θ) :=
    mul_le_mul (mul_le_mul h₁ (by linarith) (sub_nonneg.mpr hr₂.le) hr0.le)
      (one_sub_cos_ge_sq hθ) (by positivity) hnum_nn
  have hdiv :
      r₁ * (1 - r₂) * (2 / Real.pi ^ 2) / ((1 + r₂) * (1 + r₂) ^ 2) * θ ^ 2 ≤
        r * (1 - r) * (1 - Real.cos θ) /
          ((1 + r) * Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) := by
    have h1 :
        r₁ * (1 - r₂) * (2 / Real.pi ^ 2) / ((1 + r₂) * (1 + r₂) ^ 2) * θ ^ 2 =
          (r₁ * (1 - r₂) * ((2 / Real.pi ^ 2) * θ ^ 2)) / ((1 + r₂) * (1 + r₂) ^ 2) := by
      ring
    rw [h1]
    exact div_le_div₀ (mul_nonneg hnum_nn (sub_nonneg.mpr (Real.cos_le_one θ))) hnum_le
      hden_pos hden_le
  linarith

private lemma intervalIntegral_exp_re_mobius_le {t r₁ r r₂ : ℝ} (ht : 0 < t)
    (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (hr₂ : r₂ < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
          (1 + r * Complex.exp (θ * Complex.I))).re) ≤
      Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) * Real.exp (t * (r / (1 + r))) := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ h₁
  have hr1 : r < 1 := lt_of_le_of_lt h₂ hr₂
  have hc1 : 0 < circleDecayConst r₁ r₂ :=
    circleDecayConst_pos hr₁ (lt_of_lt_of_le hr0 h₂).le hr₂
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℝ := fun θ ↦ Real.exp (t * (mobiusCircle r θ).re)
  let g : ℝ → ℝ :=
    fun θ ↦ Real.exp (t * (r / (1 + r))) * Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp (continuous_mobiusCircle hr0.le hr1)))
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hle : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ ≤ g θ := fun θ hθ ↦ by
    have hre := re_mobiusCircle_le_sub_sq hr₁ h₁ h₂ hr₂ (abs_le.mpr hθ)
    have hexp :
        t * (mobiusCircle r θ).re ≤ t * (r / (1 + r)) - circleDecayConst r₁ r₂ * t * θ ^ 2 := by
      nlinarith
    calc f θ = Real.exp (t * (mobiusCircle r θ).re) := rfl
      _ ≤ Real.exp (t * (r / (1 + r)) + -(circleDecayConst r₁ r₂ * t) * θ ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = g θ := by dsimp only [g]; rw [Real.exp_add]
  have hint_mono : ∫ θ in (-Real.pi)..Real.pi, f θ ≤ ∫ θ in (-Real.pi)..Real.pi, g θ :=
    intervalIntegral.integral_mono_on hpi (hf_cont.intervalIntegrable (-Real.pi) Real.pi)
      (hg_cont.intervalIntegrable (-Real.pi) Real.pi) hle
  have hg_eq : ∫ θ in (-Real.pi)..Real.pi, g θ =
      Real.exp (t * (r / (1 + r))) *
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2) := by
    simpa only [g] using intervalIntegral.integral_const_mul (Real.exp (t * (r / (1 + r))))
      (fun θ : ℝ ↦ Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2))
  have hgauss_le :
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2) ≤
        Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) := by
    rw [intervalIntegral.integral_of_le hpi]
    have hint_g := integrable_exp_neg_mul_sq (mul_pos hc1 ht)
    have hnn : 0 ≤ᵐ[MeasureTheory.volume]
        fun θ : ℝ ↦ Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2) :=
      Filter.Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
    exact (MeasureTheory.setIntegral_le_integral hint_g hnn).trans_eq (integral_gaussian _)
  have hf_eq : (fun θ : ℝ ↦ Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
      (1 + r * Complex.exp (θ * Complex.I))).re)) = f := by
    ext θ; simp only [f, mobiusCircle_def]
  rw [hf_eq]
  calc ∫ θ in (-Real.pi)..Real.pi, f θ
      ≤ ∫ θ in (-Real.pi)..Real.pi, g θ := hint_mono
    _ = Real.exp (t * (r / (1 + r))) *
          ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(circleDecayConst r₁ r₂ * t) * θ ^ 2) := hg_eq
    _ ≤ Real.exp (t * (r / (1 + r))) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) :=
      mul_le_mul_of_nonneg_left hgauss_le (Real.exp_pos _).le
    _ = Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) * Real.exp (t * (r / (1 + r))) :=
      mul_comm _ _

/-- `1 / √t` Gaussian circle bound for `|lagPReal n t|` when `r ∈ [r₁, r₂] ⊂ (0, 1)`. -/
theorem abs_lagPReal_le_gaussCircleBound {n : ℕ} (hn : 1 ≤ n) {t r₁ r r₂ : ℝ} (ht : 0 < t)
    (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (hr₂ : r₂ < 1) :
    |lagPReal n t| ≤
      (1 / (2 * Real.pi * r ^ n)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) *
        Real.exp (t * (r / (1 + r))) := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ h₁
  have hr1 : r < 1 := lt_of_le_of_lt h₂ hr₂
  have hfourier := abs_lagPReal_le_fourierIntegral hn t hr0 hr1
  have hint := intervalIntegral_exp_re_mobius_le ht hr₁ h₁ h₂ hr₂
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 1 / (2 * Real.pi * r ^ n))
  exact hfourier.trans (hmul.trans_eq (by ring))

/-- `1 / √t` Gaussian circle bound for `|lagQReal n t|` when `r ∈ [r₁, r₂] ⊂ (0, 1)`. -/
theorem abs_lagQReal_le_gaussCircleBound {n : ℕ} (hn : 1 ≤ n) {t r₁ r r₂ : ℝ} (ht : 0 < t)
    (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (hr₂ : r₂ < 1) :
    |lagQReal n t| ≤
      (r / (1 - r)) * ((1 / (2 * Real.pi * r ^ n)) *
        Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) * Real.exp (t * (r / (1 + r)))) := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ h₁
  have hr1 : r < 1 := lt_of_le_of_lt h₂ hr₂
  have hfourier := abs_lagQReal_le_fourierIntegral hn t hr0 hr1
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let w : ℝ → ℂ := fun θ ↦ mobiusCircle r θ
  have hw_cont : Continuous w := continuous_mobiusCircle hr0.le hr1
  have hf_cont : Continuous fun θ : ℝ ↦ ‖w θ‖ * Real.exp (t * (w θ).re) :=
    hw_cont.norm.mul
      (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hw_cont)))
  have hg_cont : Continuous fun θ : ℝ ↦ (r / (1 - r)) * Real.exp (t * (w θ).re) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hw_cont)))
  have hnorm_le : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖w θ‖ * Real.exp (t * (w θ).re) ≤ (r / (1 - r)) * Real.exp (t * (w θ).re) := fun θ _ ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact norm_mobius_circle_le hr0 hr1 θ
  have hmono :
      ∫ θ in (-Real.pi)..Real.pi, ‖w θ‖ * Real.exp (t * (w θ).re) ≤
        (r / (1 - r)) * ∫ θ in (-Real.pi)..Real.pi, Real.exp (t * (w θ).re) := by
    have h1 := intervalIntegral.integral_mono_on hpi
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi) hnorm_le
    rwa [intervalIntegral.integral_const_mul] at h1
  have hre_eq : ∫ θ in (-Real.pi)..Real.pi, Real.exp (t * (w θ).re) =
      ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
          (1 + r * Complex.exp (θ * Complex.I))).re) :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [w, mobiusCircle_def]
  have hmain_eq :
      ∫ θ in (-Real.pi)..Real.pi,
          ‖(r * Complex.exp (θ * Complex.I)) / (1 + r * Complex.exp (θ * Complex.I))‖ *
            Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
              (1 + r * Complex.exp (θ * Complex.I))).re) =
        ∫ θ in (-Real.pi)..Real.pi, ‖w θ‖ * Real.exp (t * (w θ).re) :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [w, mobiusCircle_def]
  have hint := intervalIntegral_exp_re_mobius_le ht hr₁ h₁ h₂ hr₂
  rw [hmain_eq] at hfourier
  rw [hre_eq] at hmono
  have hstep := hmono.trans (mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ r / (1 - r)))
  have hstep2 := hfourier.trans
    (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 1 / (2 * Real.pi * r ^ n)))
  exact hstep2.trans_eq (by ring)

private lemma laplace_combine_exp {m n : ℕ} (hm : 3 ≤ m) {t r : ℝ} (hr0 : 0 < r) :
    Real.exp (-t) * (Real.exp (t * (r / (1 + r))) / r ^ n) ^ 2 *
        (Real.exp (t * (r / (1 + r))) / r ^ n) ^ (m - 2) =
      Real.exp (saddleExponent m n t r) := by
  have hm2 : 2 + (m - 2) = m := by omega
  have h1 : (Real.exp (t * (r / (1 + r))) / r ^ n) ^ 2 *
      (Real.exp (t * (r / (1 + r))) / r ^ n) ^ (m - 2) =
      Real.exp (t * ((m : ℝ) * r / (1 + r))) / r ^ (m * n) := by
    rw [← pow_add, hm2, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm n m]
    congr 1; congr 1; ring
  rw [mul_assoc, h1, saddleExponent_def, div_eq_mul_inv, pow_nat_mul_eq_exp_log hr0,
    ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Combined `1 / t ^ (m / 2)` circle bound for `|laplaceIntegrand m n t|`. -/
theorem abs_laplaceIntegrand_le_gaussCircleBound {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {t r₁ r r₂ : ℝ} (ht : 0 < t) (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (hr₂ : r₂ < 1) :
    |laplaceIntegrand m n t| ≤
      (r / (1 - r)) ^ 2 *
        ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t))) ^ m *
        Real.exp (saddleExponent m n t r) := by
  have hr0 : 0 < r := lt_of_lt_of_le hr₁ h₁
  have hr1 : r < 1 := lt_of_le_of_lt h₂ hr₂
  have hc1 : 0 < circleDecayConst r₁ r₂ :=
    circleDecayConst_pos hr₁ (lt_of_lt_of_le hr0 h₂).le hr₂
  let A : ℝ := (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t))
  let E : ℝ := Real.exp (t * (r / (1 + r))) / r ^ n
  have hA_nn : 0 ≤ A := by positivity
  have hE_nn : 0 ≤ E := by positivity
  have hP_rw : |lagPReal n t| ≤ A * E :=
    (abs_lagPReal_le_gaussCircleBound hn ht hr₁ h₁ h₂ hr₂).trans_eq (by dsimp only [A, E]; ring)
  have hQ_rw : |lagQReal n t| ≤ (r / (1 - r)) * (A * E) :=
    (abs_lagQReal_le_gaussCircleBound hn ht hr₁ h₁ h₂ hr₂).trans_eq
      (by dsimp only [A, E]; ring)
  have hQ_sq : |lagQReal n t| ^ 2 ≤ ((r / (1 - r)) * (A * E)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hQ_rw 2
  have hP_pow : |lagPReal n t| ^ (m - 2) ≤ (A * E) ^ (m - 2) :=
    pow_le_pow_left₀ (abs_nonneg _) hP_rw (m - 2)
  rw [laplaceIntegrand_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-t)), abs_pow, abs_pow]
  have hprod :
      Real.exp (-t) * |lagQReal n t| ^ 2 * |lagPReal n t| ^ (m - 2) ≤
        Real.exp (-t) * ((r / (1 - r)) * (A * E)) ^ 2 * (A * E) ^ (m - 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQ_sq (Real.exp_pos _).le) hP_pow
      (by positivity) (by positivity)
  refine hprod.trans_eq ?_
  have hm2 : 2 + (m - 2) = m := by omega
  calc Real.exp (-t) * ((r / (1 - r)) * (A * E)) ^ 2 * (A * E) ^ (m - 2)
      = (r / (1 - r)) ^ 2 * A ^ m * (Real.exp (-t) * E ^ 2 * E ^ (m - 2)) := by
        have hAE : A ^ 2 * A ^ (m - 2) = A ^ m := by rw [← pow_add, hm2]
        linear_combination (Real.exp (-t) * (r / (1 - r)) ^ 2 * E ^ 2 * E ^ (m - 2)) * hAE
    _ = (r / (1 - r)) ^ 2 * A ^ m * Real.exp (saddleExponent m n t r) := by
        rw [laplace_combine_exp hm hr0]

/-- Pointwise Fourier circle bound for `|laplaceIntegrand m n t|` when `0 ≤ t` and `0 < r < 1`. -/
theorem abs_laplaceIntegrand_le_fourierBound {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 < r) (hr1 : r < 1) :
    |laplaceIntegrand m n t| ≤ (r / (1 - r)) ^ 2 * Real.exp (saddleExponent m n t r) := by
  let E : ℝ := Real.exp (t * (r / (1 + r))) / r ^ n
  have hE_nn : 0 ≤ E := by positivity
  have hQ_sq : |lagQReal n t| ^ 2 ≤ ((r / (1 - r)) * E) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_lagQReal_le_fourierBound hn ht hr0 hr1) 2
  have hP_pow : |lagPReal n t| ^ (m - 2) ≤ E ^ (m - 2) :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_lagPReal_le_fourierBound hn ht hr0 hr1) (m - 2)
  rw [laplaceIntegrand_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-t)), abs_pow, abs_pow]
  have hprod :
      Real.exp (-t) * |lagQReal n t| ^ 2 * |lagPReal n t| ^ (m - 2) ≤
        Real.exp (-t) * ((r / (1 - r)) * E) ^ 2 * E ^ (m - 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hQ_sq (Real.exp_pos _).le) hP_pow
      (by positivity) (by positivity)
  refine hprod.trans_eq ?_
  calc Real.exp (-t) * ((r / (1 - r)) * E) ^ 2 * E ^ (m - 2)
      = (r / (1 - r)) ^ 2 * (Real.exp (-t) * E ^ 2 * E ^ (m - 2)) := by ring
    _ = (r / (1 - r)) ^ 2 * Real.exp (saddleExponent m n t r) := by
      rw [laplace_combine_exp hm hr0]

/-! ### Section 3: Continuous-Saddle Envelope on `|u| ≤ η * √n` -/

/-- Bounds on `saddleParam m s` for `3 ≤ m` and `|s| ≤ 1 / 4`. -/
theorem saddleParam_bounds {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : |s| ≤ 1 / 4) :
    3 / (4 * (m : ℝ) - 3) ≤ saddleParam m s ∧ saddleParam m s ≤ 5 / (4 * (m : ℝ) - 5) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs_lo : -(1 / 4 : ℝ) ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ 1 / 4 := (abs_le.mp hs).2
  have hden : 0 < (m : ℝ) - 1 - s := by linarith
  have hden1 : 0 < 4 * (m : ℝ) - 3 := by linarith
  have hden2 : 0 < 4 * (m : ℝ) - 5 := by linarith
  rw [saddleParam_def]
  exact ⟨(div_le_div_iff₀ hden1 hden).mpr (by nlinarith),
    (div_le_div_iff₀ hden hden2).mpr (by nlinarith)⟩

/-- Positivity and unit-disk bounds for `saddleParam m s` when `3 ≤ m` and `|s| ≤ 1 / 4`. -/
theorem saddleParam_mem_Ioo {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : |s| ≤ 1 / 4) :
    0 < saddleParam m s ∧ saddleParam m s < 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hden1 : 0 < 4 * (m : ℝ) - 3 := by linarith
  have hden2 : 0 < 4 * (m : ℝ) - 5 := by linarith
  obtain ⟨hlo, hhi⟩ := saddleParam_bounds hm hs
  refine ⟨lt_of_lt_of_le (by positivity) hlo, lt_of_le_of_lt hhi ?_⟩
  rw [div_lt_one hden2]
  linarith

/-- Algebraic identity `(m : ℝ) * saddleParam m s / (1 + saddleParam m s) - 1 = s`. -/
theorem mul_saddleParam_div_one_add_sub_one {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : |s| ≤ 1 / 4) :
    (m : ℝ) * saddleParam m s / (1 + saddleParam m s) - 1 = s := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs_lo : -(1 / 4 : ℝ) ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ 1 / 4 := (abs_le.mp hs).2
  have hden1 : (m : ℝ) - 1 - s ≠ 0 := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  rw [saddleParam_def]
  have h1 : 1 + (1 + s) / ((m : ℝ) - 1 - s) = (m : ℝ) / ((m : ℝ) - 1 - s) := by
    field_simp; ring
  rw [h1]
  field_simp
  ring

/-- Quadratic upper bound for `-Real.log (saddleParam m s)` when `3 ≤ m` and `|s| ≤ 1 / 4`. -/
theorem neg_log_saddleParam_le {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : |s| ≤ 1 / 4) :
    -Real.log (saddleParam m s) ≤
      Real.log ((m : ℝ) - 1) - (m : ℝ) / ((m : ℝ) - 1) * s + (4 / 3) * s ^ 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs_lo : -(1 / 4 : ℝ) ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ 1 / 4 := (abs_le.mp hs).2
  have h1s : 0 < 1 + s := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hm1s : 0 < (m : ℝ) - 1 - s := by linarith
  have hfac : (m : ℝ) - 1 - s = ((m : ℝ) - 1) * (1 - s / ((m : ℝ) - 1)) := by field_simp
  have h1ms : 0 < 1 - s / ((m : ℝ) - 1) := by
    rw [show 1 - s / ((m : ℝ) - 1) = ((m : ℝ) - 1 - s) / ((m : ℝ) - 1) by field_simp]
    exact div_pos hm1s hm1
  rw [saddleParam_def, Real.log_div h1s.ne' hm1s.ne', neg_sub, hfac,
    Real.log_mul hm1.ne' h1ms.ne']
  have hlog1 : Real.log (1 - s / ((m : ℝ) - 1)) ≤ -(s / ((m : ℝ) - 1)) := by
    linarith [Real.log_le_sub_one_of_pos h1ms]
  have hlog2 : -Real.log (1 + s) ≤ -s + (4 / 3) * s ^ 2 := by
    have hinv := Real.one_sub_inv_le_log_of_pos h1s
    have hid : (1 + s)⁻¹ - 1 + s = s ^ 2 / (1 + s) := by field_simp; ring
    have hbd : s ^ 2 / (1 + s) ≤ (4 / 3) * s ^ 2 := by
      rw [div_le_iff₀ h1s]
      have hs_nn : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    linarith
  have hm_lin : -(s / ((m : ℝ) - 1)) - s = -((m : ℝ) / ((m : ℝ) - 1) * s) := by
    field_simp; ring
  linarith [hlog1, hlog2, hm_lin]

/-- Continuous-saddle exponent upper bound around `t₀ = saddleTime m n`. -/
theorem saddleExponent_saddleParam_le {m n : ℕ} (hm : 3 ≤ m) {t s : ℝ} (hs : |s| ≤ 1 / 4) :
    saddleExponent m n t (saddleParam m s) ≤
      (m : ℝ) * (n : ℝ) * Real.log ((m : ℝ) - 1) + (t - saddleTime m n) * s +
        (4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [saddleExponent_def, mul_saddleParam_div_one_add_sub_one hm hs, saddleTime_def]
  have hmul := mul_le_mul_of_nonneg_left (neg_log_saddleParam_le hm hs)
    (by positivity : 0 ≤ (m : ℝ) * (n : ℝ))
  have hid : (m : ℝ) * (n : ℝ) * (Real.log ((m : ℝ) - 1) - (m : ℝ) / ((m : ℝ) - 1) * s +
      (4 / 3) * s ^ 2) =
      (m : ℝ) * (n : ℝ) * Real.log ((m : ℝ) - 1) - (m : ℝ) ^ 2 / ((m : ℝ) - 1) * (n : ℝ) * s +
        (4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 := by
    field_simp
  linarith [hmul, hid]

private lemma rpow_prefactor_mul_sqrt {m n : ℕ} (hn : 1 ≤ n) :
    (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) * Real.sqrt (n : ℝ) =
      (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.mul_rpow (by positivity) hn_pos.le, mul_assoc, Real.sqrt_eq_rpow]
  congr 1
  rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (2 : ℝ))) m,
    ← Real.rpow_mul hn_pos.le]
  congr 1; ring

/-- Uniform Gaussian dominating bound for `normalizedIntegrand m n u` on `|u| ≤ η * √n`. -/
theorem abs_normalizedIntegrand_le_exp {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    ∃ C_dom > (0 : ℝ), ∃ c₀ > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, |u| ≤ η * Real.sqrt (n : ℝ) →
        |normalizedIntegrand m n u| ≤ C_dom * Real.exp (-c₀ * u ^ 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  let r₁ : ℝ := 3 / (4 * (m : ℝ) - 3)
  let r₂ : ℝ := 5 / (4 * (m : ℝ) - 5)
  have h4m3 : 0 < 4 * (m : ℝ) - 3 := by linarith
  have h4m5 : 0 < 4 * (m : ℝ) - 5 := by linarith
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₂_nn : 0 ≤ r₂ := by dsimp only [r₂]; positivity
  have hr₂_lt : r₂ < 1 := by
    dsimp only [r₂]
    rw [div_lt_one h4m5]
    linarith
  have hc1 : 0 < circleDecayConst r₁ r₂ := circleDecayConst_pos hr₁_pos hr₂_nn hr₂_lt
  let pref : ℝ := (r₂ / (1 - r₂)) ^ 2 *
    ((1 / (2 * Real.pi)) * Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi /
      (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2))) ^ m
  let C_dom : ℝ := (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * pref
  let c₀ : ℝ := 3 / (16 * (m : ℝ))
  have hpref_pos : 0 < pref := by
    have h1 : 0 < r₂ / (1 - r₂) := div_pos (by dsimp only [r₂]; positivity) (sub_pos.mpr hr₂_lt)
    have h2 : 0 < (1 / (2 * Real.pi)) * Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi /
        (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2)) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    exact mul_pos (pow_pos h1 2) (pow_pos h2 m)
  have hC_pos : 0 < C_dom := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hpref_pos
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨C_dom, hC_pos, c₀, hc₀_pos, fun n hn u hu ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set t : ℝ := saddleTime m n + Real.sqrt (n : ℝ) * u
  have ht_diff : |t - saddleTime m n| ≤ η * (n : ℝ) := by
    have hsub : t - saddleTime m n = Real.sqrt (n : ℝ) * u := by ring
    rw [hsub, abs_mul, abs_of_pos hsqrt_pos]
    calc Real.sqrt (n : ℝ) * |u| ≤ Real.sqrt (n : ℝ) * (η * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hu hsqrt_pos.le
      _ = η * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = η * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have ht_ge_half : saddleTime m n / 2 ≤ t := by
    have hlo : -(η * (n : ℝ)) ≤ t - saddleTime m n := (abs_le.mp ht_diff).1
    have hgap : η * (n : ℝ) ≤ saddleTime m n / 2 := by
      rw [saddleTime_def]
      have hcoef : η ≤ (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) := by
        have h1 : (m : ℝ) / 2 ≤ (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          nlinarith
        exact hη.trans h1
      calc η * (n : ℝ) ≤ ((m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hn_pos.le
        _ = (m : ℝ) ^ 2 / ((m : ℝ) - 1) * (n : ℝ) / 2 := by field_simp
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (saddleTime_pos hm hn) two_pos) ht_ge_half
  set s : ℝ := -(3 / (8 * (m : ℝ) * (n : ℝ))) * (Real.sqrt (n : ℝ) * u)
  have hs_abs : |s| ≤ 1 / 4 := by
    have hs_eq : |s| = 3 / (8 * (m : ℝ) * (n : ℝ)) * |t - saddleTime m n| := by
      have hsub : t - saddleTime m n = Real.sqrt (n : ℝ) * u := by ring
      dsimp only [s]
      rw [← hsub, abs_mul, abs_neg, abs_of_pos (by positivity)]
    rw [hs_eq]
    calc 3 / (8 * (m : ℝ) * (n : ℝ)) * |t - saddleTime m n|
        ≤ 3 / (8 * (m : ℝ) * (n : ℝ)) * (η * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_diff (by positivity)
      _ = 3 * η / (8 * (m : ℝ)) := by field_simp
      _ ≤ 3 * ((m : ℝ) / 2) / (8 * (m : ℝ)) := by gcongr
      _ = 3 / 16 := by field_simp; ring
      _ ≤ 1 / 4 := by norm_num
  set r : ℝ := saddleParam m s
  obtain ⟨hr_lo, hr_hi⟩ := saddleParam_bounds hm hs_abs
  obtain ⟨hr_pos, _⟩ := saddleParam_mem_Ioo hm hs_abs
  have hcircle := abs_laplaceIntegrand_le_gaussCircleBound hm hn ht_pos hr₁_pos hr_lo hr_hi hr₂_lt
  have hratio_le : r / (1 - r) ≤ r₂ / (1 - r₂) := by
    have h1 : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt
    have h2 : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_lt hr_hi hr₂_lt)
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  have hsqrt_le :
      Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) ≤
        Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi / (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2)) /
          Real.sqrt (n : ℝ) := by
    have ht_lo : (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) * (n : ℝ) ≤ t := by
      refine ht_ge_half.trans_eq' ?_
      rw [saddleTime_def]; field_simp
    have hdiv_le : Real.pi / (circleDecayConst r₁ r₂ * t) ≤
        2 * ((m : ℝ) - 1) * Real.pi / (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2) / (n : ℝ) := by
      have hden2 : 0 < circleDecayConst r₁ r₂ * ((m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) * (n : ℝ)) :=
        mul_pos hc1 (by positivity)
      have h1 : Real.pi / (circleDecayConst r₁ r₂ * t) ≤
          Real.pi / (circleDecayConst r₁ r₂ * ((m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) * (n : ℝ))) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hden2 (mul_le_mul_of_nonneg_left ht_lo hc1.le)
      refine h1.trans_eq ?_
      field_simp
    calc Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t))
        ≤ Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi / (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2) /
            (n : ℝ)) := Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi / (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2)) /
            Real.sqrt (n : ℝ) := Real.sqrt_div (by positivity) _
  have hpow_le :
      ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t))) ^ m ≤
        ((1 / (2 * Real.pi)) * Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi /
          (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2))) ^ m * (Real.sqrt (n : ℝ))⁻¹ ^ m := by
    have hmul : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t)) ≤
        ((1 / (2 * Real.pi)) * Real.sqrt (2 * ((m : ℝ) - 1) * Real.pi /
          (circleDecayConst r₁ r₂ * (m : ℝ) ^ 2))) * (Real.sqrt (n : ℝ))⁻¹ := by
      simpa only [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hmul m
  have hexp_le :
      ((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) * Real.exp (saddleExponent m n t r) ≤
        Real.exp (-c₀ * u ^ 2) := by
    have hexp_sad := saddleExponent_saddleParam_le (n := n) hm (t := t) hs_abs
    have hquad : (t - saddleTime m n) * s + (4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 =
        -(3 / (16 * (m : ℝ))) * u ^ 2 := by
      have hsub : t - saddleTime m n = Real.sqrt (n : ℝ) * u := by ring
      rw [hsub]
      dsimp only [s]
      have hns : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc Real.sqrt (n : ℝ) * u * (-(3 / (8 * (m : ℝ) * (n : ℝ))) * (Real.sqrt (n : ℝ) * u)) +
            4 / 3 * (m : ℝ) * (n : ℝ) *
              (-(3 / (8 * (m : ℝ) * (n : ℝ))) * (Real.sqrt (n : ℝ) * u)) ^ 2
          = -(3 / (8 * (m : ℝ) * (n : ℝ))) *
              ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * u ^ 2) +
            4 / 3 * (m : ℝ) * (n : ℝ) * (9 / (64 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
              ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * u ^ 2) := by ring
        _ = -(3 / (8 * (m : ℝ) * (n : ℝ))) * ((n : ℝ) * u ^ 2) +
            4 / 3 * (m : ℝ) * (n : ℝ) * (9 / (64 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) *
              ((n : ℝ) * u ^ 2) := by rw [hns]
        _ = -(3 / (16 * (m : ℝ))) * u ^ 2 := by field_simp; ring
    have hinv_eq : (((m : ℝ) - 1) ^ (m * n))⁻¹ =
        Real.exp (-((m : ℝ) * (n : ℝ) * Real.log ((m : ℝ) - 1))) := by
      rw [pow_nat_mul_eq_exp_log hm1_pos m n, Real.exp_neg]
    rw [zpow_neg, zpow_natCast, hinv_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [c₀]
    linarith [hexp_sad, hquad]
  have hlap_bd :
      |laplaceIntegrand m n t| ≤
        pref * (Real.sqrt (n : ℝ))⁻¹ ^ m * Real.exp (saddleExponent m n t r) := by
    have h1 : (r / (1 - r)) ^ 2 *
        ((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (circleDecayConst r₁ r₂ * t))) ^ m ≤
        pref * (Real.sqrt (n : ℝ))⁻¹ ^ m := by
      have hsq : (r / (1 - r)) ^ 2 ≤ (r₂ / (1 - r₂)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hr_pos.le (sub_nonneg.mpr (lt_of_le_of_lt hr_hi hr₂_lt).le))
          hratio_le 2
      exact (mul_le_mul hsq hpow_le (by positivity) (by positivity)).trans_eq
        (by dsimp only [pref]; ring)
    exact hcircle.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [normalizedIntegrand_def, abs_mul, abs_mul, abs_of_nonneg (asymptoticScale_nonneg hm),
    abs_of_pos hsqrt_pos, asymptoticScale_def]
  change (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) / ((m : ℝ) - 1) ^ (m * n) *
      Real.sqrt (n : ℝ) * |laplaceIntegrand m n t| ≤ C_dom * Real.exp (-c₀ * u ^ 2)
  have hscale :
      (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) / ((m : ℝ) - 1) ^ (m * n) *
          Real.sqrt (n : ℝ) =
        (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ m *
          ((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_right_comm, rpow_prefactor_mul_sqrt hn]
  have hcancel : (Real.sqrt (n : ℝ)) ^ m * (Real.sqrt (n : ℝ))⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hsqrt_pos.ne', one_pow]
  rw [hscale]
  calc (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ m *
        ((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) * |laplaceIntegrand m n t|
      ≤ (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ m *
          ((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) *
          (pref * (Real.sqrt (n : ℝ))⁻¹ ^ m * Real.exp (saddleExponent m n t r)) :=
        mul_le_mul_of_nonneg_left hlap_bd (by positivity)
    _ = C_dom * (((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) * Real.exp (saddleExponent m n t r)) := by
        have hid : (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (Real.sqrt (n : ℝ)) ^ m *
              ((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) *
              (pref * (Real.sqrt (n : ℝ))⁻¹ ^ m * Real.exp (saddleExponent m n t r)) =
            C_dom * ((Real.sqrt (n : ℝ)) ^ m * (Real.sqrt (n : ℝ))⁻¹ ^ m) *
              (((m : ℝ) - 1) ^ (-((m * n : ℕ) : ℤ)) * Real.exp (saddleExponent m n t r)) := by
          dsimp only [C_dom]; ring
        rw [hid, hcancel, mul_one]
    _ ≤ C_dom * Real.exp (-c₀ * u ^ 2) := mul_le_mul_of_nonneg_left hexp_le hC_pos.le

/-! ### Section 4: Exponentially Small Outer Tails -/

private lemma abs_laplaceIntegrand_le_tail_exp {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1 / 4) :
    let r := saddleParam m s
    |laplaceIntegrand m n t| ≤
      ((r / (1 - r)) ^ 2 * ((m : ℝ) - 1) ^ (m * n) *
        Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 - saddleTime m n * s)) *
        Real.exp (s * t) := by
  intro r
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  obtain ⟨hr_pos, hr_lt⟩ := saddleParam_mem_Ioo hm hs
  have hfb := abs_laplaceIntegrand_le_fourierBound hm hn ht hr_pos hr_lt
  have hexp : saddleExponent m n t r ≤
      (m : ℝ) * (n : ℝ) * Real.log ((m : ℝ) - 1) +
        ((4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 - saddleTime m n * s) + s * t := by
    have hsad := saddleExponent_saddleParam_le (n := n) hm (t := t) hs
    linarith
  have hfac : Real.exp (saddleExponent m n t r) ≤
      ((m : ℝ) - 1) ^ (m * n) *
        Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 - saddleTime m n * s) *
        Real.exp (s * t) := by
    rw [pow_nat_mul_eq_exp_log hm1_pos m n, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp
  calc |laplaceIntegrand m n t|
      ≤ (r / (1 - r)) ^ 2 * Real.exp (saddleExponent m n t r) := hfb
    _ ≤ (r / (1 - r)) ^ 2 * (((m : ℝ) - 1) ^ (m * n) *
        Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s ^ 2 - saddleTime m n * s) *
        Real.exp (s * t)) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by ring

private lemma integral_tail_left_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ (m : ℝ) / 2) :
    ∫ t in Set.Ioc 0 (saddleTime m n - η * (n : ℝ)), |laplaceIntegrand m n t| ≤
      ((saddleParam m (3 * η / (8 * (m : ℝ))) /
          (1 - saddleParam m (3 * η / (8 * (m : ℝ))))) ^ 2 / (3 * η / (8 * (m : ℝ)))) *
        ((m : ℝ) - 1) ^ (m * n) *
        Real.exp (-(η * (3 * η / (8 * (m : ℝ))) / 2) * (n : ℝ)) := by
  let s₀ : ℝ := 3 * η / (8 * (m : ℝ))
  let rL : ℝ := saddleParam m s₀
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : |s₀| ≤ 1 / 4 := by
    rw [abs_of_pos hs₀_pos]; dsimp only [s₀]; rw [div_le_iff₀ (by linarith)]; linarith
  let K : ℝ := (rL / (1 - rL)) ^ 2 * ((m : ℝ) - 1) ^ (m * n) *
    Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s₀ ^ 2 - saddleTime m n * s₀)
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hK_nn : 0 ≤ K := by positivity
  set b : ℝ := saddleTime m n - η * (n : ℝ)
  have hsub_oi : Set.Ioc (0 : ℝ) b ⊆ Set.Ioi 0 := fun _ hx ↦ hx.1
  have hsub_ic : Set.Ioc (0 : ℝ) b ⊆ Set.Iic b := fun _ hx ↦ hx.2
  have hf_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ |laplaceIntegrand m n t|) (Set.Ioc 0 b) :=
    (integrableOn_abs_laplaceIntegrand m n).mono_set hsub_oi
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ K * Real.exp (s₀ * t)) (Set.Ioc 0 b) :=
    ((integrableOn_exp_mul_Iic hs₀_pos b).mono_set hsub_ic).const_mul K
  have hint_mono :
      ∫ t in Set.Ioc 0 b, |laplaceIntegrand m n t| ≤ ∫ t in Set.Ioc 0 b, K * Real.exp (s₀ * t) :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Ioc fun t ht ↦
      abs_laplaceIntegrand_le_tail_exp hm hn ht.1.le hs₀_le
  have hint_exp :
      ∫ t in Set.Ioc 0 b, K * Real.exp (s₀ * t) ≤ K * (Real.exp (s₀ * b) / s₀) := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK_nn
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Iic b)] fun t : ℝ ↦ Real.exp (s₀ * t) :=
      Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    exact (MeasureTheory.setIntegral_mono_set (integrableOn_exp_mul_Iic hs₀_pos b) hnn
      hsub_ic.eventuallySubset).trans_eq (integral_exp_mul_Iic hs₀_pos b)
  have hid : (4 / 3) * (m : ℝ) * (n : ℝ) * s₀ ^ 2 - saddleTime m n * s₀ + s₀ * b =
      -(η * s₀ / 2) * (n : ℝ) := by
    dsimp only [b, s₀]
    rw [saddleTime_def]
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  exact (hint_mono.trans hint_exp).trans_eq (by
    calc K * (Real.exp (s₀ * b) / s₀)
        = ((rL / (1 - rL)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) *
            (Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s₀ ^ 2 - saddleTime m n * s₀) *
              Real.exp (s₀ * b)) := by dsimp only [K]; ring
      _ = ((rL / (1 - rL)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) *
            Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * s₀ ^ 2 - saddleTime m n * s₀ + s₀ * b) := by
          rw [← Real.exp_add]
      _ = _ := by rw [hid])

private lemma integral_tail_mid_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ (m : ℝ) / 2) :
    ∫ t in Set.Icc (saddleTime m n + η * (n : ℝ)) (2 * saddleTime m n),
        |laplaceIntegrand m n t| ≤
      ((saddleParam m (-(3 * η / (8 * (m : ℝ)))) /
          (1 - saddleParam m (-(3 * η / (8 * (m : ℝ)))))) ^ 2 / (3 * η / (8 * (m : ℝ)))) *
        ((m : ℝ) - 1) ^ (m * n) *
        Real.exp (-(η * (3 * η / (8 * (m : ℝ))) / 2) * (n : ℝ)) := by
  let s₀ : ℝ := 3 * η / (8 * (m : ℝ))
  let rM : ℝ := saddleParam m (-s₀)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : |-s₀| ≤ 1 / 4 := by
    rw [abs_neg, abs_of_pos hs₀_pos]; dsimp only [s₀]; rw [div_le_iff₀ (by linarith)]; linarith
  let K : ℝ := (rM / (1 - rM)) ^ 2 * ((m : ℝ) - 1) ^ (m * n) *
    Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-s₀) ^ 2 - saddleTime m n * (-s₀))
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hK_nn : 0 ≤ K := by positivity
  set a : ℝ := saddleTime m n + η * (n : ℝ)
  have ha_pos : 0 < a := add_pos (saddleTime_pos hm hn) (mul_pos hη0 hn_pos)
  have hsub_oi : Set.Icc a (2 * saddleTime m n) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ ha_pos.trans_le hx.1
  have hsub_ci : Set.Icc a (2 * saddleTime m n) ⊆ Set.Ici a := fun _ hx ↦ hx.1
  have hf_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ |laplaceIntegrand m n t|)
      (Set.Icc a (2 * saddleTime m n)) :=
    (integrableOn_abs_laplaceIntegrand m n).mono_set hsub_oi
  have hint_ici : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t)) (Set.Ici a) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs₀_pos) a)
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ K * Real.exp (-s₀ * t))
      (Set.Icc a (2 * saddleTime m n)) :=
    (hint_ici.mono_set hsub_ci).const_mul K
  have hint_mono :
      ∫ t in Set.Icc a (2 * saddleTime m n), |laplaceIntegrand m n t| ≤
        ∫ t in Set.Icc a (2 * saddleTime m n), K * Real.exp (-s₀ * t) :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Icc fun t ht ↦
      abs_laplaceIntegrand_le_tail_exp hm hn (ha_pos.trans_le ht.1).le hs₀_le
  have hint_exp :
      ∫ t in Set.Icc a (2 * saddleTime m n), K * Real.exp (-s₀ * t) ≤
        K * (Real.exp (-s₀ * a) / s₀) := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK_nn
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici a)] fun t : ℝ ↦ Real.exp (-s₀ * t) :=
      Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
    have h1 := MeasureTheory.setIntegral_mono_set hint_ici hnn hsub_ci.eventuallySubset
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs₀_pos) a] at h1
    exact h1.trans_eq (by ring)
  have hid : (4 / 3) * (m : ℝ) * (n : ℝ) * (-s₀) ^ 2 - saddleTime m n * (-s₀) + -s₀ * a =
      -(η * s₀ / 2) * (n : ℝ) := by
    dsimp only [a, s₀]
    rw [saddleTime_def]
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  exact (hint_mono.trans hint_exp).trans_eq (by
    calc K * (Real.exp (-s₀ * a) / s₀)
        = ((rM / (1 - rM)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) *
            (Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-s₀) ^ 2 - saddleTime m n * (-s₀)) *
              Real.exp (-s₀ * a)) := by dsimp only [K]; ring
      _ = ((rM / (1 - rM)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) *
            Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-s₀) ^ 2 -
              saddleTime m n * (-s₀) + -s₀ * a) := by rw [← Real.exp_add]
      _ = _ := by rw [hid])

private lemma integral_tail_right_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t| ≤
      (4 * (saddleParam m (-(1 / 4 : ℝ)) / (1 - saddleParam m (-(1 / 4 : ℝ)))) ^ 2) *
        ((m : ℝ) - 1) ^ (m * n) *
        Real.exp (-((m : ℝ) * (2 * (m : ℝ) + 1) / (12 * ((m : ℝ) - 1))) * (n : ℝ)) := by
  let rR : ℝ := saddleParam m (-(1 / 4 : ℝ))
  let cR : ℝ := (m : ℝ) * (2 * (m : ℝ) + 1) / (12 * ((m : ℝ) - 1))
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hs_le : |-(1 / 4 : ℝ)| ≤ 1 / 4 := by norm_num
  let K : ℝ := (rR / (1 - rR)) ^ 2 * ((m : ℝ) - 1) ^ (m * n) *
    Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-(1 / 4 : ℝ)) ^ 2 -
      saddleTime m n * (-(1 / 4 : ℝ)))
  have ht0_pos : 0 < 2 * saddleTime m n := mul_pos two_pos (saddleTime_pos hm hn)
  have hsub_oi : Set.Ici (2 * saddleTime m n) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ ht0_pos.trans_le hx
  have hf_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ |laplaceIntegrand m n t|)
      (Set.Ici (2 * saddleTime m n)) :=
    (integrableOn_abs_laplaceIntegrand m n).mono_set hsub_oi
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ K * Real.exp (-(1 / 4 : ℝ) * t))
      (Set.Ici (2 * saddleTime m n)) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by norm_num) (2 * saddleTime m n))).const_mul K
  have hint_mono :
      ∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t| ≤
        ∫ t in Set.Ici (2 * saddleTime m n), K * Real.exp (-(1 / 4 : ℝ) * t) :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Ici fun t ht ↦
      abs_laplaceIntegrand_le_tail_exp hm hn (ht0_pos.trans_le ht).le hs_le
  have hint_exp :
      ∫ t in Set.Ici (2 * saddleTime m n), K * Real.exp (-(1 / 4 : ℝ) * t) =
        K * (4 * Real.exp (-(1 / 4 : ℝ) * (2 * saddleTime m n))) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (by norm_num) (2 * saddleTime m n)]
    ring
  have hid : (4 / 3) * (m : ℝ) * (n : ℝ) * (-(1 / 4 : ℝ)) ^ 2 -
      saddleTime m n * (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) * (2 * saddleTime m n) =
      -cR * (n : ℝ) := by
    rw [saddleTime_def]; dsimp only [cR]; have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  exact hint_mono.trans_eq (hint_exp.trans (by
    calc K * (4 * Real.exp (-(1 / 4 : ℝ) * (2 * saddleTime m n)))
        = (4 * (rR / (1 - rR)) ^ 2) * ((m : ℝ) - 1) ^ (m * n) *
            (Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-(1 / 4 : ℝ)) ^ 2 -
                saddleTime m n * (-(1 / 4 : ℝ))) *
              Real.exp (-(1 / 4 : ℝ) * (2 * saddleTime m n))) := by dsimp only [K]; ring
      _ = (4 * (rR / (1 - rR)) ^ 2) * ((m : ℝ) - 1) ^ (m * n) *
            Real.exp ((4 / 3) * (m : ℝ) * (n : ℝ) * (-(1 / 4 : ℝ)) ^ 2 -
              saddleTime m n * (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) * (2 * saddleTime m n)) := by
          rw [← Real.exp_add]
      _ = _ := by rw [hid]))

/-- Unscaled exponential decay bound on the three outer tail intervals. -/
theorem outer_tail_abs_integral_le {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    ∃ C_tail > (0 : ℝ), ∃ c_tail > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∫ t in Set.Ioc 0 (saddleTime m n - η * (n : ℝ)), |laplaceIntegrand m n t|) +
        (∫ t in Set.Icc (saddleTime m n + η * (n : ℝ)) (2 * saddleTime m n),
          |laplaceIntegrand m n t|) +
        (∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t|) ≤
      C_tail * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  let s₀ : ℝ := 3 * η / (8 * (m : ℝ))
  let rL : ℝ := saddleParam m s₀
  let rM : ℝ := saddleParam m (-s₀)
  let rR : ℝ := saddleParam m (-(1 / 4 : ℝ))
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : |s₀| ≤ 1 / 4 := by
    rw [abs_of_pos hs₀_pos]; dsimp only [s₀]; rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hrL_pos, hrL_lt⟩ := saddleParam_mem_Ioo hm hs₀_le
  let c₁ : ℝ := η * s₀ / 2
  let cR : ℝ := (m : ℝ) * (2 * (m : ℝ) + 1) / (12 * ((m : ℝ) - 1))
  let c_tail : ℝ := min c₁ cR
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hcR_pos : 0 < cR := by dsimp only [cR]; positivity
  have hc_pos : 0 < c_tail := lt_min hc₁_pos hcR_pos
  let C_tail : ℝ := (rL / (1 - rL)) ^ 2 / s₀ + (rM / (1 - rM)) ^ 2 / s₀ +
    4 * (rR / (1 - rR)) ^ 2
  have hC_pos : 0 < C_tail := by
    have hL : 0 < (rL / (1 - rL)) ^ 2 / s₀ :=
      div_pos (pow_pos (div_pos hrL_pos (sub_pos.mpr hrL_lt)) 2) hs₀_pos
    have hM : 0 ≤ (rM / (1 - rM)) ^ 2 / s₀ := by positivity
    have hR : 0 ≤ 4 * (rR / (1 - rR)) ^ 2 := by positivity
    dsimp only [C_tail]; linarith
  refine ⟨C_tail, hC_pos, c_tail, hc_pos, fun n hn ↦ ?_⟩
  have h1 := integral_tail_left_le hm hn hη0 hη
  have h2 := integral_tail_mid_le hm hn hη0 hη
  have h3 := integral_tail_right_le hm hn
  have hexp1 : Real.exp (-c₁ * (n : ℝ)) ≤ Real.exp (-c_tail * (n : ℝ)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ cR)) (Nat.cast_nonneg n))
  have hexpR : Real.exp (-cR * (n : ℝ)) ≤ Real.exp (-c_tail * (n : ℝ)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ cR)) (Nat.cast_nonneg n))
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left hexpR (by positivity))
  calc (∫ t in Set.Ioc 0 (saddleTime m n - η * (n : ℝ)), |laplaceIntegrand m n t|) +
        (∫ t in Set.Icc (saddleTime m n + η * (n : ℝ)) (2 * saddleTime m n),
          |laplaceIntegrand m n t|) +
        (∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t|)
      ≤ ((rL / (1 - rL)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ)) +
        ((rM / (1 - rM)) ^ 2 / s₀) * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ)) +
        (4 * (rR / (1 - rR)) ^ 2) * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ)) := by
        dsimp only [rL, rM, rR, s₀]
        linarith [h1', h2', h3']
    _ = C_tail * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ)) := by
        dsimp only [C_tail]; ring

/-- Rescaled exponential decay bound on the three outer tail intervals. -/
theorem outer_tail_rescaled_abs_integral_le {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    ∃ C_tail > (0 : ℝ), ∃ c_tail > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      asymptoticScale m n *
        ((∫ t in Set.Ioc 0 (saddleTime m n - η * (n : ℝ)), |laplaceIntegrand m n t|) +
          (∫ t in Set.Icc (saddleTime m n + η * (n : ℝ)) (2 * saddleTime m n),
            |laplaceIntegrand m n t|) +
          (∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t|)) ≤
      C_tail * (n : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-c_tail * (n : ℝ)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C₁, hC₁, c_tail, hc_tail, hbd⟩ := outer_tail_abs_integral_le hm hη0 hη
  let C_tail : ℝ := (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * C₁
  have hC_pos : 0 < C_tail := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hC₁
  refine ⟨C_tail, hC_pos, c_tail, hc_tail, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm1_pow_ne : ((m : ℝ) - 1) ^ (m * n) ≠ 0 := (pow_pos hm1_pos _).ne'
  have hrpow_le : (n : ℝ) ^ (((m : ℝ) - 1) / 2) ≤ (n : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (hbd n hn) (asymptoticScale_nonneg (n := n) hm)
  refine hmul.trans ?_
  rw [asymptoticScale_def, Real.mul_rpow (by positivity) (by positivity)]
  have hcancel :
      ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (n : ℝ) ^ (((m : ℝ) - 1) / 2) /
          ((m : ℝ) - 1) ^ (m * n)) *
        (C₁ * ((m : ℝ) - 1) ^ (m * n) * Real.exp (-c_tail * (n : ℝ))) =
      C_tail * (n : ℝ) ^ (((m : ℝ) - 1) / 2) * Real.exp (-c_tail * (n : ℝ)) := by
    dsimp only [C_tail]
    field_simp
  rw [hcancel]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le hC_pos.le) (Real.exp_pos _).le

private lemma setIntegral_abs_outer_le_three_pieces {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ (m : ℝ) / 2) :
    ∫ t in Set.Ioi (0 : ℝ) \ Set.Icc (saddleTime m n - η * (n : ℝ))
        (saddleTime m n + η * (n : ℝ)), |laplaceIntegrand m n t| ≤
      (∫ t in Set.Ioc 0 (saddleTime m n - η * (n : ℝ)), |laplaceIntegrand m n t|) +
        (∫ t in Set.Icc (saddleTime m n + η * (n : ℝ)) (2 * saddleTime m n),
          |laplaceIntegrand m n t|) +
        (∫ t in Set.Ici (2 * saddleTime m n), |laplaceIntegrand m n t|) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set a : ℝ := saddleTime m n - η * (n : ℝ)
  set b : ℝ := saddleTime m n + η * (n : ℝ)
  set c : ℝ := 2 * saddleTime m n
  have ha_pos : 0 < a := by
    have h1 : η ≤ (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) :=
      hη.trans ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by nlinarith))
    have hle : η * (n : ℝ) ≤ saddleTime m n / 2 := by
      rw [saddleTime_def]
      calc η * (n : ℝ) ≤ (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 1)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = (m : ℝ) ^ 2 / ((m : ℝ) - 1) * (n : ℝ) / 2 := by field_simp
    have ht0 := saddleTime_pos hm hn
    dsimp only [a]
    linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith [mul_pos hη0 hn_pos]
  have hbc : b ≤ c := by
    have h1 : η ≤ (m : ℝ) ^ 2 / ((m : ℝ) - 1) :=
      hη.trans ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by nlinarith))
    have hle : η * (n : ℝ) ≤ saddleTime m n := by
      rw [saddleTime_def]; exact mul_le_mul_of_nonneg_right h1 hn_pos.le
    dsimp only [b, c]; linarith
  let f : ℝ → ℝ := fun t ↦ |laplaceIntegrand m n t|
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    integrableOn_abs_laplaceIntegrand m n
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 a ∪ (Set.Ico b c ∪ Set.Ici c))] f :=
    Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  have hsub_all : Set.Ioi (0 : ℝ) \ Set.Icc a b ⊆ Set.Ioo 0 a ∪ (Set.Ico b c ∪ Set.Ici c) := by
    intro t ⟨ht0, hnot⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact Or.inl ⟨ht0, hlt⟩
    · rcases lt_or_ge t c with htc | htc
      · exact Or.inr (Or.inl ⟨hgt.le, htc⟩)
      · exact Or.inr (Or.inr htc)
  have hsub_oi : Set.Ioo 0 a ∪ (Set.Ico b c ∪ Set.Ici c) ⊆ Set.Ioi 0 := by
    intro t ht
    rcases ht with ⟨ht0, _⟩ | ⟨hbt, _⟩ | hct
    · exact ht0
    · exact ha_pos.trans_le (hab.trans hbt)
    · exact ha_pos.trans_le (hab.trans (hbc.trans hct))
  have hint_oo : MeasureTheory.IntegrableOn f (Set.Ioo 0 a) :=
    hf_int.mono_set (fun _ hx ↦ hx.1)
  have hint_co : MeasureTheory.IntegrableOn f (Set.Ico b c) :=
    hf_int.mono_set (fun _ hx ↦ ha_pos.trans_le (hab.trans hx.1))
  have hint_ci : MeasureTheory.IntegrableOn f (Set.Ici c) :=
    hf_int.mono_set (fun _ hx ↦ ha_pos.trans_le (hab.trans (hbc.trans hx)))
  have hdisj1 : Disjoint (Set.Ioo 0 a) (Set.Ico b c ∪ Set.Ici c) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rcases h2 with h2 | h2
    · linarith [h1.2, h2.1]
    · rw [Set.mem_Ici] at h2; linarith [h1.2, h2, hab, hbc]
  have hdisj2 : Disjoint (Set.Ico b c) (Set.Ici c) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rw [Set.mem_Ici] at h2
    linarith [h1.2, h2]
  have hstep1 :=
    MeasureTheory.setIntegral_mono_set (hf_int.mono_set hsub_oi) hf_nn hsub_all.eventuallySubset
  have hstep2 :
      ∫ t in Set.Ioo 0 a ∪ (Set.Ico b c ∪ Set.Ici c), f t =
        (∫ t in Set.Ioo 0 a, f t) + ((∫ t in Set.Ico b c, f t) + (∫ t in Set.Ici c, f t)) := by
    rw [MeasureTheory.setIntegral_union hdisj1 (measurableSet_Ico.union measurableSet_Ici)
      hint_oo (hint_co.union hint_ci),
      MeasureTheory.setIntegral_union hdisj2 measurableSet_Ici hint_co hint_ci]
  have hsub_oc : Set.Ioo 0 a ⊆ Set.Ioc 0 a := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hsub_cc : Set.Ico b c ⊆ Set.Icc b c := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hle1 : ∫ t in Set.Ioo 0 a, f t ≤ ∫ t in Set.Ioc 0 a, f t :=
    MeasureTheory.setIntegral_mono_set (hf_int.mono_set (fun _ hx ↦ hx.1))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsub_oc.eventuallySubset
  have hle2 : ∫ t in Set.Ico b c, f t ≤ ∫ t in Set.Icc b c, f t :=
    MeasureTheory.setIntegral_mono_set
      (hf_int.mono_set (fun _ hx ↦ ha_pos.trans_le (hab.trans hx.1)))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsub_cc.eventuallySubset
  linarith [hstep1, hstep2, hle1, hle2]

/-- Exponential bound on the rescaled outer integral of `|laplaceIntegrand m n t|`. -/
theorem outer_tail_set_abs_integral_le {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    ∃ C_tail > (0 : ℝ), ∃ c_tail > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      asymptoticScale m n *
        ∫ t in Set.Ioi (0 : ℝ) \ Set.Icc (saddleTime m n - η * (n : ℝ))
          (saddleTime m n + η * (n : ℝ)), |laplaceIntegrand m n t| ≤
      C_tail * (n : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-c_tail * (n : ℝ)) := by
  obtain ⟨C_tail, hC, c_tail, hc, hbd⟩ := outer_tail_rescaled_abs_integral_le hm hη0 hη
  refine ⟨C_tail, hC, c_tail, hc, fun n hn ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (setIntegral_abs_outer_le_three_pieces hm hn hη0 hη)
    (asymptoticScale_nonneg hm)).trans (hbd n hn)

/-- Vanishing of the rescaled outer tail integral of `|laplaceIntegrand m n t|` as `n → ∞`. -/
theorem tendsto_outer_tail_abs_zero {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ asymptoticScale m n *
        ∫ t in Set.Ioi (0 : ℝ) \ Set.Icc (saddleTime m n - η * (n : ℝ))
          (saddleTime m n + η * (n : ℝ)), |laplaceIntegrand m n t|)
      Filter.atTop (nhds 0) := by
  obtain ⟨C_tail, _, c_tail, hc_tail, hbd⟩ := outer_tail_set_abs_integral_le hm hη0 hη
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ C_tail * ((n : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-c_tail * (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / 2) c_tail hc_tail).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h0.const_mul C_tail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      mul_nonneg (asymptoticScale_nonneg hm) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa only [mul_assoc] using hbd n hn

/-- Vanishing of the rescaled outer tail integral of `laplaceIntegrand m n t` as `n → ∞`. -/
theorem tendsto_outer_tail_zero {m : ℕ} (hm : 3 ≤ m) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ (m : ℝ) / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ asymptoticScale m n *
        ∫ t in Set.Ioi (0 : ℝ) \ Set.Icc (saddleTime m n - η * (n : ℝ))
          (saddleTime m n + η * (n : ℝ)), laplaceIntegrand m n t)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_outer_tail_abs_zero hm hη0 hη)
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (asymptoticScale_nonneg hm)]
  refine mul_le_mul_of_nonneg_left ?_ (asymptoticScale_nonneg hm)
  simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
    (fun t ↦ laplaceIntegrand m n t)

end Papers.arxiv_2510_26597
