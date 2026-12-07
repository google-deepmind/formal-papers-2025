module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Depressed Cubic Roots, Jacobi Elliptic Solitons, and Periodic ODE Classification

This module develops the depressed cubic root theory, Jacobi `sn²` periodic soliton curvature
profiles, uniqueness and classification of nontrivial periodic solutions of the stationary KdV
soliton ODE, and the scaling reduction to `μ = 2` (including the counterexample for the
arc-length scaling exponent in Remark 4.9) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.hasThreeRealCubicRoots_iff_disc`,
  `Papers.arxiv_2502_06035.cubic_factor`,
  `Papers.arxiv_2502_06035.cubicRoots_of_ordered_sum_zero`:
  discriminant characterization, trigonometric Vieta identities, root ordering, signs, continuity,
  asymptotic limits, and ratio monotonicity for `x³ - λ x - μ = 0`.
* `Papers.arxiv_2502_06035.solitonModulus_pos`,
  `Papers.arxiv_2502_06035.solitonModulus_sq_lt_one`,
  `Papers.arxiv_2502_06035.solitonFreq_pos`,
  `Papers.arxiv_2502_06035.satisfiesSolitonCurvatureODE_jacobiSolitonCurvature`,
  `Papers.arxiv_2502_06035.contDiff_jacobiSolitonCurvature`,
  `Papers.arxiv_2502_06035.isLeast_jacobiSolitonCurvature_period`,
  `Papers.arxiv_2502_06035.solitonPeriod_eq_integral`:
  modulus/frequency bounds, derivatives, smoothness, soliton ODE satisfaction, monotonicity,
  minimal period, and elliptic integral period representation for `jacobiSolitonCurvature`.
* `Papers.arxiv_2502_06035.exists_translate_jacobiSolitonCurvature_of_periodic`,
  `Papers.arxiv_2502_06035.const_of_periodic_of_not_hasThreeRealCubicRoots`:
  classification of nontrivial periodic solutions of the stationary KdV soliton ODE.
* `Papers.arxiv_2502_06035.satisfiesSolitonCurvatureODE_scale_mu`,
  `Papers.arxiv_2502_06035.progressionAngle_scale_mu`,
  `Papers.arxiv_2502_06035.remark47_printed_scaling_counterexample`:
  correct `μ = 2` scaling reduction, invariance of `progressionAngle`, and counterexample showing
  that the printed arc-length scaling exponent `-2/3` fails to preserve the soliton ODE.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4, Remarks 4.1, 4.2, and 4.9, and the period
  integral identities in Sections 4.1–4.4.
-/

public section

namespace Papers.arxiv_2502_06035

open Filter MeasureTheory Real Set TauCeti.Real
open scoped Interval Topology

/-! ### 1. Depressed cubic `x³ - λ x - μ = 0` and trigonometric roots -/

/-- Discriminant characterization of `HasThreeRealCubicRoots`: `λ > 3 (μ / 2)^{2/3}` if and only
if `λ > 0` and `27 μ² < 4 λ³`. -/
theorem hasThreeRealCubicRoots_iff_disc {lam μ : ℝ} :
    HasThreeRealCubicRoots lam μ ↔ 0 < lam ∧ 27 * μ ^ 2 < 4 * lam ^ 3 := by
  rw [hasThreeRealCubicRoots_iff]
  have hnonneg : 0 ≤ ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
  have hcube : (((μ / 2) ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = (μ / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _)]; norm_num
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (mul_nonneg (by norm_num) hnonneg) h, ?_⟩
    have hpow := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) hnonneg) (by norm_num : 3 ≠ 0)
    rw [mul_pow, hcube] at hpow; linarith
  · rintro ⟨hlam, hdisc⟩
    have hpow : (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)) ^ 3 < lam ^ 3 := by
      rw [mul_pow, hcube]; linarith
    by_contra hle; push Not at hle
    linarith [pow_le_pow_left₀ hlam.le hle 3]

/-- Under `HasThreeRealCubicRoots lam μ`, the argument of `arccos` in `cubicAngle` lies strictly
inside `(-1, 1)`. -/
theorem abs_arg_cubicAngle_lt_one {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    |-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)| < 1 := by
  rcases hasThreeRealCubicRoots_iff_disc.mp h with ⟨hlam, hdisc⟩
  have h3lam : 0 ≤ 3 / lam := div_nonneg (by norm_num) hlam.le
  have hsq : |-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)| ^ 2 < 1 := by
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((3 / lam) ^ (3 / 2 : ℝ)), ← Real.rpow_mul h3lam,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, div_pow,
      show (-(μ / 2)) ^ 2 * (3 ^ 3 / lam ^ 3) = 27 * μ ^ 2 / (4 * lam ^ 3) by ring,
      div_lt_one (by positivity)]
    exact hdisc
  nlinarith [abs_nonneg (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ))]

/-- Under `HasThreeRealCubicRoots lam μ`, `cubicAngle lam μ ∈ (0, π)`. -/
theorem cubicAngle_mem_Ioo {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicAngle lam μ ∈ Ioo 0 π := by
  rcases abs_lt.mp (abs_arg_cubicAngle_lt_one h) with ⟨hlo, hhi⟩
  rw [cubicAngle_apply]
  exact ⟨arccos_pos.mpr hhi, arccos_lt_pi.mpr hlo⟩

/-- Cosine evaluation `cos (cubicAngle lam μ) = -(μ / 2) * (3 / lam) ^ (3 / 2)` under the
discriminant condition. -/
theorem cos_cubicAngle {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cos (cubicAngle lam μ) = -(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ) := by
  rcases abs_lt.mp (abs_arg_cubicAngle_lt_one h) with ⟨hlo, hhi⟩
  rw [cubicAngle_apply]; exact cos_arccos hlo.le hhi.le

private lemma amp_pos {lam : ℝ} (hlam : 0 < lam) : 0 < 2 * √(3 * lam) / 3 := by positivity

private lemma amp_sq {lam : ℝ} (hlam : 0 < lam) : (2 * √(3 * lam) / 3) ^ 2 = 4 * lam / 3 := by
  calc (2 * √(3 * lam) / 3) ^ 2 = 4 * (√(3 * lam)) ^ 2 / 9 := by ring
    _ = 4 * (3 * lam) / 9 := by rw [sq_sqrt (by positivity)]
    _ = 4 * lam / 3 := by ring

private lemma amp_cube_mul_rpow {lam : ℝ} (hlam : 0 < lam) :
    (2 * √(3 * lam) / 3) ^ 3 * (3 / lam) ^ (3 / 2 : ℝ) = 8 := by
  have h3lam : 0 < 3 / lam := div_pos (by norm_num) hlam
  have hsqrt : √(3 * lam) * √(3 / lam) = 3 := by
    rw [← sqrt_mul (by positivity : 0 ≤ 3 * lam),
      show 3 * lam * (3 / lam) = 3 ^ 2 by field_simp, sqrt_sq (by norm_num)]
  have hrpow : (3 / lam) ^ (3 / 2 : ℝ) = (√(3 / lam)) ^ 3 := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h3lam.le]; norm_num
  rw [hrpow]
  calc (2 * √(3 * lam) / 3) ^ 3 * (√(3 / lam)) ^ 3
      = 8 / 27 * (√(3 * lam) * √(3 / lam)) ^ 3 := by ring
    _ = 8 := by rw [hsqrt]; norm_num

/-- Strict inequality `cubicRoot1 lam μ < cubicRoot2 lam μ`. -/
theorem cubicRoot1_lt_cubicRoot2 {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ < cubicRoot2 lam μ := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rcases cubicAngle_mem_Ioo h with ⟨hθ0, hθπ⟩
  rw [cubicRoot1_apply, cubicRoot2_apply]
  set φ := cubicAngle lam μ / 3
  rw [show (cubicAngle lam μ + π) / 3 = φ + π / 3 by ring, cos_add, cos_pi_div_three,
    sin_pi_div_three]
  have hdiff :
      2 * √(3 * lam) / 3 * (cos φ * (1 / 2) - sin φ * (√3 / 2)) -
        -(2 * √(3 * lam) / 3) * cos φ =
      2 * √(3 * lam) / 3 * √3 * sin (π / 3 - φ) := by
    rw [sin_sub, sin_pi_div_three, cos_pi_div_three]; ring_nf
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hsin : 0 < sin (π / 3 - φ) :=
    sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith) (by dsimp [φ]; linarith)
  have hpos : 0 < 2 * √(3 * lam) / 3 * √3 * sin (π / 3 - φ) := by
    have := amp_pos hlam; positivity
  linarith

/-- Strict inequality `cubicRoot2 lam μ < cubicRoot3 lam μ`. -/
theorem cubicRoot2_lt_cubicRoot3 {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot2 lam μ < cubicRoot3 lam μ := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rcases cubicAngle_mem_Ioo h with ⟨hθ0, hθπ⟩
  rw [cubicRoot2_apply, cubicRoot3_apply]
  set φ := cubicAngle lam μ / 3
  rw [show (cubicAngle lam μ + π) / 3 = φ + π / 3 by ring,
    show (cubicAngle lam μ - π) / 3 = φ - π / 3 by ring,
    cos_add, cos_sub, cos_pi_div_three, sin_pi_div_three]
  have hsin : 0 < sin φ :=
    sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith) (by dsimp [φ]; linarith)
  have hpos : 0 < 2 * √(3 * lam) / 3 * √3 * sin φ := by have := amp_pos hlam; positivity
  linarith

/-- Strict inequality `cubicRoot1 lam μ < cubicRoot3 lam μ`. -/
theorem cubicRoot1_lt_cubicRoot3 {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ < cubicRoot3 lam μ :=
  lt_trans (cubicRoot1_lt_cubicRoot2 h) (cubicRoot2_lt_cubicRoot3 h)

/-- First Vieta identity: the three roots of the depressed cubic sum to zero. -/
theorem cubicRoot_sum {lam μ : ℝ} :
    cubicRoot1 lam μ + cubicRoot2 lam μ + cubicRoot3 lam μ = 0 := by
  rw [cubicRoot1_apply, cubicRoot2_apply, cubicRoot3_apply]
  set φ := cubicAngle lam μ / 3
  rw [show (cubicAngle lam μ + π) / 3 = φ + π / 3 by ring,
    show (cubicAngle lam μ - π) / 3 = φ - π / 3 by ring,
    cos_add, cos_sub, cos_pi_div_three, sin_pi_div_three]; ring

/-- Second Vieta identity: `x₁ x₂ + x₂ x₃ + x₃ x₁ = -λ`. -/
theorem cubicRoot_sum_mul {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ * cubicRoot2 lam μ + cubicRoot2 lam μ * cubicRoot3 lam μ +
      cubicRoot3 lam μ * cubicRoot1 lam μ = -lam := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rw [cubicRoot1_apply, cubicRoot2_apply, cubicRoot3_apply]
  set A := 2 * √(3 * lam) / 3; set φ := cubicAngle lam μ / 3
  rw [show (cubicAngle lam μ + π) / 3 = φ + π / 3 by ring,
    show (cubicAngle lam μ - π) / 3 = φ - π / 3 by ring,
    cos_add, cos_sub, cos_pi_div_three, sin_pi_div_three]
  calc -A * cos φ * (A * (cos φ * (1 / 2) - sin φ * (√3 / 2))) +
        A * (cos φ * (1 / 2) - sin φ * (√3 / 2)) * (A * (cos φ * (1 / 2) + sin φ * (√3 / 2))) +
        A * (cos φ * (1 / 2) + sin φ * (√3 / 2)) * (-A * cos φ)
      = -(A ^ 2) * ((3 / 4) * cos φ ^ 2 + ((√3) ^ 2 / 4) * sin φ ^ 2) := by ring
    _ = -(A ^ 2) * ((3 / 4) * (sin φ ^ 2 + cos φ ^ 2)) := by
        rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    _ = -lam := by rw [sin_sq_add_cos_sq φ, amp_sq hlam]; ring

/-- Third Vieta identity: `x₁ x₂ x₃ = μ`. -/
theorem cubicRoot_prod {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ * cubicRoot2 lam μ * cubicRoot3 lam μ = μ := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rw [cubicRoot1_apply, cubicRoot2_apply, cubicRoot3_apply]
  set A := 2 * √(3 * lam) / 3; set φ := cubicAngle lam μ / 3
  rw [show (cubicAngle lam μ + π) / 3 = φ + π / 3 by ring,
    show (cubicAngle lam μ - π) / 3 = φ - π / 3 by ring,
    cos_add, cos_sub, cos_pi_div_three, sin_pi_div_three]
  have hcos3 : 4 * cos φ ^ 3 - 3 * cos φ = cos (cubicAngle lam μ) := by
    rw [show cubicAngle lam μ = 3 * φ by ring, cos_three_mul]
  calc -A * cos φ * (A * (cos φ * (1 / 2) - sin φ * (√3 / 2))) *
        (A * (cos φ * (1 / 2) + sin φ * (√3 / 2)))
      = -(A ^ 3 / 4) * (cos φ ^ 3 - (√3) ^ 2 * cos φ * sin φ ^ 2) := by ring
    _ = -(A ^ 3 / 4) * (4 * cos φ ^ 3 - 3 * cos φ) := by
        rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sin_sq φ]; ring
    _ = -(A ^ 3 / 4) * (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) := by rw [hcos3, cos_cubicAngle h]
    _ = (μ / 8) * (A ^ 3 * (3 / lam) ^ (3 / 2 : ℝ)) := by ring
    _ = μ := by rw [amp_cube_mul_rpow hlam]; ring

/-- Factorization `x³ - λ x - μ = (x - x₁)(x - x₂)(x - x₃)` of the depressed cubic. -/
theorem cubic_factor {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) (x : ℝ) :
    x ^ 3 - lam * x - μ =
      (x - cubicRoot1 lam μ) * (x - cubicRoot2 lam μ) * (x - cubicRoot3 lam μ) := by
  linear_combination x ^ 2 * cubicRoot_sum (lam := lam) (μ := μ) +
    (-x) * cubicRoot_sum_mul h + cubicRoot_prod h

/-- `cubicRoot1 lam μ` is a root of `x³ - λ x - μ = 0`. -/
theorem cubicRoot1_eq_root {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ ^ 3 - lam * cubicRoot1 lam μ - μ = 0 := by rw [cubic_factor h]; ring

/-- `cubicRoot2 lam μ` is a root of `x³ - λ x - μ = 0`. -/
theorem cubicRoot2_eq_root {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot2 lam μ ^ 3 - lam * cubicRoot2 lam μ - μ = 0 := by rw [cubic_factor h]; ring

/-- `cubicRoot3 lam μ` is a root of `x³ - λ x - μ = 0`. -/
theorem cubicRoot3_eq_root {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot3 lam μ ^ 3 - lam * cubicRoot3 lam μ - μ = 0 := by rw [cubic_factor h]; ring

/-- The smallest real root `cubicRoot1 lam μ` is strictly negative. -/
theorem cubicRoot1_neg {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot1 lam μ < 0 := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rcases cubicAngle_mem_Ioo h with ⟨hθ0, hθπ⟩
  rw [cubicRoot1_apply]
  have hcos : 0 < cos (cubicAngle lam μ / 3) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hA := amp_pos hlam; nlinarith

/-- The largest real root `cubicRoot3 lam μ` is strictly positive. -/
theorem cubicRoot3_pos {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) :
    0 < cubicRoot3 lam μ := by
  have hlam : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  rcases cubicAngle_mem_Ioo h with ⟨hθ0, hθπ⟩
  rw [cubicRoot3_apply]
  have hcos : 0 < cos ((cubicAngle lam μ - π) / 3) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hA := amp_pos hlam; positivity

/-- When `μ > 0`, the middle root `cubicRoot2 lam μ` is strictly negative. -/
theorem cubicRoot2_neg_of_mu_pos {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) (hμ : 0 < μ) :
    cubicRoot2 lam μ < 0 := by
  nlinarith [cubicRoot_prod h, mul_neg_of_neg_of_pos (cubicRoot1_neg h) (cubicRoot3_pos h)]

/-- When `μ = 0` and `λ > 0`, the three roots are `-√λ`, `0`, and `√λ`. -/
theorem cubicRoot_of_mu_zero {lam : ℝ} (h : HasThreeRealCubicRoots lam 0) :
    cubicRoot1 lam 0 = -√lam ∧ cubicRoot2 lam 0 = 0 ∧ cubicRoot3 lam 0 = √lam := by
  have h1 := cubicRoot1_neg h; have h3 := cubicRoot3_pos h
  have hprod := cubicRoot_prod h; have hsum := cubicRoot_sum (lam := lam) (μ := 0)
  have hmul := cubicRoot_sum_mul h
  have hx2 : cubicRoot2 lam 0 = 0 := by
    rcases mul_eq_zero.mp hprod with h12 | h30
    · rcases mul_eq_zero.mp h12 with h10 | h20
      · linarith
      · exact h20
    · linarith
  have hx13 : cubicRoot1 lam 0 = -cubicRoot3 lam 0 := by linarith
  have hsq : cubicRoot3 lam 0 ^ 2 = lam := by rw [hx2, hx13] at hmul; nlinarith
  have hx3 : cubicRoot3 lam 0 = √lam := by
    calc cubicRoot3 lam 0 = √(cubicRoot3 lam 0 ^ 2) := (sqrt_sq h3.le).symm
      _ = √lam := by rw [hsq]
  exact ⟨by linarith, hx2, hx3⟩

/-- When `μ < 0`, the middle root `cubicRoot2 lam μ` is strictly positive. -/
theorem cubicRoot2_pos_of_mu_neg {lam μ : ℝ} (h : HasThreeRealCubicRoots lam μ) (hμ : μ < 0) :
    0 < cubicRoot2 lam μ := by
  nlinarith [cubicRoot_prod h, mul_neg_of_neg_of_pos (cubicRoot1_neg h) (cubicRoot3_pos h)]

/-- Converse Vieta theorem: any strictly ordered real triple `x₁ < x₂ < x₃` with `x₁ + x₂ + x₃ = 0`
satisfies the discriminant condition and is recovered by `cubicRoot1`, `cubicRoot2`,
`cubicRoot3`. -/
theorem cubicRoots_of_ordered_sum_zero {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hsum : x₁ + x₂ + x₃ = 0) :
    HasThreeRealCubicRoots (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) (x₁ * x₂ * x₃) ∧
      cubicRoot1 (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) (x₁ * x₂ * x₃) = x₁ ∧
      cubicRoot2 (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) (x₁ * x₂ * x₃) = x₂ ∧
      cubicRoot3 (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) (x₁ * x₂ * x₃) = x₃ := by
  set lam := -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁); set μ := x₁ * x₂ * x₃
  have hlam : 0 < lam := by
    have h6 : 6 * lam = (x₁ - x₂) ^ 2 + (x₂ - x₃) ^ 2 + (x₃ - x₁) ^ 2 -
        2 * (x₁ + x₂ + x₃) ^ 2 := by simp [lam]; ring
    rw [hsum] at h6; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h12.ne)]
  have hdisc : 27 * μ ^ 2 < 4 * lam ^ 3 := by
    have hx3 : x₃ = -(x₁ + x₂) := by linarith
    have hid : 4 * lam ^ 3 - 27 * μ ^ 2 = ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2 := by
      simp [lam, μ, hx3]; ring
    have hne : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.ne) (sub_ne_zero.mpr h23.ne))
        (sub_ne_zero.mpr (lt_trans h12 h23).ne')
    nlinarith [sq_pos_of_ne_zero hne]
  have hroots : HasThreeRealCubicRoots lam μ :=
    hasThreeRealCubicRoots_iff_disc.mpr ⟨hlam, hdisc⟩
  set y₁ := cubicRoot1 lam μ; set y₂ := cubicRoot2 lam μ; set y₃ := cubicRoot3 lam μ
  have hy12 := cubicRoot1_lt_cubicRoot2 hroots; have hy23 := cubicRoot2_lt_cubicRoot3 hroots
  have hmem : ∀ x, (x - x₁) * (x - x₂) * (x - x₃) = 0 → x = y₁ ∨ x = y₂ ∨ x = y₃ := by
    intro x hx
    have hpoly : (x - y₁) * (x - y₂) * (x - y₃) = (x - x₁) * (x - x₂) * (x - x₃) := by
      rw [← cubic_factor hroots x]; linear_combination x ^ 2 * hsum
    rw [← hpoly] at hx
    rcases mul_eq_zero.mp hx with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1')
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  have hx1m := hmem x₁ (by ring); have hx2m := hmem x₂ (by ring); have hx3m := hmem x₃ (by ring)
  refine ⟨hroots, ?_, ?_, ?_⟩ <;> rcases hx1m with h1 | h1 | h1 <;>
    rcases hx2m with h2 | h2 | h2 <;> rcases hx3m with h3 | h3 | h3 <;> linarith

/-- Continuity of `cubicAngle · μ` on `{lam | HasThreeRealCubicRoots lam μ}`. -/
theorem continuousOn_cubicAngle (μ : ℝ) :
    ContinuousOn (fun lam ↦ cubicAngle lam μ) {lam | HasThreeRealCubicRoots lam μ} := by
  have heq : (fun lam ↦ cubicAngle lam μ) =
      fun lam ↦ arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) :=
    funext fun lam ↦ cubicAngle_apply lam μ
  rw [heq]
  have hpos : ∀ lam ∈ {lam | HasThreeRealCubicRoots lam μ}, 0 < lam :=
    fun _ h ↦ (hasThreeRealCubicRoots_iff_disc.mp h).1
  refine continuous_arccos.comp_continuousOn (continuousOn_const.mul ?_)
  exact (continuousOn_const.div continuousOn_id (fun lam h ↦ (hpos lam h).ne')).rpow_const
    fun lam h ↦ Or.inl (div_ne_zero (by norm_num) (hpos lam h).ne')

/-- Continuity of `cubicRoot1 · μ` on `{lam | HasThreeRealCubicRoots lam μ}`. -/
theorem continuousOn_cubicRoot1 (μ : ℝ) :
    ContinuousOn (fun lam ↦ cubicRoot1 lam μ) {lam | HasThreeRealCubicRoots lam μ} := by
  have heq : (fun lam ↦ cubicRoot1 lam μ) =
      fun lam ↦ -(2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3) :=
    funext fun lam ↦ cubicRoot1_apply lam μ
  rw [heq]
  exact (Continuous.continuousOn (by fun_prop)).mul
    (continuous_cos.comp_continuousOn ((continuousOn_cubicAngle μ).div_const 3))

/-- Continuity of `cubicRoot2 · μ` on `{lam | HasThreeRealCubicRoots lam μ}`. -/
theorem continuousOn_cubicRoot2 (μ : ℝ) :
    ContinuousOn (fun lam ↦ cubicRoot2 lam μ) {lam | HasThreeRealCubicRoots lam μ} := by
  have heq : (fun lam ↦ cubicRoot2 lam μ) =
      fun lam ↦ (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ + π) / 3) :=
    funext fun lam ↦ cubicRoot2_apply lam μ
  rw [heq]
  exact (Continuous.continuousOn (by fun_prop)).mul
    (continuous_cos.comp_continuousOn
      (((continuousOn_cubicAngle μ).add continuousOn_const).div_const 3))

/-- Continuity of `cubicRoot3 · μ` on `{lam | HasThreeRealCubicRoots lam μ}`. -/
theorem continuousOn_cubicRoot3 (μ : ℝ) :
    ContinuousOn (fun lam ↦ cubicRoot3 lam μ) {lam | HasThreeRealCubicRoots lam μ} := by
  have heq : (fun lam ↦ cubicRoot3 lam μ) =
      fun lam ↦ (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3) :=
    funext fun lam ↦ cubicRoot3_apply lam μ
  rw [heq]
  exact (Continuous.continuousOn (by fun_prop)).mul
    (continuous_cos.comp_continuousOn
      (((continuousOn_cubicAngle μ).sub continuousOn_const).div_const 3))

private lemma threshold_rpow_eq {μ : ℝ} (hμ : 0 < μ) :
    ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) = (μ / 2) ^ (2 / 3 : ℝ) := by
  rw [show (μ / 2) ^ 2 = (μ / 2) ^ (2 : ℝ) by norm_cast,
    ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num

private lemma threshold_amp {μ : ℝ} (hμ : 0 < μ) :
    2 * √(3 * (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) / 3 = 2 * (μ / 2) ^ (1 / 3 : ℝ) := by
  have hsq : (3 * (μ / 2) ^ (1 / 3 : ℝ)) ^ 2 = 3 * (3 * (μ / 2) ^ (2 / 3 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((μ / 2) ^ (1 / 3 : ℝ)),
      ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num; ring
  rw [threshold_rpow_eq hμ, ← hsq, sqrt_sq (by positivity)]; ring

/-- Limit of `cubicAngle lam μ` as `λ` approaches the discriminant threshold from above
(`μ > 0`). -/
theorem tendsto_cubicAngle_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ cubicAngle lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 π) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  have hlam₀ : 0 < lam₀ := by simp only [lam₀, threshold_rpow_eq hμ]; positivity
  have hval : -(μ / 2) * (3 / lam₀) ^ (3 / 2 : ℝ) = -1 := by
    have h3 : 3 / lam₀ = (μ / 2) ^ (-2 / 3 : ℝ) := by
      simp only [lam₀, threshold_rpow_eq hμ]
      rw [show (3 : ℝ) / (3 * (μ / 2) ^ (2 / 3 : ℝ)) = ((μ / 2) ^ (2 / 3 : ℝ))⁻¹ by field_simp,
        ← Real.rpow_neg (by positivity : 0 ≤ μ / 2)]; ring_nf
    rw [h3, ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  have hcont : ContinuousAt (fun lam ↦ cubicAngle lam μ) lam₀ := by
    have heq : (fun lam ↦ cubicAngle lam μ) =
        fun lam ↦ arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) :=
      funext fun lam ↦ cubicAngle_apply lam μ
    rw [heq]
    refine continuous_arccos.continuousAt.comp (continuousAt_const.mul ?_)
    exact (continuousAt_const.div continuousAt_id hlam₀.ne').rpow_const
      (Or.inl (div_ne_zero (by norm_num) hlam₀.ne'))
  have hπ : cubicAngle lam₀ μ = π := by rw [cubicAngle_apply, hval, arccos_neg_one]
  rw [← hπ]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit of `cubicRoot1 lam μ` at the discriminant threshold (`μ > 0`). -/
theorem tendsto_cubicRoot1_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ cubicRoot1 lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 (-((μ / 2) ^ (1 / 3 : ℝ)))) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  have heq : (fun lam ↦ cubicRoot1 lam μ) =
      fun lam ↦ -(2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3) :=
    funext fun lam ↦ cubicRoot1_apply lam μ
  rw [heq]
  have h1 : Tendsto (fun lam ↦ -(2 * √(3 * lam) / 3)) (𝓝[>] lam₀)
      (𝓝 (-(2 * (μ / 2) ^ (1 / 3 : ℝ)))) := by
    rw [← threshold_amp hμ]
    have hc : Continuous fun lam : ℝ ↦ -(2 * √(3 * lam) / 3) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun lam ↦ cos (cubicAngle lam μ / 3)) (𝓝[>] lam₀) (𝓝 (1 / 2)) := by
    rw [← cos_pi_div_three]
    exact (continuous_cos.tendsto _).comp ((tendsto_cubicAngle_threshold hμ).div_const 3)
  convert h1.mul h2 using 1; ring_nf

/-- Limit of `cubicRoot2 lam μ` at the discriminant threshold (`μ > 0`). -/
theorem tendsto_cubicRoot2_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ cubicRoot2 lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 (-((μ / 2) ^ (1 / 3 : ℝ)))) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  have heq : (fun lam ↦ cubicRoot2 lam μ) =
      fun lam ↦ (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ + π) / 3) :=
    funext fun lam ↦ cubicRoot2_apply lam μ
  rw [heq]
  have h1 : Tendsto (fun lam ↦ 2 * √(3 * lam) / 3) (𝓝[>] lam₀) (𝓝 (2 * (μ / 2) ^ (1 / 3 : ℝ))) := by
    rw [← threshold_amp hμ]
    have hc : Continuous fun lam : ℝ ↦ 2 * √(3 * lam) / 3 := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcos : cos ((π + π) / 3) = -(1 / 2) := by
    rw [show (π + π) / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have h2 : Tendsto (fun lam ↦ cos ((cubicAngle lam μ + π) / 3)) (𝓝[>] lam₀) (𝓝 (-(1 / 2))) := by
    rw [← hcos]
    exact (continuous_cos.tendsto _).comp
      (((tendsto_cubicAngle_threshold hμ).add tendsto_const_nhds).div_const 3)
  convert h1.mul h2 using 1; ring_nf

/-- Limit of `cubicRoot3 lam μ` at the discriminant threshold (`μ > 0`). -/
theorem tendsto_cubicRoot3_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ cubicRoot3 lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 (2 * (μ / 2) ^ (1 / 3 : ℝ))) := by
  set lam₀ := 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ)
  have heq : (fun lam ↦ cubicRoot3 lam μ) =
      fun lam ↦ (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3) :=
    funext fun lam ↦ cubicRoot3_apply lam μ
  rw [heq]
  have h1 : Tendsto (fun lam ↦ 2 * √(3 * lam) / 3) (𝓝[>] lam₀) (𝓝 (2 * (μ / 2) ^ (1 / 3 : ℝ))) := by
    rw [← threshold_amp hμ]
    have hc : Continuous fun lam : ℝ ↦ 2 * √(3 * lam) / 3 := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun lam ↦ cos ((cubicAngle lam μ - π) / 3)) (𝓝[>] lam₀) (𝓝 1) := by
    rw [← cos_zero, show (0 : ℝ) = (π - π) / 3 by ring]
    exact (continuous_cos.tendsto _).comp
      (((tendsto_cubicAngle_threshold hμ).sub tendsto_const_nhds).div_const 3)
  convert h1.mul h2 using 1; ring_nf

/-- Limit `cubicAngle lam μ → π / 2` as `λ → +∞`. -/
theorem tendsto_cubicAngle_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicAngle lam μ) atTop (𝓝 (π / 2)) := by
  have heq : (fun lam ↦ cubicAngle lam μ) =
      fun lam ↦ arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) :=
    funext fun lam ↦ cubicAngle_apply lam μ
  rw [heq, ← arccos_zero]
  refine (continuous_arccos.tendsto 0).comp ?_
  have hrpow : Tendsto (fun lam : ℝ ↦ (3 / lam) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [← Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    exact ((continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)
  simpa using (tendsto_const_nhds (x := -(μ / 2))).mul hrpow

private lemma tendsto_amp_atTop :
    Tendsto (fun lam : ℝ ↦ 2 * √(3 * lam) / 3) atTop atTop :=
  ((tendsto_sqrt_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id)).const_mul_atTop
      (by norm_num)).atTop_div_const (by norm_num)

/-- Limit `cubicRoot1 lam μ → -∞` as `λ → +∞`. -/
theorem tendsto_cubicRoot1_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot1 lam μ) atTop atBot := by
  have heq : (fun lam ↦ cubicRoot1 lam μ) =
      fun lam ↦ -((2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3)) :=
    funext fun lam ↦ by rw [cubicRoot1_apply]; ring
  rw [heq]
  have hcos : Tendsto (fun lam ↦ cos (cubicAngle lam μ / 3)) atTop (𝓝 (cos (π / 6))) := by
    rw [show π / 6 = (π / 2) / 3 by ring]
    exact (continuous_cos.tendsto _).comp ((tendsto_cubicAngle_atTop μ).div_const 3)
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_amp_atTop.atTop_mul_pos (by rw [cos_pi_div_six]; positivity) hcos)

/-- Limit `cubicRoot3 lam μ → +∞` as `λ → +∞`. -/
theorem tendsto_cubicRoot3_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot3 lam μ) atTop atTop := by
  have heq : (fun lam ↦ cubicRoot3 lam μ) =
      fun lam ↦ (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3) :=
    funext fun lam ↦ cubicRoot3_apply lam μ
  rw [heq]
  have hcos : Tendsto (fun lam ↦ cos ((cubicAngle lam μ - π) / 3)) atTop (𝓝 (cos (-(π / 6)))) := by
    rw [show -(π / 6) = (π / 2 - π) / 3 by ring]
    exact (continuous_cos.tendsto _).comp
      (((tendsto_cubicAngle_atTop μ).sub tendsto_const_nhds).div_const 3)
  exact tendsto_amp_atTop.atTop_mul_pos (by rw [cos_neg, cos_pi_div_six]; positivity) hcos

/-- Limit `cubicRoot2 lam μ → 0` as `λ → +∞`. -/
theorem tendsto_cubicRoot2_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot2 lam μ) atTop (𝓝 0) := by
  have hev : ∀ᶠ lam in atTop,
      cubicRoot2 lam μ = μ / (cubicRoot1 lam μ * cubicRoot3 lam μ) := by
    filter_upwards [eventually_gt_atTop (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))] with lam hlam
    have h : HasThreeRealCubicRoots lam μ := hasThreeRealCubicRoots_iff.mpr hlam
    have h1 := (cubicRoot1_neg h).ne; have h3 := (cubicRoot3_pos h).ne'
    have hprod := cubicRoot_prod h
    field_simp; linarith
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have htop : Tendsto (fun lam ↦ (-cubicRoot1 lam μ) * cubicRoot3 lam μ) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀
      (tendsto_neg_atBot_atTop.comp (tendsto_cubicRoot1_atTop μ)) (tendsto_cubicRoot3_atTop μ)
  have hbot : Tendsto (fun lam ↦ cubicRoot1 lam μ * cubicRoot3 lam μ) atTop atBot := by
    have heq : (fun lam ↦ cubicRoot1 lam μ * cubicRoot3 lam μ) =
        fun lam ↦ -((-cubicRoot1 lam μ) * cubicRoot3 lam μ) := funext fun _ ↦ by ring
    rw [heq]; exact tendsto_neg_atTop_atBot.comp htop
  exact tendsto_const_nhds.div_atBot hbot

/-- Limit `cubicRoot1 lam μ / cubicRoot3 lam μ → -1` as `λ → +∞`. -/
theorem tendsto_cubicRoot1_div_cubicRoot3_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot1 lam μ / cubicRoot3 lam μ) atTop (𝓝 (-1)) := by
  have hev : ∀ᶠ lam in atTop,
      cubicRoot1 lam μ / cubicRoot3 lam μ =
        -(cos (cubicAngle lam μ / 3) / cos ((cubicAngle lam μ - π) / 3)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [cubicRoot1_apply, cubicRoot3_apply]
    have hA : 2 * √(3 * lam) / 3 ≠ 0 := (amp_pos hlam).ne'
    field_simp
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hnum : Tendsto (fun lam ↦ cos (cubicAngle lam μ / 3)) atTop (𝓝 (cos (π / 6))) := by
    rw [show π / 6 = (π / 2) / 3 by ring]
    exact (continuous_cos.tendsto _).comp ((tendsto_cubicAngle_atTop μ).div_const 3)
  have hden : Tendsto (fun lam ↦ cos ((cubicAngle lam μ - π) / 3)) atTop (𝓝 (cos (π / 6))) := by
    rw [← cos_neg, show -(π / 6) = (π / 2 - π) / 3 by ring]
    exact (continuous_cos.tendsto _).comp
      (((tendsto_cubicAngle_atTop μ).sub tendsto_const_nhds).div_const 3)
  have hne : cos (π / 6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  simpa [div_self hne] using (hnum.div hden hne).neg

/-- Limit `cubicRoot1 lam μ ^ 2 * cubicRoot2 lam μ → -μ` as `λ → +∞`. -/
theorem tendsto_cubicRoot1_sq_mul_cubicRoot2_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot1 lam μ ^ 2 * cubicRoot2 lam μ) atTop (𝓝 (-μ)) := by
  have hev : ∀ᶠ lam in atTop,
      cubicRoot1 lam μ ^ 2 * cubicRoot2 lam μ = (cubicRoot1 lam μ / cubicRoot3 lam μ) * μ := by
    filter_upwards [eventually_gt_atTop (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))] with lam hlam
    have h : HasThreeRealCubicRoots lam μ := hasThreeRealCubicRoots_iff.mpr hlam
    have h3 : cubicRoot3 lam μ ≠ 0 := (cubicRoot3_pos h).ne'
    field_simp; linear_combination cubicRoot1 lam μ * cubicRoot_prod h
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa using (tendsto_cubicRoot1_div_cubicRoot3_atTop μ).mul_const μ

/-- For `μ > 0`, the dimensionless root ratio `x₂ / x₁` lies in `(0, 1)`. -/
theorem cubicRoot2_div_cubicRoot1_mem_Ioo {lam μ : ℝ}
    (hμ : 0 < μ) (h : HasThreeRealCubicRoots lam μ) :
    cubicRoot2 lam μ / cubicRoot1 lam μ ∈ Ioo 0 1 := by
  have h1 := cubicRoot1_neg h; have h2 := cubicRoot2_neg_of_mu_pos h hμ
  exact ⟨div_pos_of_neg_of_neg h2 h1, (div_lt_one_of_neg h1).mpr (cubicRoot1_lt_cubicRoot2 h)⟩

private lemma ratio_cube_identity {lam μ : ℝ}
    (hμ : 0 < μ) (h : HasThreeRealCubicRoots lam μ) :
    let r := cubicRoot2 lam μ / cubicRoot1 lam μ
    lam ^ 3 / μ ^ 2 = (1 + r + r ^ 2) ^ 3 / (r * (1 + r)) ^ 2 := by
  intro r
  have h1 : cubicRoot1 lam μ ≠ 0 := (cubicRoot1_neg h).ne
  have hr : r ∈ Ioo 0 1 := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h
  have hx2 : cubicRoot2 lam μ = r * cubicRoot1 lam μ := (div_mul_cancel₀ _ h1).symm
  have hx3 : cubicRoot3 lam μ = -(1 + r) * cubicRoot1 lam μ := by
    linarith [cubicRoot_sum (lam := lam) (μ := μ)]
  have hlam : lam = (1 + r + r ^ 2) * cubicRoot1 lam μ ^ 2 := by
    have hmul := cubicRoot_sum_mul h; rw [hx2, hx3] at hmul; linarith
  have hmu : μ = -(r * (1 + r)) * cubicRoot1 lam μ ^ 3 := by
    have hprod := cubicRoot_prod h; rw [hx2, hx3] at hprod; linarith
  have hden : r * (1 + r) ≠ 0 := mul_ne_zero hr.1.ne' (by linarith [hr.1])
  calc lam ^ 3 / μ ^ 2
      = ((1 + r + r ^ 2) * cubicRoot1 lam μ ^ 2) ^ 3 /
          (-(r * (1 + r)) * cubicRoot1 lam μ ^ 3) ^ 2 := by rw [← hlam, ← hmu]
    _ = (1 + r + r ^ 2) ^ 3 / (r * (1 + r)) ^ 2 := by field_simp

/-- For fixed `μ > 0`, the root ratio `λ ↦ x₂(λ, μ) / x₁(λ, μ)` is strictly decreasing on
`{lam | HasThreeRealCubicRoots lam μ}`. -/
theorem strictAntiOn_cubicRoot2_div_cubicRoot1 {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (fun lam ↦ cubicRoot2 lam μ / cubicRoot1 lam μ)
      {lam | HasThreeRealCubicRoots lam μ} := by
  intro lam₁ h₁ lam₂ h₂ hlt
  set r₁ := cubicRoot2 lam₁ μ / cubicRoot1 lam₁ μ
  set r₂ := cubicRoot2 lam₂ μ / cubicRoot1 lam₂ μ
  have hr₁ := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h₁
  have hr₂ := cubicRoot2_div_cubicRoot1_mem_Ioo hμ h₂
  have hpow : lam₁ ^ 3 / μ ^ 2 < lam₂ ^ 3 / μ ^ 2 :=
    div_lt_div_of_pos_right
      (pow_lt_pow_left₀ hlt (hasThreeRealCubicRoots_iff_disc.mp h₁).1.le (by norm_num))
      (sq_pos_of_pos hμ)
  rw [ratio_cube_identity hμ h₁, ratio_cube_identity hμ h₂] at hpow
  set u₁ := r₁ * (1 + r₁); set u₂ := r₂ * (1 + r₂)
  have hu₁ : u₁ ∈ Ioo 0 2 := ⟨mul_pos hr₁.1 (by linarith [hr₁.1]), by nlinarith [hr₁.1, hr₁.2]⟩
  have hu₂ : u₂ ∈ Ioo 0 2 := ⟨mul_pos hr₂.1 (by linarith [hr₂.1]), by nlinarith [hr₂.1, hr₂.2]⟩
  have hmul : (1 + u₁) ^ 3 * u₂ ^ 2 < (1 + u₂) ^ 3 * u₁ ^ 2 :=
    (div_lt_div_iff₀ (sq_pos_of_pos hu₁.1) (sq_pos_of_pos hu₂.1)).mp
      (by convert hpow using 2 <;> ring)
  have hu_lt : u₂ < u₁ := by
    by_contra hge; push Not at hge
    have hdiff : (1 + u₁) ^ 3 * u₂ ^ 2 - (1 + u₂) ^ 3 * u₁ ^ 2 =
        (u₂ - u₁) * (u₁ + u₂ + 3 * u₁ * u₂ - u₁ ^ 2 * u₂ ^ 2) := by ring
    set t := √(u₁ * u₂)
    have ht_pos : 0 < t := sqrt_pos.mpr (mul_pos hu₁.1 hu₂.1)
    have ht_sq : t ^ 2 = u₁ * u₂ := sq_sqrt (mul_pos hu₁.1 hu₂.1).le
    have ht_lt : t < 2 := by
      have : t ^ 2 < 2 ^ 2 := by rw [ht_sq]; nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
      nlinarith
    have hamgm : 2 * t ≤ u₁ + u₂ := by
      have hmul_rt : √u₁ * √u₂ = t := by rw [← sqrt_mul hu₁.1.le]
      nlinarith [sq_nonneg (√u₁ - √u₂), sq_sqrt hu₁.1.le, sq_sqrt hu₂.1.le]
    have hpos : 0 < u₁ + u₂ + 3 * u₁ * u₂ - u₁ ^ 2 * u₂ ^ 2 := by
      have hfac : 2 * t + 3 * t ^ 2 - t ^ 4 = t * (2 - t) * (1 + 2 * t + t ^ 2) := by ring
      have : 0 < t * (2 - t) * (1 + 2 * t + t ^ 2) := by
        have : 0 < 2 - t := by linarith
        have : 0 < 1 + 2 * t + t ^ 2 := by positivity
        positivity
      nlinarith [ht_sq]
    nlinarith
  by_contra hle; push Not at hle
  have : u₁ ≤ u₂ := by simp only [u₁, u₂]; nlinarith [hr₁.1, hr₂.1]
  linarith

/-- Limit of the root ratio `x₂ / x₁ → 1` at the discriminant threshold (`μ > 0`). -/
theorem tendsto_cubicRoot2_div_cubicRoot1_threshold {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam ↦ cubicRoot2 lam μ / cubicRoot1 lam μ)
      (𝓝[>] (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ))) (𝓝 1) := by
  have hne : -((μ / 2) ^ (1 / 3 : ℝ)) ≠ 0 := by
    have : 0 < (μ / 2) ^ (1 / 3 : ℝ) := by positivity
    linarith
  have hdiv := (tendsto_cubicRoot2_threshold hμ).div (tendsto_cubicRoot1_threshold hμ) hne
  rwa [div_self hne] at hdiv

/-- Limit of the root ratio `x₂ / x₁ → 0` as `λ → +∞`. -/
theorem tendsto_cubicRoot2_div_cubicRoot1_atTop (μ : ℝ) :
    Tendsto (fun lam ↦ cubicRoot2 lam μ / cubicRoot1 lam μ) atTop (𝓝 0) :=
  (tendsto_cubicRoot2_atTop μ).div_atBot (tendsto_cubicRoot1_atTop μ)

/-! ### 2. Jacobi `sn²` soliton curvature profile -/

/-- Positivity of the elliptic modulus `k = √((x₂ - x₁) / (x₃ - x₁))` when `x₁ < x₂ < x₃`. -/
theorem solitonModulus_pos {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    0 < √((x₂ - x₁) / (x₃ - x₁)) :=
  sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Strict upper bound `k² < 1` for the elliptic modulus `k = √((x₂ - x₁) / (x₃ - x₁))`. -/
theorem solitonModulus_sq_lt_one {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    √((x₂ - x₁) / (x₃ - x₁)) ^ 2 < 1 := by
  rw [sq_sqrt (div_nonneg (by linarith) (by linarith)), div_lt_one (by linarith)]; linarith

/-- Positivity of the frequency scale `α = √(x₃ - x₁) / 2` when `x₁ < x₂ < x₃`. -/
theorem solitonFreq_pos {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    0 < √(x₃ - x₁) / 2 := by
  have : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith); linarith

/-- Positivity of the fundamental soliton period `T = (4 / √(x₃ - x₁)) K(k)`. -/
theorem solitonPeriod_pos {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    0 < solitonPeriod x₁ x₂ x₃ := by
  rw [solitonPeriod_apply]
  have hsq : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hK := legendreK_pos (solitonModulus_sq_lt_one h12 h23)
  positivity

/-- First derivative of the Jacobi `sn²` soliton curvature `f(s)`. -/
theorem hasDerivAt_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (s : ℝ) :
    HasDerivAt (jacobiSolitonCurvature x₁ x₂ x₃)
      ((x₂ - x₁) * √(x₃ - x₁) *
        jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) *
        jacobiCn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) *
        jacobiDn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s)) s := by
  have heq : jacobiSolitonCurvature x₁ x₂ x₃ = fun t ↦
      x₁ + (x₂ - x₁) * jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * t) ^ 2 :=
    funext fun t ↦ jacobiSolitonCurvature_apply x₁ x₂ x₃ t
  rw [heq]
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hlin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hsn : HasDerivAt (fun t ↦ jacobiSn k (α * t))
      (jacobiCn k (α * s) * jacobiDn k (α * s) * α) s :=
    (hasDerivAt_jacobiSn (solitonModulus_sq_lt_one h12 h23) (α * s)).comp s hlin
  have hderiv : HasDerivAt (fun t ↦ x₁ + (x₂ - x₁) * jacobiSn k (α * t) ^ 2) _ s :=
    ((hsn.pow 2).const_mul (x₂ - x₁)).const_add x₁
  convert hderiv using 1
  simp only [α]; ring

/-- Second derivative of the Jacobi `sn²` soliton curvature: `f''(s) = (3/2) f(s)² - λ / 2`. -/
theorem hasDerivAt_deriv_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (s : ℝ) :
    HasDerivAt (deriv (jacobiSolitonCurvature x₁ x₂ x₃))
      ((3 / 2 : ℝ) * jacobiSolitonCurvature x₁ x₂ x₃ s ^ 2 -
        (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) / 2) s := by
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk := solitonModulus_sq_lt_one h12 h23
  have hk_sq : k ^ 2 = (x₂ - x₁) / (x₃ - x₁) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hder : deriv (jacobiSolitonCurvature x₁ x₂ x₃) = fun t ↦
      (x₂ - x₁) * √(x₃ - x₁) * (jacobiSn k (α * t) * jacobiCn k (α * t) * jacobiDn k (α * t)) :=
    funext fun t ↦ by rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 t).deriv]; ring
  rw [hder]
  have hlin : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
  have hsn : HasDerivAt (fun t ↦ jacobiSn k (α * t))
      (jacobiCn k (α * s) * jacobiDn k (α * s) * α) s :=
    (hasDerivAt_jacobiSn hk (α * s)).comp s hlin
  have hcn : HasDerivAt (fun t ↦ jacobiCn k (α * t))
      (-jacobiSn k (α * s) * jacobiDn k (α * s) * α) s :=
    (hasDerivAt_jacobiCn hk (α * s)).comp s hlin
  have hdn : HasDerivAt (fun t ↦ jacobiDn k (α * t))
      (-k ^ 2 * jacobiSn k (α * s) * jacobiCn k (α * s) * α) s :=
    (hasDerivAt_jacobiDn hk (α * s)).comp s hlin
  have hprod : HasDerivAt
      (fun t ↦ (x₂ - x₁) * √(x₃ - x₁) *
        (jacobiSn k (α * t) * jacobiCn k (α * t) * jacobiDn k (α * t))) _ s :=
    ((hsn.mul hcn).mul hdn).const_mul ((x₂ - x₁) * √(x₃ - x₁))
  convert hprod using 1
  rw [jacobiSolitonCurvature_apply]
  set S := jacobiSn k (α * s); set C := jacobiCn k (α * s); set D := jacobiDn k (α * s)
  have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith [jacobiSn_sq_add_jacobiCn_sq k (α * s)]
  have hD2 : D ^ 2 = 1 - k ^ 2 * S ^ 2 := jacobiDn_sq hk.le (α * s)
  have hrt : √(x₃ - x₁) ^ 2 = x₃ - x₁ := sq_sqrt (by linarith)
  have h31 : x₃ - x₁ ≠ 0 := by linarith
  have hx3 : x₃ = -(x₁ + x₂) := by linarith
  calc (3 / 2 : ℝ) * (x₁ + (x₂ - x₁) * S ^ 2) ^ 2 - (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) / 2
      = (x₂ - x₁) * (x₃ - x₁) / 2 *
          ((1 - S ^ 2) * (1 - ((x₂ - x₁) / (x₃ - x₁)) * S ^ 2) -
            S ^ 2 * (1 - ((x₂ - x₁) / (x₃ - x₁)) * S ^ 2) -
            ((x₂ - x₁) / (x₃ - x₁)) * S ^ 2 * (1 - S ^ 2)) := by
        field_simp [h31]; rw [hx3]; ring
    _ = (x₂ - x₁) * √(x₃ - x₁) ^ 2 / 2 *
          (C ^ 2 * D ^ 2 - S ^ 2 * D ^ 2 - k ^ 2 * S ^ 2 * C ^ 2) := by
        rw [hrt, ← hk_sq, ← hC2, ← hD2]
    _ = (x₂ - x₁) * √(x₃ - x₁) *
          ((C * D * α * C + S * (-S * D * α)) * D + S * C * (-k ^ 2 * S * C * α)) := by
        simp only [α]; ring

/-- Smoothness (`C^∞`) of `jacobiSolitonCurvature x₁ x₂ x₃`, bootstrapped from the second-order
soliton ODE. -/
theorem contDiff_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ContDiff ℝ (⊤ : ℕ∞) (jacobiSolitonCurvature x₁ x₂ x₃) := by
  set f := jacobiSolitonCurvature x₁ x₂ x₃
  set lam := -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
  have hf_diff : Differentiable ℝ f :=
    fun s ↦ (hasDerivAt_jacobiSolitonCurvature h12 h23 s).differentiableAt
  have hf'_diff : Differentiable ℝ (deriv f) :=
    fun s ↦ (hasDerivAt_deriv_jacobiSolitonCurvature hsum h12 h23 s).differentiableAt
  have hf''_eq : deriv (deriv f) = fun s ↦ (3 / 2 : ℝ) * f s ^ 2 - lam / 2 :=
    funext fun s ↦ (hasDerivAt_deriv_jacobiSolitonCurvature hsum h12 h23 s).deriv
  have hnat : ∀ n : ℕ, ContDiff ℝ (n : ℕ∞) f := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact contDiff_zero.mpr hf_diff.continuous
      | 1 =>
        rw [show (((1 : ℕ) : ℕ∞) : WithTop ℕ∞) = 0 + 1 by norm_cast, contDiff_succ_iff_deriv]
        exact ⟨hf_diff, by simp, contDiff_zero.mpr hf'_diff.continuous⟩
      | k + 2 =>
        rw [show (((k + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 by
            norm_cast, contDiff_succ_iff_deriv]
        refine ⟨hf_diff, by simp, ?_⟩
        rw [show (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((k : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 by
            norm_cast, contDiff_succ_iff_deriv]
        refine ⟨hf'_diff, by simp, ?_⟩
        rw [hf''_eq]
        exact (contDiff_const.mul ((ih k (by omega)).pow 2)).sub contDiff_const
  exact contDiff_infty.mpr hnat

/-- The Jacobi `sn²` profile satisfies both the second-order and first-order stationary KdV
soliton ODEs (Remark 4.2). -/
theorem satisfiesSolitonCurvatureODE_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    SatisfiesSolitonCurvatureODE (jacobiSolitonCurvature x₁ x₂ x₃)
      (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) (x₁ * x₂ * x₃) := by
  rw [satisfiesSolitonCurvatureODE_iff]
  refine ⟨(contDiff_jacobiSolitonCurvature hsum h12 h23).of_le (by simp),
    fun s ↦ by rw [(hasDerivAt_deriv_jacobiSolitonCurvature hsum h12 h23 s).deriv]; ring, ?_⟩
  intro s
  rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 s).deriv, jacobiSolitonCurvature_apply]
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  set S := jacobiSn k (α * s); set C := jacobiCn k (α * s); set D := jacobiDn k (α * s)
  have hk := solitonModulus_sq_lt_one h12 h23
  have hk_sq : k ^ 2 = (x₂ - x₁) / (x₃ - x₁) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith [jacobiSn_sq_add_jacobiCn_sq k (α * s)]
  have hD2 : D ^ 2 = 1 - k ^ 2 * S ^ 2 := jacobiDn_sq hk.le (α * s)
  have hrt : √(x₃ - x₁) ^ 2 = x₃ - x₁ := sq_sqrt (by linarith)
  have h31 : x₃ - x₁ ≠ 0 := by linarith
  have hx3 : x₃ = -(x₁ + x₂) := by linarith
  calc ((x₂ - x₁) * √(x₃ - x₁) * S * C * D) ^ 2 - (x₁ + (x₂ - x₁) * S ^ 2) ^ 3 +
        -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (x₁ + (x₂ - x₁) * S ^ 2) + x₁ * x₂ * x₃
      = (x₂ - x₁) ^ 2 * √(x₃ - x₁) ^ 2 * S ^ 2 * C ^ 2 * D ^ 2 - (x₁ + (x₂ - x₁) * S ^ 2) ^ 3 +
          -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (x₁ + (x₂ - x₁) * S ^ 2) + x₁ * x₂ * x₃ := by ring
    _ = (x₂ - x₁) ^ 2 * (x₃ - x₁) * S ^ 2 * (1 - S ^ 2) * (1 - (x₂ - x₁) / (x₃ - x₁) * S ^ 2) -
          (x₁ + (x₂ - x₁) * S ^ 2) ^ 3 +
          -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (x₁ + (x₂ - x₁) * S ^ 2) + x₁ * x₂ * x₃ := by
        rw [hrt, hC2, hD2, hk_sq]
    _ = 0 := by field_simp [h31]; rw [hx3]; ring

/-- Differential identity `2 f f'' - (f')² - 2 f³ = x₁ x₂ x₃` used in Section 4.4. -/
theorem jacobiSolitonCurvature_ode_identity {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (s : ℝ) :
    2 * jacobiSolitonCurvature x₁ x₂ x₃ s * deriv (deriv (jacobiSolitonCurvature x₁ x₂ x₃)) s -
      deriv (jacobiSolitonCurvature x₁ x₂ x₃) s ^ 2 -
      2 * jacobiSolitonCurvature x₁ x₂ x₃ s ^ 3 = x₁ * x₂ * x₃ := by
  rcases satisfiesSolitonCurvatureODE_iff.mp
    (satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23) with ⟨_, h2, h1⟩
  linear_combination 2 * jacobiSolitonCurvature x₁ x₂ x₃ s * h2 s - h1 s

/-- Initial value `f(0) = x₁`. -/
theorem jacobiSolitonCurvature_zero (x₁ x₂ x₃ : ℝ) :
    jacobiSolitonCurvature x₁ x₂ x₃ 0 = x₁ := by
  rw [jacobiSolitonCurvature_apply, mul_zero, jacobiSn_zero]; ring

/-- Initial derivative `f'(0) = 0`. -/
theorem deriv_jacobiSolitonCurvature_zero {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    deriv (jacobiSolitonCurvature x₁ x₂ x₃) 0 = 0 := by
  rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 0).deriv, mul_zero, jacobiSn_zero]; ring

/-- Half-period value `f(T / 2) = x₂`. -/
theorem jacobiSolitonCurvature_half_period {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    jacobiSolitonCurvature x₁ x₂ x₃ (solitonPeriod x₁ x₂ x₃ / 2) = x₂ := by
  rw [jacobiSolitonCurvature_apply, solitonPeriod_apply]
  have hrt : √(x₃ - x₁) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  rw [show √(x₃ - x₁) / 2 * (4 / √(x₃ - x₁) * legendreK (√((x₂ - x₁) / (x₃ - x₁))) / 2) =
      legendreK (√((x₂ - x₁) / (x₃ - x₁))) by field_simp [hrt]; ring,
    jacobiSn_legendreK (solitonModulus_sq_lt_one h12 h23)]
  ring

/-- Half-period derivative `f'(T / 2) = 0`. -/
theorem deriv_jacobiSolitonCurvature_half_period {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    deriv (jacobiSolitonCurvature x₁ x₂ x₃) (solitonPeriod x₁ x₂ x₃ / 2) = 0 := by
  rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 _).deriv, solitonPeriod_apply]
  have hrt : √(x₃ - x₁) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  rw [show √(x₃ - x₁) / 2 * (4 / √(x₃ - x₁) * legendreK (√((x₂ - x₁) / (x₃ - x₁))) / 2) =
      legendreK (√((x₂ - x₁) / (x₃ - x₁))) by field_simp [hrt]; ring,
    jacobiCn_legendreK (solitonModulus_sq_lt_one h12 h23)]
  ring

/-- Even symmetry `f(-s) = f(s)` of the Jacobi `sn²` soliton curvature. -/
theorem jacobiSolitonCurvature_neg (x₁ x₂ x₃ s : ℝ) :
    jacobiSolitonCurvature x₁ x₂ x₃ (-s) = jacobiSolitonCurvature x₁ x₂ x₃ s := by
  rw [jacobiSolitonCurvature_apply, jacobiSolitonCurvature_apply, mul_neg, jacobiSn_neg, neg_sq]

/-- Range inclusion `f(s) ∈ [x₁, x₂]` for all `s ∈ ℝ`. -/
theorem jacobiSolitonCurvature_mem_Icc {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (s : ℝ) :
    jacobiSolitonCurvature x₁ x₂ x₃ s ∈ Icc x₁ x₂ := by
  rw [jacobiSolitonCurvature_apply]
  have hsn : jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) ^ 2 ≤ 1 := by
    have := jacobiSn_sq_add_jacobiCn_sq (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s)
    nlinarith [sq_nonneg (jacobiCn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s))]
  constructor <;> nlinarith [sq_nonneg (jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s))]

/-- Strict monotonicity of `jacobiSolitonCurvature x₁ x₂ x₃` on `[0, T / 2]`. -/
theorem strictMonoOn_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    StrictMonoOn (jacobiSolitonCurvature x₁ x₂ x₃) (Icc 0 (solitonPeriod x₁ x₂ x₃ / 2)) := by
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk := solitonModulus_sq_lt_one h12 h23
  have hrt : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hdiff : Differentiable ℝ (jacobiSolitonCurvature x₁ x₂ x₃) :=
    fun s ↦ (hasDerivAt_jacobiSolitonCurvature h12 h23 s).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff.continuous.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 s).deriv]
  have hαT : α * (solitonPeriod x₁ x₂ x₃ / 2) = legendreK k := by
    rw [solitonPeriod_apply]; simp only [α, k]; field_simp [hrt.ne']; ring
  have ham0 : 0 < jacobiAm k (α * s) := by
    rw [← jacobiAm_zero k]; exact strictMono_jacobiAm k (mul_pos (solitonFreq_pos h12 h23) hs.1)
  have hamK : jacobiAm k (α * s) < π / 2 := by
    rw [← jacobiAm_legendreK hk]
    exact strictMono_jacobiAm k (hαT ▸ mul_lt_mul_of_pos_left hs.2 (solitonFreq_pos h12 h23))
  have hsn : 0 < jacobiSn k (α * s) := by
    rw [jacobiSn_def]; exact sin_pos_of_pos_of_lt_pi ham0 (by linarith [pi_pos])
  have hcn : 0 < jacobiCn k (α * s) := by
    rw [jacobiCn_def]; exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hamK⟩
  have hdn := jacobiDn_pos hk (α * s)
  have hdx : 0 < x₂ - x₁ := by linarith
  positivity

/-- Strict antitonicity of `jacobiSolitonCurvature x₁ x₂ x₃` on `[T / 2, T]`. -/
theorem strictAntiOn_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    StrictAntiOn (jacobiSolitonCurvature x₁ x₂ x₃)
      (Icc (solitonPeriod x₁ x₂ x₃ / 2) (solitonPeriod x₁ x₂ x₃)) := by
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk := solitonModulus_sq_lt_one h12 h23
  have hrt : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hdiff : Differentiable ℝ (jacobiSolitonCurvature x₁ x₂ x₃) :=
    fun s ↦ (hasDerivAt_jacobiSolitonCurvature h12 h23 s).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff.continuous.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 s).deriv]
  have hαT2 : α * (solitonPeriod x₁ x₂ x₃ / 2) = legendreK k := by
    rw [solitonPeriod_apply]; simp only [α, k]; field_simp [hrt.ne']; ring
  have hαT : α * solitonPeriod x₁ x₂ x₃ = 2 * legendreK k := by linarith
  have ham1 : π / 2 < jacobiAm k (α * s) := by
    rw [← jacobiAm_legendreK hk]
    exact strictMono_jacobiAm k (hαT2 ▸ mul_lt_mul_of_pos_left hs.1 (solitonFreq_pos h12 h23))
  have ham2 : jacobiAm k (α * s) < π := by
    have h2K : jacobiAm k (2 * legendreK k) = π := by
      simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk 0
    rw [← h2K]
    exact strictMono_jacobiAm k (hαT ▸ mul_lt_mul_of_pos_left hs.2 (solitonFreq_pos h12 h23))
  have hsn : 0 < jacobiSn k (α * s) := by
    rw [jacobiSn_def]; exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) ham2
  have hcn : jacobiCn k (α * s) < 0 := by
    rw [jacobiCn_def]; exact cos_neg_of_pi_div_two_lt_of_lt ham1 (by linarith [pi_pos])
  have hdn := jacobiDn_pos hk (α * s)
  have hpos : 0 < (x₂ - x₁) * √(x₃ - x₁) * jacobiSn k (α * s) * jacobiDn k (α * s) := by
    have : 0 < x₂ - x₁ := by linarith
    positivity
  nlinarith

/-- Characterization of minima: `f(s) = x₁ ↔ ∃ n : ℤ, s = n * T`. -/
theorem jacobiSolitonCurvature_eq_x1_iff {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) {s : ℝ} :
    jacobiSolitonCurvature x₁ x₂ x₃ s = x₁ ↔ ∃ n : ℤ, s = n * solitonPeriod x₁ x₂ x₃ := by
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk := solitonModulus_sq_lt_one h12 h23
  have hrt : √(x₃ - x₁) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  rw [jacobiSolitonCurvature_apply]
  have hstep1 : x₁ + (x₂ - x₁) * jacobiSn k (α * s) ^ 2 = x₁ ↔ sin (jacobiAm k (α * s)) = 0 := by
    rw [← jacobiSn_def]
    constructor
    · intro h; exact sq_eq_zero_iff.mp (by nlinarith)
    · intro h; rw [h]; ring
  rw [hstep1, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have hF := (jacobiAm_eq_iff hk).mp hn.symm
    rw [legendreF_int_mul_pi hk n] at hF
    rw [solitonPeriod_apply]; simp only [α] at hF ⊢; field_simp [hrt] at hF ⊢; linarith
  · rintro ⟨n, rfl⟩; refine ⟨n, Eq.symm ?_⟩
    rw [jacobiAm_eq_iff hk, legendreF_int_mul_pi hk n, solitonPeriod_apply]
    simp only [α]; field_simp [hrt]; ring

/-- Characterization of maxima: `f(s) = x₂ ↔ ∃ n : ℤ, s = T / 2 + n * T`. -/
theorem jacobiSolitonCurvature_eq_x2_iff {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) {s : ℝ} :
    jacobiSolitonCurvature x₁ x₂ x₃ s = x₂ ↔
      ∃ n : ℤ, s = solitonPeriod x₁ x₂ x₃ / 2 + n * solitonPeriod x₁ x₂ x₃ := by
  set k := √((x₂ - x₁) / (x₃ - x₁)); set α := √(x₃ - x₁) / 2
  have hk := solitonModulus_sq_lt_one h12 h23
  have hrt : √(x₃ - x₁) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  rw [jacobiSolitonCurvature_apply]
  have hstep1 : x₁ + (x₂ - x₁) * jacobiSn k (α * s) ^ 2 = x₂ ↔ cos (jacobiAm k (α * s)) = 0 := by
    have htrig := sin_sq_add_cos_sq (jacobiAm k (α * s))
    rw [jacobiSn_def]
    constructor
    · intro h; exact sq_eq_zero_iff.mp (by nlinarith)
    · intro h; have : sin (jacobiAm k (α * s)) ^ 2 = 1 := by rw [h] at htrig; linarith
      rw [this]; ring
  rw [hstep1, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have hF : legendreF (π / 2 + n * π) k = α * s := by
      rw [← jacobiAm_eq_iff hk]; linarith
    rw [legendreF_add_int_mul_pi hk (π / 2) n, ← legendreK_def] at hF
    rw [solitonPeriod_apply]; simp only [α] at hF ⊢; field_simp [hrt] at hF ⊢; linarith
  · rintro ⟨n, rfl⟩; refine ⟨n, ?_⟩
    have hF : legendreF (π / 2 + n * π) k =
        α * (solitonPeriod x₁ x₂ x₃ / 2 + n * solitonPeriod x₁ x₂ x₃) := by
      rw [legendreF_add_int_mul_pi hk (π / 2) n, ← legendreK_def, solitonPeriod_apply]
      simp only [α]; field_simp [hrt]; ring
    linarith [(jacobiAm_eq_iff hk).mpr hF]

/-- Periodicity of `jacobiSolitonCurvature x₁ x₂ x₃` with period `T = solitonPeriod x₁ x₂ x₃`. -/
theorem periodic_jacobiSolitonCurvature {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    Function.Periodic (jacobiSolitonCurvature x₁ x₂ x₃) (solitonPeriod x₁ x₂ x₃) := by
  intro s
  rw [jacobiSolitonCurvature_apply, jacobiSolitonCurvature_apply, solitonPeriod_apply]
  have hrt : √(x₃ - x₁) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  set k := √((x₂ - x₁) / (x₃ - x₁))
  rw [show √(x₃ - x₁) / 2 * (s + 4 / √(x₃ - x₁) * legendreK k) =
      √(x₃ - x₁) / 2 * s + 2 * legendreK k by field_simp [hrt]; ring,
    jacobiSn_antiperiodic (solitonModulus_sq_lt_one h12 h23), neg_sq]

/-- `solitonPeriod x₁ x₂ x₃` is the least positive period of `jacobiSolitonCurvature x₁ x₂ x₃`. -/
theorem isLeast_jacobiSolitonCurvature_period {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    IsLeast {p | 0 < p ∧ Function.Periodic (jacobiSolitonCurvature x₁ x₂ x₃) p}
      (solitonPeriod x₁ x₂ x₃) := by
  refine ⟨⟨solitonPeriod_pos h12 h23, periodic_jacobiSolitonCurvature h12 h23⟩, ?_⟩
  rintro p ⟨hp, hper⟩
  have hf0 : jacobiSolitonCurvature x₁ x₂ x₃ p = x₁ := by
    simpa [jacobiSolitonCurvature_zero] using hper 0
  rcases (jacobiSolitonCurvature_eq_x1_iff h12 h23).mp hf0 with ⟨n, rfl⟩
  have hT := solitonPeriod_pos h12 h23
  have hn_int : (1 : ℤ) ≤ n := by
    exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast (by nlinarith : (0 : ℝ) < n))
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_int
  nlinarith

/-- Integral representation `T = 2 ∫_{x₁}^{x₂} (x³ - λ x - μ)^{-1/2} dx` of the soliton period. -/
theorem solitonPeriod_eq_integral {x₁ x₂ x₃ : ℝ}
    (hsum : x₁ + x₂ + x₃ = 0) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    solitonPeriod x₁ x₂ x₃ =
      2 * ∫ x in x₁..x₂,
        1 / √(x ^ 3 - (-(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) * x - x₁ * x₂ * x₃) := by
  set lam := -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁); set μ := x₁ * x₂ * x₃
  set k := √((x₂ - x₁) / (x₃ - x₁))
  have hk_sq : k ^ 2 = (x₂ - x₁) / (x₃ - x₁) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hrt : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  set g : ℝ → ℝ := fun θ ↦ x₁ + (x₂ - x₁) * sin θ ^ 2
  have hg_img : g '' Ioo 0 (π / 2) = Ioo x₁ x₂ := by
    ext x
    constructor
    · rintro ⟨θ, ⟨hθ0, hθpi⟩, rfl⟩
      have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
      have hs1 : sin θ < 1 := by
        rw [← sin_pi_div_two]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (le_refl _) hθpi
      have hsq0 : 0 < sin θ ^ 2 := sq_pos_of_pos hs0
      have hsq1 : sin θ ^ 2 < 1 := by nlinarith
      exact ⟨by simp [g]; nlinarith, by simp [g]; nlinarith⟩
    · rintro ⟨hx1, hx2⟩
      set t := √((x - x₁) / (x₂ - x₁))
      have ht_sq : t ^ 2 = (x - x₁) / (x₂ - x₁) := sq_sqrt (div_nonneg (by linarith) (by linarith))
      have ht0 : 0 < t := sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      have ht1 : t < 1 := by
        have : t ^ 2 < 1 := by rw [ht_sq, div_lt_one (by linarith)]; linarith
        nlinarith
      refine ⟨arcsin t, ⟨arcsin_pos.mpr ht0, arcsin_lt_pi_div_two.mpr ht1⟩, ?_⟩
      simp only [g, sin_arcsin (by linarith : -1 ≤ t) ht1.le]
      rw [ht_sq]; field_simp [show x₂ - x₁ ≠ 0 by linarith]; ring
  have hg_inj : InjOn g (Ioo 0 (π / 2)) := by
    intro a ha b hb hab
    have hsin : sin a ^ 2 = sin b ^ 2 := by simp only [g] at hab; nlinarith
    have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, pi_pos])
    have hseq : sin a = sin b := by nlinarith
    exact strictMonoOn_sin.injOn ⟨by linarith [ha.1, pi_pos], ha.2.le⟩
      ⟨by linarith [hb.1, pi_pos], hb.2.le⟩ hseq
  have hg_deriv : ∀ θ ∈ Ioo 0 (π / 2),
      HasDerivWithinAt g (2 * (x₂ - x₁) * sin θ * cos θ) (Ioo 0 (π / 2)) θ := fun θ _ ↦ by
    convert ((((hasDerivAt_sin θ).pow 2).const_mul (x₂ - x₁)).const_add x₁).hasDerivWithinAt using 1
    ring
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj
    (fun x ↦ 1 / √(x ^ 3 - lam * x - μ))
  rw [hg_img] at hcov
  have hcongr : ∫ θ in Ioo 0 (π / 2),
      |2 * (x₂ - x₁) * sin θ * cos θ| • (1 / √(g θ ^ 3 - lam * g θ - μ)) =
      ∫ θ in Ioo 0 (π / 2), (2 / √(x₃ - x₁)) * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hdx : 0 < x₂ - x₁ := by linarith
    have h31 : 0 < x₃ - x₁ := by linarith
    have habs : |2 * (x₂ - x₁) * sin θ * cos θ| = 2 * (x₂ - x₁) * sin θ * cos θ :=
      abs_of_pos (by positivity)
    have hpoly : g θ ^ 3 - lam * g θ - μ =
        ((x₂ - x₁) * sin θ * cos θ) ^ 2 * ((x₃ - x₁) * (1 - k ^ 2 * sin θ ^ 2)) := by
      have hfac : g θ ^ 3 - lam * g θ - μ = (g θ - x₁) * (x₂ - g θ) * (x₃ - g θ) := by
        simp only [lam, μ]; linear_combination g θ ^ 2 * hsum
      rw [hfac]; simp only [g]
      have hcos2 : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
      rw [hk_sq]; field_simp [h31.ne']
      linear_combination (x₂ - x₁) ^ 2 * sin θ ^ 2 * (x₃ - x₁ - (x₂ - x₁) * sin θ ^ 2) * hcos2
    have hrad : √(g θ ^ 3 - lam * g θ - μ) =
        (x₂ - x₁) * sin θ * cos θ * (√(x₃ - x₁) * √(1 - k ^ 2 * sin θ ^ 2)) := by
      rw [hpoly, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), sqrt_mul h31.le]
    have h1k : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
      nlinarith [solitonModulus_sq_lt_one h12 h23, sin_sq_le_one θ, sq_nonneg (sin θ), sq_nonneg k]
    rw [smul_eq_mul, habs, hrad, legendreF_integrand_eq_inv_sqrt]
    have hsc : (x₂ - x₁) * sin θ * cos θ ≠ 0 := by positivity
    have hsq1k : √(1 - k ^ 2 * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr h1k).ne'
    field_simp [hsc, hrt.ne', hsq1k]
  rw [intervalIntegral.integral_of_le h12.le, integral_Ioc_eq_integral_Ioo, hcov, hcongr,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    ← legendreF_def, ← legendreK_def, solitonPeriod_apply]
  ring

/-! ### 3. Remark 4.1: Classification of nontrivial periodic solutions of the soliton ODE -/

private lemma solitonCurvatureODE_unique {f₁ f₂ : ℝ → ℝ} {lam R t₀ : ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hode₁ : ∀ s, deriv (deriv f₁) s = (3 / 2 : ℝ) * f₁ s ^ 2 - lam / 2)
    (hode₂ : ∀ s, deriv (deriv f₂) s = (3 / 2 : ℝ) * f₂ s ^ 2 - lam / 2)
    (hb₁ : ∀ s, |f₁ s| ≤ R) (hb₂ : ∀ s, |f₂ s| ≤ R)
    (h0 : f₁ t₀ = f₂ t₀) (h1 : deriv f₁ t₀ = deriv f₂ t₀) :
    ∀ s, f₁ s = f₂ s := by
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (p.2, (3 / 2 : ℝ) * p.1 ^ 2 - lam / 2)
  let S : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | |p.1| ≤ R}
  let K : NNReal := ⟨max 1 (3 * R), by positivity⟩
  have hv : ∀ t, LipschitzOnWith K (v t) (S t) := by
    intro _; rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
    simp only [S, Set.mem_ofPred_eq] at hp hq
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := le_max_left _ _
    have hK3 : 3 * R ≤ (K : ℝ) := le_max_right _ _
    have hd1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hd2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    rw [Prod.dist_eq]
    refine max_le (le_trans hd2 (le_mul_of_one_le_left dist_nonneg hK1)) ?_
    change |((3 / 2 : ℝ) * p.1 ^ 2 - lam / 2) - ((3 / 2 : ℝ) * q.1 ^ 2 - lam / 2)| ≤
      (K : ℝ) * dist p q
    rw [show ((3 / 2 : ℝ) * p.1 ^ 2 - lam / 2) - ((3 / 2 : ℝ) * q.1 ^ 2 - lam / 2) =
        (3 / 2 : ℝ) * (p.1 + q.1) * (p.1 - q.1) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      show |p.1 - q.1| = dist p.1 q.1 from (Real.dist_eq p.1 q.1).symm]
    have hsum : |p.1 + q.1| ≤ 2 * R := by linarith [abs_add_le p.1 q.1]
    calc (3 / 2 : ℝ) * |p.1 + q.1| * dist p.1 q.1
        ≤ (3 / 2 : ℝ) * (2 * R) * dist p.1 q.1 := by gcongr
      _ = 3 * R * dist p.1 q.1 := by ring
      _ ≤ (K : ℝ) * dist p q := by gcongr
  have mkSol : ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f →
      (∀ s, deriv (deriv f) s = (3 / 2 : ℝ) * f s ^ 2 - lam / 2) → (∀ s, |f s| ≤ R) →
      ∀ t, HasDerivAt (fun s ↦ (f s, deriv f s)) (v t (f t, deriv f t)) t ∧
        (f t, deriv f t) ∈ S t := by
    intro f hf hode hb t
    refine ⟨?_, hb t⟩
    have hd1 := (hf.differentiable (by norm_num) t).hasDerivAt
    have hcd1 : ContDiff ℝ 1 (deriv f) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv] at hf; exact hf.2.2
    have hd2 : HasDerivAt (deriv f) ((3 / 2 : ℝ) * f t ^ 2 - lam / 2) t := by
      rw [← hode t]; exact (hcd1.differentiable (by norm_num) t).hasDerivAt
    exact hd1.prodMk hd2
  exact fun s ↦ congrArg Prod.fst
    (congrFun (ODE_solution_unique_univ hv (mkSol hf₁ hode₁ hb₁) (mkSol hf₂ hode₂ hb₂)
      (Prod.ext h0 h1)) s)

/-- Remark 4.1: Every non-constant periodic solution of the stationary KdV soliton ODE forces the
cubic discriminant condition `HasThreeRealCubicRoots lam μ` and equals a translate of the Jacobi
`sn²` soliton curvature profile. -/
theorem exists_translate_jacobiSolitonCurvature_of_periodic {kg : ℝ → ℝ} {lam μ P : ℝ}
    (hode : SatisfiesSolitonCurvatureODE kg lam μ) (hP : 0 < P)
    (hper : Function.Periodic kg P) (hnc : ¬ ∃ c, ∀ s, kg s = c) :
    HasThreeRealCubicRoots lam μ ∧ ∃ s₀ : ℝ, ∀ s,
      kg s = jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) (s - s₀) := by
  rcases satisfiesSolitonCurvatureODE_iff.mp hode with ⟨hcd, h2, h1⟩
  have hcont : Continuous kg := hcd.continuous
  have h2' : ∀ s, deriv (deriv kg) s = (3 / 2 : ℝ) * kg s ^ 2 - lam / 2 :=
    fun s ↦ by linarith [h2 s]
  obtain ⟨s₀, _, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hP.le) hcont.continuousOn
  obtain ⟨s₁, _, hs₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hcont.continuousOn
  have hshift_Icc : ∀ s, ∃ t ∈ Icc 0 P, kg s = kg t := fun s ↦ by
    set n : ℤ := ⌊s / P⌋
    refine ⟨s - n * P, ⟨by nlinarith [(le_div_iff₀ hP).mp (Int.floor_le (s / P))],
      by nlinarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s / P))]⟩, ?_⟩
    simpa [sub_add_cancel] using hper.int_mul n (s - n * P)
  have hglobal_min : ∀ s, kg s₀ ≤ kg s := fun s ↦ by
    rcases hshift_Icc s with ⟨t, ht, hst⟩; rw [hst]; exact hs₀_min ht
  have hglobal_max : ∀ s, kg s ≤ kg s₁ := fun s ↦ by
    rcases hshift_Icc s with ⟨t, ht, hst⟩; rw [hst]; exact hs₁_max ht
  set m := kg s₀; set M := kg s₁
  have hmM : m < M := by
    rcases lt_or_eq_of_le (hglobal_min s₁) with hlt | heq
    · exact hlt
    · exact absurd ⟨m, fun s ↦ le_antisymm (by linarith [hglobal_max s]) (hglobal_min s)⟩ hnc
  have hd0 : deriv kg s₀ = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglobal_min)
  have hd1 : deriv kg s₁ = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hglobal_max)
  have hroot_m : m ^ 3 - lam * m - μ = 0 := by have := h1 s₀; rw [hd0] at this; linarith
  have hroot_M : M ^ 3 - lam * M - μ = 0 := by have := h1 s₁; rw [hd1] at this; linarith
  set x₃ := -(m + M)
  have hsum : m + M + x₃ = 0 := by simp [x₃]
  have hlam : lam = -(m * M + M * x₃ + x₃ * m) := by
    have hdiff : (M - m) * (M ^ 2 + M * m + m ^ 2 - lam) = 0 := by
      linear_combination hroot_M - hroot_m
    rcases mul_eq_zero.mp hdiff with hMm | hq
    · linarith
    · simp only [x₃]; linarith
  have hmu : μ = m * M * x₃ := by
    have : lam = m ^ 2 + m * M + M ^ 2 := by rw [hlam]; simp only [x₃]; ring
    rw [this] at hroot_m; simp only [x₃]; linarith
  have hfac : ∀ x : ℝ, x ^ 3 - lam * x - μ = (x - m) * (x - M) * (x - x₃) := fun x ↦ by
    rw [hlam, hmu]; simp only [x₃]; ring
  have hM_le_x3 : M ≤ x₃ := by
    by_contra hlt; push Not at hlt
    have ham : m ≤ max m x₃ := le_max_left _ _
    have hax3 : x₃ ≤ max m x₃ := le_max_right _ _
    have haM : max m x₃ < M := max_lt hmM hlt
    set y := (max m x₃ + M) / 2 with hy_def
    have hy_mem : y ∈ Icc m M := ⟨by linarith [hy_def], by linarith [hy_def]⟩
    have hy_range : ∃ t, kg t = y := by
      rcases le_total s₀ s₁ with hle | hle
      · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hcont.continuousOn hy_mem; exact ⟨t, ht⟩
      · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hle hcont.continuousOn hy_mem; exact ⟨t, ht⟩
    rcases hy_range with ⟨t, ht⟩
    have hnonneg : 0 ≤ (y - m) * (y - M) * (y - x₃) := by
      rw [← hfac y]; have := h1 t; rw [ht] at this; nlinarith [sq_nonneg (deriv kg t)]
    have h1y : 0 < y - m := by linarith [hy_def]
    have h2y : y - M < 0 := by linarith [hy_def]
    have h3y : 0 < y - x₃ := by linarith [hy_def]
    nlinarith [mul_neg_of_pos_of_neg h1y h2y]
  set R := max |m| |M|
  have hbd_kg : ∀ s, |kg s| ≤ R := fun s ↦ abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le m) (hglobal_min s)),
      le_trans (hglobal_max s) (le_trans (le_abs_self M) (le_max_right _ _))⟩
  have hM_lt_x3 : M < x₃ := by
    rcases lt_or_eq_of_le hM_le_x3 with hlt | heq
    · exact hlt
    · exfalso; apply hnc; refine ⟨M, ?_⟩
      have hlamM : lam = 3 * M ^ 2 := by
        rw [hlam, ← heq, show m = -2 * M by linarith]; ring
      exact solitonCurvatureODE_unique hcd contDiff_const h2'
        (fun _ ↦ by simp [hlamM]; ring) hbd_kg (fun _ ↦ le_max_right _ _) rfl (by simpa using hd1)
  rcases cubicRoots_of_ordered_sum_zero hmM hM_lt_x3 hsum with ⟨hroots, hr1, hr2, hr3⟩
  rw [← hlam, ← hmu] at hroots hr1 hr2 hr3
  refine ⟨hroots, s₀, ?_⟩
  rw [hr1, hr2, hr3]
  set f := fun s ↦ jacobiSolitonCurvature m M x₃ (s - s₀)
  have hf_cd : ContDiff ℝ 2 f :=
    ((contDiff_jacobiSolitonCurvature hsum hmM hM_lt_x3).of_le (by simp)).comp
      (contDiff_id.sub contDiff_const)
  have hf_deriv : ∀ s, deriv f s = deriv (jacobiSolitonCurvature m M x₃) (s - s₀) := fun s ↦ by
    have hc := (hasDerivAt_jacobiSolitonCurvature hmM hM_lt_x3 (s - s₀)).comp s
      ((hasDerivAt_id s).sub_const s₀)
    have hcd' : HasDerivAt f (deriv (jacobiSolitonCurvature m M x₃) (s - s₀)) s := by
      rw [(hasDerivAt_jacobiSolitonCurvature hmM hM_lt_x3 (s - s₀)).deriv]
      simpa [f, Function.comp_def] using hc
    exact hcd'.deriv
  have hf_ode : ∀ s, deriv (deriv f) s = (3 / 2 : ℝ) * f s ^ 2 - lam / 2 := fun s ↦ by
    rw [show deriv f = fun t ↦ deriv (jacobiSolitonCurvature m M x₃) (t - s₀) from funext hf_deriv]
    have hc := (hasDerivAt_deriv_jacobiSolitonCurvature hsum hmM hM_lt_x3 (s - s₀)).comp s
      ((hasDerivAt_id s).sub_const s₀)
    have hcd' : HasDerivAt (fun t ↦ deriv (jacobiSolitonCurvature m M x₃) (t - s₀))
        ((3 / 2 : ℝ) * f s ^ 2 - lam / 2) s := by
      simpa [f, ← hlam, Function.comp_def] using hc
    exact hcd'.deriv
  have hbd_f : ∀ s, |f s| ≤ R := fun s ↦ by
    rcases jacobiSolitonCurvature_mem_Icc hmM (s - s₀) with ⟨hlo, hhi⟩
    exact abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le m) hlo),
        le_trans hhi (le_trans (le_abs_self M) (le_max_right _ _))⟩
  exact solitonCurvatureODE_unique (t₀ := s₀) hcd hf_cd h2' hf_ode hbd_kg hbd_f (by simp [m])
    (by rw [hd0, hf_deriv, sub_self, deriv_jacobiSolitonCurvature_zero hmM hM_lt_x3])

/-- Contrapositive of Remark 4.1: when `HasThreeRealCubicRoots lam μ` fails, every periodic
solution of the stationary KdV soliton ODE is constant. -/
theorem const_of_periodic_of_not_hasThreeRealCubicRoots {kg : ℝ → ℝ} {lam μ P : ℝ}
    (hode : SatisfiesSolitonCurvatureODE kg lam μ) (hP : 0 < P)
    (hper : Function.Periodic kg P) (hnot : ¬ HasThreeRealCubicRoots lam μ) :
    ∃ c, ∀ s, kg s = c := by
  by_contra hnc
  exact hnot (exists_translate_jacobiSolitonCurvature_of_periodic hode hP hper hnc).1

/-! ### 4. Remark 4.9: Scaling reduction to `μ = 2` and counterexample -/

/-- Correct scaling reduction of the stationary KdV soliton ODE from `μ > 0` to `μ = 2` via
`k_g(s) = (μ / 2)^{1/3} \bar{k}_g((μ / 2)^{1/6} s)`. -/
theorem satisfiesSolitonCurvatureODE_scale_mu {kg : ℝ → ℝ} {lam μ : ℝ} (hμ : 0 < μ) :
    SatisfiesSolitonCurvatureODE kg lam μ ↔
      SatisfiesSolitonCurvatureODE
        (fun p ↦ kg (p / (μ / 2) ^ (1 / 6 : ℝ)) / (μ / 2) ^ (1 / 3 : ℝ))
        (lam / ((μ / 2) ^ (1 / 3 : ℝ)) ^ 2) 2 := by
  set a := (μ / 2) ^ (1 / 3 : ℝ); set b := (μ / 2) ^ (1 / 6 : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hb2 : b ^ 2 = a := by
    simp only [a, b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num
  have ha3 : a ^ 3 = μ / 2 := by
    simp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num
  set kgBar : ℝ → ℝ := fun p ↦ kg (p / b) / a
  have hkg_eq : kg = fun s ↦ a * kgBar (b * s) :=
    funext fun s ↦ by simp only [kgBar]; field_simp [ha.ne', hb.ne']
  have hder_div : ∀ (f : ℝ → ℝ) (c d : ℝ), Differentiable ℝ f →
      ∀ x, deriv (fun t ↦ f (t / d) / c) x = deriv f (x / d) / (c * d) := by
    intro f c d hf x
    have h2 : HasDerivAt (fun t ↦ f (t / d) / c) (deriv f (x / d) * (1 / d) / c) x :=
      ((hf (x / d)).hasDerivAt.comp x ((hasDerivAt_id x).div_const d)).div_const c
    rw [h2.deriv]; ring
  have hder_mul : ∀ (f : ℝ → ℝ) (c d : ℝ), Differentiable ℝ f →
      ∀ x, deriv (fun t ↦ c * f (d * t)) x = c * d * deriv f (d * x) := by
    intro f c d hf x
    have h1 : HasDerivAt (fun t ↦ d * t) d x := by simpa using (hasDerivAt_id x).const_mul d
    have h2 : HasDerivAt (fun t ↦ c * f (d * t)) (c * (deriv f (d * x) * d)) x :=
      ((hf (d * x)).hasDerivAt.comp x h1).const_mul c
    rw [h2.deriv]; ring
  rw [satisfiesSolitonCurvatureODE_iff, satisfiesSolitonCurvatureODE_iff]
  constructor
  · rintro ⟨hcd, h2, h1⟩
    have hdiff := hcd.differentiable (by norm_num)
    have hdiff' : Differentiable ℝ (deriv kg) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv] at hcd
      exact hcd.2.2.differentiable (by norm_num)
    have hd1 := hder_div kg a b hdiff
    have hd2 : ∀ p, deriv (deriv kgBar) p = deriv (deriv kg) (p / b) / a ^ 2 := fun p ↦ by
      rw [show deriv kgBar = fun t ↦ deriv kg (t / b) / (a * b) from funext hd1,
        hder_div (deriv kg) (a * b) b hdiff' p, show a * b * b = a * b ^ 2 by ring, hb2, sq]
    refine ⟨(hcd.comp (contDiff_id.div_const b)).div_const a, fun p ↦ ?_, fun p ↦ ?_⟩
    · rw [hd2 p]; have hp := h2 (p / b); simp only [kgBar]; field_simp [ha.ne']; linarith
    · rw [hd1 p]; have hp := h1 (p / b); simp only [kgBar]
      rw [div_pow, show (a * b) ^ 2 = a ^ 3 by rw [mul_pow, hb2]; ring]
      field_simp [ha.ne']; linarith [ha3]
  · rintro ⟨hcdBar, h2Bar, h1Bar⟩
    have hcd : ContDiff ℝ 2 kg := by
      rw [hkg_eq]
      exact contDiff_const.mul (hcdBar.comp (contDiff_const.mul contDiff_id))
    have hdiffBar := hcdBar.differentiable (by norm_num)
    have hdiffBar' : Differentiable ℝ (deriv kgBar) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv] at hcdBar
      exact hcdBar.2.2.differentiable (by norm_num)
    have hd1 : ∀ s, deriv kg s = a * b * deriv kgBar (b * s) := fun s ↦ by
      rw [hkg_eq]; exact hder_mul kgBar a b hdiffBar s
    have hd2 : ∀ s, deriv (deriv kg) s = a ^ 2 * deriv (deriv kgBar) (b * s) := fun s ↦ by
      rw [show deriv kg = fun t ↦ a * b * deriv kgBar (b * t) from funext hd1,
        hder_mul (deriv kgBar) (a * b) b hdiffBar' s,
        show a * b * b = a * b ^ 2 by ring, hb2, sq]
    refine ⟨hcd, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [hd2 s, congrFun hkg_eq s]
      have : deriv (deriv kgBar) (b * s) = (3 / 2 : ℝ) * kgBar (b * s) ^ 2 - lam / a ^ 2 / 2 := by
        linarith [h2Bar (b * s)]
      rw [this]; field_simp [ha.ne']; ring
    · rw [hd1 s, congrFun hkg_eq s]
      have : deriv kgBar (b * s) ^ 2 = kgBar (b * s) ^ 3 - lam / a ^ 2 * kgBar (b * s) - 2 := by
        linarith [h1Bar (b * s)]
      rw [mul_pow, mul_pow, hb2, this, show μ = 2 * a ^ 3 by linarith]
      field_simp [ha.ne']; ring

/-- Scaling invariance of the progression angle: for `μ > 0` and `HasThreeRealCubicRoots lam μ`,
`progressionAngle lam μ = progressionAngle (lam / (μ / 2)^{2/3}) 2`. -/
theorem progressionAngle_scale_mu {lam μ : ℝ} (hμ : 0 < μ)
    (h : HasThreeRealCubicRoots lam μ) :
    progressionAngle lam μ = progressionAngle (lam / (μ / 2) ^ (2 / 3 : ℝ)) 2 := by
  set a := (μ / 2) ^ (1 / 3 : ℝ)
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = (μ / 2) ^ (2 / 3 : ℝ) := by
    simp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num
  have ha3 : a ^ 3 = μ / 2 := by
    simp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ μ / 2)]; norm_num
  rw [← ha2]
  have hlam := (hasThreeRealCubicRoots_iff_disc.mp h).1
  have hθ_eq : cubicAngle (lam / a ^ 2) 2 = cubicAngle lam μ := by
    rw [cubicAngle_apply, cubicAngle_apply]; congr 1
    rw [show 3 / (lam / a ^ 2) = a ^ 2 * (3 / lam) by field_simp [ha.ne', hlam.ne'],
      Real.mul_rpow (sq_nonneg a) (by positivity : 0 ≤ 3 / lam),
      show (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; norm_num,
      ha3]
    ring
  have hamp_eq : 2 * √(3 * (lam / a ^ 2)) / 3 = (2 * √(3 * lam) / 3) / a := by
    rw [show 3 * (lam / a ^ 2) = (3 * lam) / a ^ 2 by ring, sqrt_div (by positivity),
      sqrt_sq ha.le]; ring
  have hr1 : cubicRoot1 (lam / a ^ 2) 2 = cubicRoot1 lam μ / a := by
    rw [cubicRoot1_apply, cubicRoot1_apply, hθ_eq, hamp_eq]; ring
  have hr2 : cubicRoot2 (lam / a ^ 2) 2 = cubicRoot2 lam μ / a := by
    rw [cubicRoot2_apply, cubicRoot2_apply, hθ_eq, hamp_eq]; ring
  rw [progressionAngle_apply, progressionAngle_apply, hr1, hr2]
  set f : ℝ → ℝ := fun x ↦ 1 / (x * √(x ^ 3 - lam * x - μ))
  have hsol : ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ, f x =
      a * ∫ y in cubicRoot1 lam μ / a..cubicRoot2 lam μ / a, f (a * y) := by
    have hsm := intervalIntegral.smul_integral_comp_mul_left (f := f)
      (a := cubicRoot1 lam μ / a) (b := cubicRoot2 lam μ / a) a
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne', smul_eq_mul] at hsm
    exact hsm.symm
  have hint_eq : ∫ y in cubicRoot1 lam μ / a..cubicRoot2 lam μ / a, f (a * y) =
      (1 / (a ^ 2 * √a)) *
        ∫ y in cubicRoot1 lam μ / a..cubicRoot2 lam μ / a,
          1 / (y * √(y ^ 3 - lam / a ^ 2 * y - 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [f]
    have hpoly : (a * y) ^ 3 - lam * (a * y) - μ = a ^ 3 * (y ^ 3 - lam / a ^ 2 * y - 2) := by
      rw [show μ = 2 * a ^ 3 by linarith]; field_simp [ha.ne']
    rw [hpoly, sqrt_mul (by positivity : 0 ≤ a ^ 3),
      show a ^ 3 = a ^ 2 * a by ring, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]; ring
  have hmu_sqrt : √μ = √2 * (a * √a) := by
    rw [show μ = 2 * (a ^ 2 * a) by linarith,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  change -2 * √μ * (∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ, f x) = _
  rw [hsol, hint_eq, hmu_sqrt]
  have hrt : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
  field_simp [ha.ne', hrt]

/-- Counterexample for Remark 4.9 (`cfc250204.tex:974-975`): the paper's printed arc-length
scaling `s = (μ / 2)^{-2/3} p` does not reduce the soliton ODE at `μ = 16, λ = 16` to `μ = 2`
for any choice of `λ̄ ∈ ℝ` (the true scaling exponent is `-1/6`, proved in
`satisfiesSolitonCurvatureODE_scale_mu`). -/
theorem remark47_printed_scaling_counterexample :
    let lam : ℝ := 16
    let μ : ℝ := 16
    let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    HasThreeRealCubicRoots lam μ ∧
      SatisfiesSolitonCurvatureODE kg lam μ ∧
      ¬ ∃ lamBar : ℝ, SatisfiesSolitonCurvatureODE
        (fun p ↦ kg (p * (μ / 2) ^ (-2 / 3 : ℝ)) / (μ / 2) ^ (1 / 3 : ℝ)) lamBar 2 := by
  dsimp only
  have hroots : HasThreeRealCubicRoots 16 16 :=
    hasThreeRealCubicRoots_iff_disc.mpr ⟨by norm_num, by norm_num⟩
  set x₁ := cubicRoot1 16 16; set x₂ := cubicRoot2 16 16; set x₃ := cubicRoot3 16 16
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hsum : x₁ + x₂ + x₃ = 0 := cubicRoot_sum
  have hlam_eq : -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) = 16 := by linarith [cubicRoot_sum_mul hroots]
  have hmu_eq : x₁ * x₂ * x₃ = 16 := cubicRoot_prod hroots
  have hode : SatisfiesSolitonCurvatureODE (jacobiSolitonCurvature x₁ x₂ x₃) 16 16 := by
    have h0 := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23
    rwa [hlam_eq, hmu_eq] at h0
  refine ⟨hroots, hode, ?_⟩
  rintro ⟨lamBar, hbar⟩
  have h8_13 : ((16 : ℝ) / 2) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (16 : ℝ) / 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h8_m23 : ((16 : ℝ) / 2) ^ (-2 / 3 : ℝ) = 1 / 4 := by
    rw [show (16 : ℝ) / 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h8_13, h8_m23] at hbar
  rcases satisfiesSolitonCurvatureODE_iff.mp hbar with ⟨_, hbar2, hbar1⟩
  set g : ℝ → ℝ := fun p ↦ jacobiSolitonCurvature x₁ x₂ x₃ (p * (1 / 4)) / 2
  have hg_deriv : ∀ p, deriv g p =
      deriv (jacobiSolitonCurvature x₁ x₂ x₃) (p * (1 / 4)) / 8 := fun p ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ t * (1 / 4)) (1 / 4) p := by
      simpa using (hasDerivAt_id p).mul_const (1 / 4 : ℝ)
    have h1 : HasDerivAt g
        (deriv (jacobiSolitonCurvature x₁ x₂ x₃) (p * (1 / 4)) * (1 / 4) / 2) p := by
      rw [(hasDerivAt_jacobiSolitonCurvature h12 h23 (p * (1 / 4))).deriv]
      exact ((hasDerivAt_jacobiSolitonCurvature h12 h23 (p * (1 / 4))).comp p hl).div_const 2
    rw [h1.deriv]; ring
  have hg_deriv2 : deriv (deriv g) 0 =
      deriv (deriv (jacobiSolitonCurvature x₁ x₂ x₃)) 0 / 32 := by
    rw [show deriv g = fun p ↦ deriv (jacobiSolitonCurvature x₁ x₂ x₃) (p * (1 / 4)) / 8
      from funext hg_deriv]
    have hl : HasDerivAt (fun t : ℝ ↦ t * (1 / 4)) (1 / 4) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 / 4 : ℝ)
    have h0' := hasDerivAt_deriv_jacobiSolitonCurvature hsum h12 h23 ((0 : ℝ) * (1 / 4))
    have h2 : HasDerivAt (fun p ↦ deriv (jacobiSolitonCurvature x₁ x₂ x₃) (p * (1 / 4)) / 8)
        (deriv (deriv (jacobiSolitonCurvature x₁ x₂ x₃)) 0 * (1 / 4) / 8) 0 := by
      have hcomp := (h0'.comp (0 : ℝ) hl).div_const 8
      rw [zero_mul] at h0'
      simpa [h0'.deriv] using hcomp
    rw [h2.deriv]; ring
  have hg0 : g 0 = x₁ / 2 := by simp [g]
  have hgd0 : deriv g 0 = 0 := by
    rw [hg_deriv 0, zero_mul, deriv_jacobiSolitonCurvature_zero h12 h23, zero_div]
  have hbar1_0 := hbar1 0
  change deriv g 0 ^ 2 - g 0 ^ 3 + lamBar * g 0 + 2 = 0 at hbar1_0
  rw [hg0, hgd0] at hbar1_0
  have hlamBar : lamBar = 4 := by
    have : (lamBar - 4) * x₁ = 0 := by
      linear_combination 2 * hbar1_0 + (1 / 4 : ℝ) * cubicRoot1_eq_root hroots
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (cubicRoot1_neg hroots).ne
  have hbar2_0 := hbar2 0
  change deriv (deriv g) 0 - (3 / 2 : ℝ) * g 0 ^ 2 + lamBar / 2 = 0 at hbar2_0
  rw [hg_deriv2, hg0, hlamBar, (hasDerivAt_deriv_jacobiSolitonCurvature hsum h12 h23 0).deriv,
    jacobiSolitonCurvature_zero, hlam_eq] at hbar2_0
  have hpos : 0 < 3 * x₁ ^ 2 - 16 := by
    have : 3 * x₁ ^ 2 - 16 = (x₁ - x₂) * (x₁ - x₃) := by
      rw [← hlam_eq, show x₃ = -(x₁ + x₂) by linarith]; ring
    rw [this]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith

end Papers.arxiv_2502_06035
