module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.PrimeIndicator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Normalizer and Tangent-Matched Prime Indicator $\mathfrak{F}^{\sharp}(z, q)$

Formalizes the 1-periodic normalizer $S_1(z) = \sin(2\pi z) / (2\pi)$, the tangent-matched
corrector $C_{\sin}(z, q)$, and the tangent-matched prime indicator $\mathfrak{F}^{\sharp}(z, q)$
from Sections 4.6 (`sec:periodic-normalizer`), 6.4 (Remark on $q = -Q$), and Appendix F
(`app:real-zero-fsharp`) of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`).

## Main declarations

* `periodicNormalizer`, `periodicNormalizerC`, `LambdaSin`, `sharpCorrector`,
  `sharpIndicator`, `sharpIndicatorReal`: definitions of $S_1$, $\Lambda_{\sin}(q)$,
  $C_{\sin}(z, q)$, and $\mathfrak{F}^{\sharp}(z, q)$.
* `differentiable_sharpIndicator`, `orderLE_sharpIndicator`, `isFiniteOrder_sharpIndicator`,
  `isExponentialType1_sharpIndicator`: entireness, order $\le 1$, and exponential type for
  $|q| > 1$ (`lem:fsharp-growth-corrected`).
* `sharpIndicator_intCast`, `sharpIndicatorReal_intCast`, `sharpIndicator_eq_zero_of_prime`,
  `sharpIndicatorReal_eq_zero_of_prime`, `sharpIndicatorReal_pos_of_composite`,
  `sharpIndicatorReal_eq_zero_iff_prime`, `hasDerivAt_sharpIndicator_intCast`,
  `hasDerivAt_sharpIndicatorReal_intCast`: integer matching, vanishing first derivative at all
  integers (both for real $q > 1$ and complex $|q| > 1$), and prime anchors (`lem:int-tangent`,
  `lem:int-values`, `cor:prime-anchors`).
* `abs_correctorUnitReal_le`, `abs_deriv_correctorUnitReal_le`,
  `abs_iteratedDeriv_two_correctorUnitReal_le`, `abs_iteratedDeriv_three_correctorUnitReal_le`,
  `rpow_neg_mul_exp_periodicNormalizer_le`: global bounds on derivatives up to order $3$ and the
  exponential majorant (`lem:corrector-deriv-bounds`).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 4.6 (`sec:periodic-normalizer`: `def:periodic-normalizer`,
  `lem:fsharp-growth-corrected`, `lem:int-tangent`), Section 6.4 (Remark on $q = -Q$), and
  Appendix F (`app:real-zero-fsharp`: `def:tangent-matched`, `lem:corrector-deriv-bounds`,
  `lem:int-values`, `cor:prime-anchors`).

## Formalization Notes

* In `lem:fsharp-growth-corrected` (`fejer_kernel_lift.tex` L998, L1000, L1010), the radial
  exponential type is bounded by $2\pi + |\log q|$ rather than $2\pi$, and the vertical strip
  prefactor uses $(q(q - 1))^{-1}$ rather than $\Sigma(q)$ (repaired in `TangentMatched.lean`,
  witnessed in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Definitions and Basic Identities -/

/-- The 1-periodic normalizer $S_1(x) = \sin(2\pi x) / (2\pi)$ on $\mathbb{R}$
(`def:periodic-normalizer`). -/
@[expose] noncomputable def periodicNormalizer (x : ℝ) : ℝ :=
  Real.sin (2 * π * x) / (2 * π)

/-- Definitional unfolding of `periodicNormalizer`. -/
theorem periodicNormalizer_def (x : ℝ) :
    periodicNormalizer x = Real.sin (2 * π * x) / (2 * π) := rfl

/-- The complex 1-periodic normalizer $S_1(z) = \sin(2\pi z) / (2\pi)$ on $\mathbb{C}$
(`def:periodic-normalizer`). -/
@[expose] noncomputable def periodicNormalizerC (z : ℂ) : ℂ :=
  Complex.sin (2 * (π : ℂ) * z) / (2 * (π : ℂ))

/-- Definitional unfolding of `periodicNormalizerC`. -/
theorem periodicNormalizerC_def (z : ℂ) :
    periodicNormalizerC z = Complex.sin (2 * (π : ℂ) * z) / (2 * (π : ℂ)) := rfl

/-- Linear corrector majorant $\Lambda_{\sin}(q) = 1 + \frac{\log q}{2\pi}$. -/
@[expose] noncomputable def LambdaSin (q : ℝ) : ℝ :=
  1 + Real.log q / (2 * π)

/-- Definitional unfolding of `LambdaSin`. -/
theorem LambdaSin_def (q : ℝ) : LambdaSin q = 1 + Real.log q / (2 * π) := rfl

/-- Strict positivity $0 < \Lambda_{\sin}(q)$ for $q > 1$. -/
theorem LambdaSin_pos {q : ℝ} (hq : 1 < q) : 0 < LambdaSin q := by
  rw [LambdaSin_def]
  have : 0 < Real.log q := Real.log_pos hq
  positivity

/-- Tangent-matched corrector $C_{\sin}(z, q) = (q - 1) q \cdot q^{-z}(1 + (\log q) S_1(z))$
(`def:periodic-normalizer`). -/
@[expose] noncomputable def sharpCorrector (q z : ℂ) : ℂ :=
  (q - 1) * q * q ^ (-z) * (1 + Complex.log q * periodicNormalizerC z)

/-- Definitional unfolding of `sharpCorrector`. -/
theorem sharpCorrector_def (q z : ℂ) :
    sharpCorrector q z =
      (q - 1) * q * q ^ (-z) * (1 + Complex.log q * periodicNormalizerC z) := rfl

/-- Tangent-matched prime indicator
$\mathfrak{F}^{\sharp}(z, q) = \mathfrak{S}(z, q) - C_{\sin}(z, q)$ (`def:periodic-normalizer`). -/
@[expose] noncomputable def sharpIndicator (q z : ℂ) : ℂ :=
  fejerSum q z - sharpCorrector q z

/-- Definitional unfolding of `sharpIndicator`. -/
theorem sharpIndicator_def (q z : ℂ) :
    sharpIndicator q z = fejerSum q z - sharpCorrector q z := rfl

/-- Real-axis tangent-matched prime indicator
$\mathfrak{F}^{\sharp}(x, q) = (q - 1) q (S_q(x) - q^{-x}(1 + (\log q) S_1(x)))$. -/
@[expose] noncomputable def sharpIndicatorReal (q x : ℝ) : ℝ :=
  (q - 1) * q * (rawSumReal q x - q ^ (-x) * (1 + Real.log q * periodicNormalizer x))

/-- Definitional unfolding of `sharpIndicatorReal`. -/
theorem sharpIndicatorReal_def (q x : ℝ) :
    sharpIndicatorReal q x =
      (q - 1) * q * (rawSumReal q x - q ^ (-x) * (1 + Real.log q * periodicNormalizer x)) := rfl

/-- Factored form of `sharpIndicator`. -/
theorem sharpIndicator_eq_mul (q z : ℂ) :
    sharpIndicator q z =
      (q - 1) * q * (rawSum q z - q ^ (-z) * (1 + Complex.log q * periodicNormalizerC z)) := by
  rw [sharpIndicator_def, fejerSum_def, sharpCorrector_def]; ring

/-- Real-to-complex compatibility for `periodicNormalizer`. -/
theorem ofReal_periodicNormalizer (x : ℝ) :
    (periodicNormalizer x : ℂ) = periodicNormalizerC (x : ℂ) := by
  rw [periodicNormalizer_def, periodicNormalizerC_def]
  push_cast; rfl

/-- Real-to-complex compatibility for `sharpIndicatorReal` when `1 < q`. -/
theorem ofReal_sharpIndicatorReal {q : ℝ} (hq : 1 < q) (x : ℝ) :
    (sharpIndicatorReal q x : ℂ) = sharpIndicator (q : ℂ) (x : ℂ) := by
  have hq0 : 0 < q := by linarith
  rw [sharpIndicatorReal_def, sharpIndicator_eq_mul]
  push_cast
  rw [ofReal_rawSumReal hq x, Complex.ofReal_cpow hq0.le, Complex.ofReal_neg,
    ← Complex.ofReal_log hq0.le, ofReal_periodicNormalizer]

/-! ### Periodicity, Bounds, and Smoothness of $S_1$ -/

/-- 1-periodicity of `periodicNormalizer`. -/
theorem periodicNormalizer_add_one (x : ℝ) :
    periodicNormalizer (x + 1) = periodicNormalizer x := by
  rw [periodicNormalizer_def, periodicNormalizer_def,
    show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.sin_add_two_pi]

/-- Integer translation invariance of `periodicNormalizer`. -/
theorem periodicNormalizer_add_intCast (x : ℝ) (m : ℤ) :
    periodicNormalizer (x + m) = periodicNormalizer x := by
  rw [periodicNormalizer_def, periodicNormalizer_def,
    show 2 * π * (x + m) = 2 * π * x + (m : ℤ) * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

/-- 1-periodicity of `periodicNormalizerC`. -/
theorem periodicNormalizerC_add_one (z : ℂ) :
    periodicNormalizerC (z + 1) = periodicNormalizerC z := by
  rw [periodicNormalizerC_def, periodicNormalizerC_def,
    show 2 * (π : ℂ) * (z + 1) = 2 * (π : ℂ) * z + 2 * (π : ℂ) by ring,
    Complex.sin_add_two_pi]

/-- Vanishing of `periodicNormalizer` at integers. -/
@[simp] theorem periodicNormalizer_intCast (m : ℤ) :
    periodicNormalizer (m : ℝ) = 0 := by
  rw [periodicNormalizer_def, show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
    Real.sin_int_mul_pi, zero_div]

/-- Vanishing of `periodicNormalizer` at natural numbers. -/
@[simp] theorem periodicNormalizer_natCast (n : ℕ) :
    periodicNormalizer (n : ℝ) = 0 := by
  simpa using periodicNormalizer_intCast (n : ℤ)

/-- Vanishing of `periodicNormalizerC` at integers. -/
@[simp] theorem periodicNormalizerC_intCast (m : ℤ) :
    periodicNormalizerC (m : ℂ) = 0 := by
  rw [periodicNormalizerC_def,
    show 2 * (π : ℂ) * (m : ℂ) = ((2 * m : ℤ) : ℂ) * (π : ℂ) by push_cast; ring,
    Complex.sin_int_mul_pi, zero_div]

/-- Vanishing of `periodicNormalizerC` at natural numbers. -/
@[simp] theorem periodicNormalizerC_natCast (n : ℕ) :
    periodicNormalizerC (n : ℂ) = 0 := by
  simpa using periodicNormalizerC_intCast (n : ℤ)

/-- Global bound $|S_1(x)| \le 1 / (2\pi)$ for $x \in \mathbb{R}$. -/
theorem abs_periodicNormalizer_le (x : ℝ) :
    |periodicNormalizer x| ≤ 1 / (2 * π) := by
  rw [periodicNormalizer_def, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Strip cosh bound $|S_1(x + \mathrm{i} y)| \le \cosh(2\pi |y|) / (2\pi)$. -/
theorem norm_periodicNormalizerC_le (z : ℂ) :
    ‖periodicNormalizerC z‖ ≤ Real.cosh (2 * π * |z.im|) / (2 * π) := by
  rw [periodicNormalizerC_def, norm_div, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (PaperLib.Complex.norm_sin_le_cosh_im _).trans ?_
  have him : (2 * (π : ℂ) * z).im = 2 * π * z.im := by
    have h : 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.im_ofReal_mul]
  simp only [him, Real.cosh_le_cosh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_abs, le_rfl]

/-- Entireness of `periodicNormalizerC`. -/
theorem differentiable_periodicNormalizerC : Differentiable ℂ periodicNormalizerC := by
  rw [show periodicNormalizerC = fun z ↦ Complex.sin (2 * (π : ℂ) * z) / (2 * (π : ℂ)) from
    funext periodicNormalizerC_def]
  fun_prop

/-- Smoothness $C^\infty(\mathbb{R})$ of `periodicNormalizer`. -/
theorem contDiff_periodicNormalizer {n : ℕ∞} : ContDiff ℝ n periodicNormalizer := by
  rw [show periodicNormalizer = fun x ↦ Real.sin (2 * π * x) / (2 * π) from
    funext periodicNormalizer_def]
  fun_prop

/-- First complex derivative `HasDerivAt` of `periodicNormalizerC`. -/
theorem hasDerivAt_periodicNormalizerC (z : ℂ) :
    HasDerivAt periodicNormalizerC (Complex.cos (2 * (π : ℂ) * z)) z := by
  have hpi0 : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (π : ℂ) * w) (2 * (π : ℂ)) z := by
    simpa using (hasDerivAt_id' z).const_mul (2 * (π : ℂ))
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (2 * (π : ℂ) * w))
      (Complex.cos (2 * (π : ℂ) * z) * (2 * (π : ℂ))) z :=
    (Complex.hasDerivAt_sin (2 * (π : ℂ) * z)).comp z hlin
  have hfun : periodicNormalizerC = fun w ↦ Complex.sin (2 * (π : ℂ) * w) / (2 * (π : ℂ)) :=
    funext periodicNormalizerC_def
  rw [hfun]
  convert (hsin.div_const (2 * (π : ℂ))) using 1
  field_simp [hpi0]

/-- First real derivative `HasDerivAt` of `periodicNormalizer`. -/
theorem hasDerivAt_periodicNormalizer (x : ℝ) :
    HasDerivAt periodicNormalizer (Real.cos (2 * π * x)) x := by
  have hpi0 : (2 * π) ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * π)
  have hfun : periodicNormalizer = fun t ↦ Real.sin (2 * π * t) / (2 * π) :=
    funext periodicNormalizer_def
  rw [hfun]
  convert (hlin.sin.div_const (2 * π)) using 1
  field_simp [hpi0]

private lemma cos_two_mul_int_mul_pi_C (m : ℤ) :
    Complex.cos (2 * (π : ℂ) * (m : ℂ)) = 1 := by
  have harg : 2 * (π : ℂ) * (m : ℂ) = (((((2 * m : ℤ) : ℝ) * π) : ℝ) : ℂ) := by
    push_cast; ring
  have hcosR : Real.cos (((2 * m : ℤ) : ℝ) * π) = 1 := by
    rw [Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * m) = ((-1 : ℝ) ^ (2 : ℤ)) ^ m by
      rw [← zpow_mul, mul_comm], show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [harg, ← Complex.ofReal_cos, hcosR, Complex.ofReal_one]

/-- First derivative at integers: $S_1'(m) = 1$. -/
@[simp] theorem deriv_periodicNormalizer_intCast (m : ℤ) :
    deriv periodicNormalizer (m : ℝ) = 1 := by
  rw [(hasDerivAt_periodicNormalizer (m : ℝ)).deriv,
    show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
    Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * m) = ((-1 : ℝ) ^ (2 : ℤ)) ^ m by
      rw [← zpow_mul, mul_comm], show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

/-- First complex derivative at integers: $S_1'(m) = 1$. -/
@[simp] theorem deriv_periodicNormalizerC_intCast (m : ℤ) :
    deriv periodicNormalizerC (m : ℂ) = 1 := by
  rw [(hasDerivAt_periodicNormalizerC (m : ℂ)).deriv, cos_two_mul_int_mul_pi_C]

/-- Second derivative of `periodicNormalizer`: $S_1''(x) = -2\pi \sin(2\pi x)$. -/
theorem iteratedDeriv_two_periodicNormalizer (x : ℝ) :
    iteratedDeriv 2 periodicNormalizer x = -(2 * π) * Real.sin (2 * π * x) := by
  have hd1 : deriv periodicNormalizer = fun t ↦ Real.cos (2 * π * t) :=
    funext fun t ↦ (hasDerivAt_periodicNormalizer t).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * π)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hlin.cos.deriv]
  ring

/-- Third derivative of `periodicNormalizer`: $S_1'''(x) = -4\pi^2 \cos(2\pi x)$. -/
theorem iteratedDeriv_three_periodicNormalizer (x : ℝ) :
    iteratedDeriv 3 periodicNormalizer x = -(4 * π ^ 2) * Real.cos (2 * π * x) := by
  have hd2 : iteratedDeriv 2 periodicNormalizer = fun t ↦ -(2 * π) * Real.sin (2 * π * t) :=
    funext iteratedDeriv_two_periodicNormalizer
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * π)
  rw [iteratedDeriv_succ, hd2, (hlin.sin.const_mul (-(2 * π))).deriv]
  ring

/-- Global derivative bounds $|S_1'(x)| \le 1$, $|S_1''(x)| \le 2\pi$, $|S_1'''(x)| \le 4\pi^2$. -/
theorem abs_deriv_periodicNormalizer_le (x : ℝ) :
    |deriv periodicNormalizer x| ≤ 1 ∧
      |iteratedDeriv 2 periodicNormalizer x| ≤ 2 * π ∧
      |iteratedDeriv 3 periodicNormalizer x| ≤ 4 * π ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_periodicNormalizer x).deriv]; exact Real.abs_cos_le_one _
  · rw [iteratedDeriv_two_periodicNormalizer, abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [iteratedDeriv_three_periodicNormalizer, abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-! ### Entireness, Order, and Growth of `sharpIndicator` (`lem:fsharp-growth-corrected`) -/

private lemma ne_zero_of_one_lt_norm_pn {q : ℂ} (hq : 1 < ‖q‖) : q ≠ 0 ∧ q - 1 ≠ 0 :=
  ⟨norm_pos_iff.mp (by linarith), fun h ↦ by
    have : ‖q‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith⟩

/-- Entireness of `sharpCorrector q` for `q ≠ 0`. -/
theorem differentiable_sharpCorrector {q : ℂ} (hq : q ≠ 0) :
    Differentiable ℂ (sharpCorrector q) := by
  have hfun : sharpCorrector q = fun z ↦
      (q - 1) * q * q ^ (-z) * (1 + Complex.log q * periodicNormalizerC z) :=
    funext (sharpCorrector_def q)
  rw [hfun]
  exact (((differentiable_id.neg.const_cpow (.inl hq)).const_mul _)).mul
    ((differentiable_const 1).add
      ((differentiable_const _).mul differentiable_periodicNormalizerC))

/-- Entireness of `sharpIndicator q` for `1 < ‖q‖` (`lem:fsharp-growth-corrected`). -/
theorem differentiable_sharpIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (sharpIndicator q) := by
  obtain ⟨hq0, _⟩ := ne_zero_of_one_lt_norm_pn hq
  have hfun : sharpIndicator q = fun z ↦ fejerSum q z - sharpCorrector q z :=
    funext (sharpIndicator_def q)
  rw [hfun]
  exact (differentiable_fejerSum hq).sub (differentiable_sharpCorrector hq0)

/-- Strip bound on `sharpCorrector q z` for `q ≠ 0`. -/
theorem norm_sharpCorrector_le {q : ℂ} (hq : q ≠ 0) (z : ℂ) :
    ‖sharpCorrector q z‖ ≤
      ‖(q - 1) * q‖ * ‖q‖ ^ (-z.re) * Real.exp (π * |z.im|) *
        (1 + ‖Complex.log q‖ * Real.cosh (2 * π * |z.im|) / (2 * π)) := by
  rw [sharpCorrector_def, norm_mul, norm_mul]
  have hpow : ‖q ^ (-z)‖ ≤ ‖q‖ ^ (-z.re) * Real.exp (π * |z.im|) := by
    rw [Complex.norm_cpow_of_ne_zero hq (-z), Complex.neg_re, Complex.neg_im,
      div_eq_mul_inv, ← Real.exp_neg, show -(Complex.arg q * -z.im) = Complex.arg q * z.im by ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : Complex.arg q * z.im ≤ |Complex.arg q| * |z.im| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : |Complex.arg q| * |z.im| ≤ π * |z.im| :=
      mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi q) (abs_nonneg z.im)
    linarith
  have hbr : ‖1 + Complex.log q * periodicNormalizerC z‖ ≤
      1 + ‖Complex.log q‖ * Real.cosh (2 * π * |z.im|) / (2 * π) := by
    calc ‖1 + Complex.log q * periodicNormalizerC z‖
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.log q * periodicNormalizerC z‖ := norm_add_le _ _
      _ = 1 + ‖Complex.log q‖ * ‖periodicNormalizerC z‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + ‖Complex.log q‖ * (Real.cosh (2 * π * |z.im|) / (2 * π)) := by
            gcongr; exact norm_periodicNormalizerC_le z
      _ = 1 + ‖Complex.log q‖ * Real.cosh (2 * π * |z.im|) / (2 * π) := by ring
  calc ‖(q - 1) * q‖ * ‖q ^ (-z)‖ * ‖1 + Complex.log q * periodicNormalizerC z‖
    _ ≤ (‖(q - 1) * q‖ * (‖q‖ ^ (-z.re) * Real.exp (π * |z.im|))) *
          (1 + ‖Complex.log q‖ * Real.cosh (2 * π * |z.im|) / (2 * π)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hbr (norm_nonneg _)
            (by positivity)
    _ = ‖(q - 1) * q‖ * ‖q‖ ^ (-z.re) * Real.exp (π * |z.im|) *
          (1 + ‖Complex.log q‖ * Real.cosh (2 * π * |z.im|) / (2 * π)) := by ring

/-- Growth order $\le 1$ of `sharpCorrector q` for `q ≠ 0`. -/
theorem orderLE_sharpCorrector {q : ℂ} (hq : q ≠ 0) :
    TauCeti.OrderLE (sharpCorrector q) 1 := by
  have h1 : TauCeti.OrderLE (fun z : ℂ ↦ (q - 1) * q * q ^ (-z)) 1 := by
    have hrew : (fun z : ℂ ↦ (q - 1) * q * q ^ (-z)) =
        fun z : ℂ ↦ (q - 1) * q * Complex.exp (-Complex.log q * z) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hq]; ring_nf
    rw [hrew]
    exact (TauCeti.orderLE_cexp_mul (-Complex.log q)).const_mul ((q - 1) * q)
  have hS1 : TauCeti.OrderLE periodicNormalizerC 1 := by
    have hrew : periodicNormalizerC = fun z : ℂ ↦
        (1 / (4 * (π : ℂ) * I)) *
          (Complex.exp ((2 * (π : ℂ) * I) * z) - Complex.exp (-(2 * (π : ℂ) * I) * z)) := by
      ext z
      rw [periodicNormalizerC_def, Complex.sin]
      have h1 : -(2 * (π : ℂ) * z) * I = -(2 * (π : ℂ) * I) * z := by ring
      have h2 : (2 * (π : ℂ) * z) * I = (2 * (π : ℂ) * I) * z := by ring
      rw [h1, h2]
      have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi0, Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hrew]
    exact ((TauCeti.orderLE_cexp_mul (2 * (π : ℂ) * I)).sub
      (TauCeti.orderLE_cexp_mul (-(2 * (π : ℂ) * I)))).const_mul _
  have h2 : TauCeti.OrderLE (fun z : ℂ ↦ 1 + Complex.log q * periodicNormalizerC z) 1 :=
    (TauCeti.orderLE_const 1 1).add (hS1.const_mul (Complex.log q))
  have hfun : sharpCorrector q = fun z ↦
      ((q - 1) * q * q ^ (-z)) * (1 + Complex.log q * periodicNormalizerC z) :=
    funext (sharpCorrector_def q)
  rw [hfun]
  exact h1.mul h2

/-- Growth order $\le 1$ of `sharpIndicator q` for `1 < ‖q‖` (`lem:fsharp-growth-corrected`). -/
theorem orderLE_sharpIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    TauCeti.OrderLE (sharpIndicator q) 1 := by
  obtain ⟨hq0, _⟩ := ne_zero_of_one_lt_norm_pn hq
  have hfun : sharpIndicator q = fun z ↦ fejerSum q z - sharpCorrector q z :=
    funext (sharpIndicator_def q)
  rw [hfun]
  exact (orderLE_fejerSum hq).sub (orderLE_sharpCorrector hq0)

/-- Finite order of `sharpIndicator q` for `1 < ‖q‖`. -/
theorem isFiniteOrder_sharpIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    TauCeti.IsFiniteOrder (sharpIndicator q) :=
  (orderLE_sharpIndicator hq).isFiniteOrder

/-- Exponential type of `sharpIndicator q` for `1 < ‖q‖`. -/
theorem isExponentialType1_sharpIndicator {q : ℂ} (hq : 1 < ‖q‖) :
    Complex.IsExponentialType1 (sharpIndicator q) := by
  obtain ⟨hq0, hq1⟩ := ne_zero_of_one_lt_norm_pn hq
  rw [Complex.isExponentialType1_def]
  let C₁ : ℝ := ‖q - 1‖ / (‖q‖ - 1)
  let C₂ : ℝ := ‖(q - 1) * q‖ * (1 + ‖Complex.log q‖ / (2 * π))
  let T : ℝ := 2 * π + ‖Complex.log q‖ + 1
  have hC₁ : 0 < C₁ := div_pos (norm_pos_iff.mpr hq1) (by linarith)
  have hT : 0 < T := by positivity
  refine ⟨differentiable_sharpIndicator hq, C₁ + C₂, by positivity, T, hT, fun z ↦ ?_⟩
  rw [sharpIndicator_def]
  have hsum : ‖fejerSum q z‖ ≤ C₁ * Real.exp (T * ‖z‖) := by
    refine (norm_fejerSum_le_exp_im hq z).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le
    calc 2 * π * |z.im| ≤ 2 * π * ‖z‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity)
      _ ≤ T * ‖z‖ := mul_le_mul_of_nonneg_right
            (by dsimp [T]; linarith [norm_nonneg (Complex.log q)]) (norm_nonneg z)
  have hcorr : ‖sharpCorrector q z‖ ≤ C₂ * Real.exp (T * ‖z‖) := by
    rw [sharpCorrector_def, norm_mul]
    have hpow : ‖(q - 1) * q * q ^ (-z)‖ ≤ ‖(q - 1) * q‖ * Real.exp (‖Complex.log q‖ * ‖z‖) := by
      rw [norm_mul, Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      calc (Complex.log q * -z).re ≤ ‖Complex.log q * -z‖ := Complex.re_le_norm _
        _ = ‖Complex.log q‖ * ‖z‖ := by rw [norm_mul, norm_neg]
    have hbr : ‖1 + Complex.log q * periodicNormalizerC z‖ ≤
        (1 + ‖Complex.log q‖ / (2 * π)) * Real.exp (2 * π * ‖z‖) := by
      have hcosh : Real.cosh (2 * π * |z.im|) ≤ Real.exp (2 * π * ‖z‖) := by
        have hnonneg : 0 ≤ 2 * π * |z.im| := by positivity
        rw [Real.cosh_eq]
        have hneg : Real.exp (-(2 * π * |z.im|)) ≤ Real.exp (2 * π * |z.im|) :=
          Real.exp_le_exp.mpr (by linarith)
        have him : Real.exp (2 * π * |z.im|) ≤ Real.exp (2 * π * ‖z‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity))
        linarith
      have hexp1 : 1 ≤ Real.exp (2 * π * ‖z‖) := Real.one_le_exp (by positivity)
      have hdiv : Real.cosh (2 * π * |z.im|) / (2 * π) ≤ Real.exp (2 * π * ‖z‖) / (2 * π) :=
        div_le_div_of_nonneg_right hcosh (by positivity)
      calc ‖1 + Complex.log q * periodicNormalizerC z‖
        _ ≤ ‖(1 : ℂ)‖ + ‖Complex.log q * periodicNormalizerC z‖ := norm_add_le _ _
        _ = 1 + ‖Complex.log q‖ * ‖periodicNormalizerC z‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖Complex.log q‖ * (Real.cosh (2 * π * |z.im|) / (2 * π)) := by
              gcongr; exact norm_periodicNormalizerC_le z
        _ ≤ 1 * Real.exp (2 * π * ‖z‖) +
              ‖Complex.log q‖ * (Real.exp (2 * π * ‖z‖) / (2 * π)) :=
              add_le_add (by linarith) (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _))
        _ = (1 + ‖Complex.log q‖ / (2 * π)) * Real.exp (2 * π * ‖z‖) := by ring
    calc ‖(q - 1) * q * q ^ (-z)‖ * ‖1 + Complex.log q * periodicNormalizerC z‖
      _ ≤ (‖(q - 1) * q‖ * Real.exp (‖Complex.log q‖ * ‖z‖)) *
            ((1 + ‖Complex.log q‖ / (2 * π)) * Real.exp (2 * π * ‖z‖)) :=
            mul_le_mul hpow hbr (norm_nonneg _) (by positivity)
      _ = C₂ * (Real.exp (‖Complex.log q‖ * ‖z‖) * Real.exp (2 * π * ‖z‖)) := by
            dsimp [C₂]; ring
      _ = C₂ * Real.exp ((2 * π + ‖Complex.log q‖) * ‖z‖) := by
            rw [← Real.exp_add]; congr 2; ring
      _ ≤ C₂ * Real.exp (T * ‖z‖) := by
            gcongr; dsimp [T]; linarith [norm_nonneg z]
  exact (norm_sub_le _ _).trans (by linarith [add_le_add hsum hcorr])

/-! ### Integer Values, Tangent Matching, and Prime Anchors (`lem:int-tangent`, `lem:int-values`) -/

/-- Exact evaluation of `sharpCorrector` at integers: $C_{\sin}(m, q) = (q - 1) q \cdot q^{-m}$. -/
@[simp] theorem sharpCorrector_intCast (q : ℂ) (m : ℤ) :
    sharpCorrector q (m : ℂ) = (q - 1) * q * q ^ (-(m : ℂ)) := by
  simp [sharpCorrector_def]

/-- Integer matching (`lem:int-tangent`): $\mathfrak{F}^{\sharp}(m, q) = \mathfrak{F}(m, q)$ at
every $m \in \mathbb{Z}$ and $q \in \mathbb{C}$. -/
@[simp] theorem sharpIndicator_intCast (q : ℂ) (m : ℤ) :
    sharpIndicator q (m : ℂ) = primeIndicator q (m : ℂ) := by
  simp [sharpIndicator_def, primeIndicator_def]

/-- Integer matching at natural numbers: $\mathfrak{F}^{\sharp}(n, q) = \mathfrak{F}(n, q)$. -/
@[simp] theorem sharpIndicator_natCast (q : ℂ) (n : ℕ) :
    sharpIndicator q (n : ℂ) = primeIndicator q (n : ℂ) := by
  simpa using sharpIndicator_intCast q (n : ℤ)

/-- Real integer matching: $\mathfrak{F}^{\sharp}(m, q) = \mathfrak{F}(m, q)$ for all
$q \in \mathbb{R}$, $m \in \mathbb{Z}$. -/
@[simp] theorem sharpIndicatorReal_intCast (q : ℝ) (m : ℤ) :
    sharpIndicatorReal q (m : ℝ) = primeIndicatorReal q (m : ℝ) := by
  simp [sharpIndicatorReal_def, primeIndicatorReal_def]

/-- Real integer matching at natural numbers. -/
@[simp] theorem sharpIndicatorReal_natCast (q : ℝ) (n : ℕ) :
    sharpIndicatorReal q (n : ℝ) = primeIndicatorReal q (n : ℝ) := by
  simpa using sharpIndicatorReal_intCast q (n : ℤ)

/-- Prime anchor (`cor:prime-anchors`):
$\mathfrak{F}^{\sharp}(p, q) = 0$ for every prime $p$ and $q \in \mathbb{C}$. -/
theorem sharpIndicator_eq_zero_of_prime (q : ℂ) {p : ℕ} (hp : p.Prime) :
    sharpIndicator q (p : ℂ) = 0 := by
  rw [sharpIndicator_natCast, primeIndicator_eq_zero_of_prime q hp]

/-- Real prime anchor (`cor:prime-anchors`): $\mathfrak{F}^{\sharp}(p, q) = 0$ for real $q > 1$
and prime $p$. -/
theorem sharpIndicatorReal_eq_zero_of_prime {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) :
    sharpIndicatorReal q (p : ℝ) = 0 := by
  rw [sharpIndicatorReal_natCast, primeIndicatorReal_eq_zero_of_prime hq hp]

/-- Real composite positivity (`cor:prime-anchors`): $\mathfrak{F}^{\sharp}(m, q) > 0$ for real
$q > 1$ and composite $m \ge 2$. -/
theorem sharpIndicatorReal_pos_of_composite {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 2 ≤ m)
    (hnp : ¬ m.Prime) : 0 < sharpIndicatorReal q (m : ℝ) := by
  rw [sharpIndicatorReal_natCast]
  exact primeIndicatorReal_pos_of_composite hq hm hnp

/-- Integer prime-zero characterization for `sharpIndicatorReal` (`thm:real-zero-structure` (1)). -/
theorem sharpIndicatorReal_eq_zero_iff_prime {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 2 ≤ m) :
    sharpIndicatorReal q (m : ℝ) = 0 ↔ m.Prime := by
  rw [sharpIndicatorReal_natCast]
  exact primeIndicatorReal_eq_zero_iff_prime hq hm

private lemma norm_deriv_fejerTerm_le (z : ℂ) (i : ℕ) :
    ‖deriv (fun w ↦ fejerTerm w i) z‖ ≤ 2 * π * Real.cosh (2 * π * |z.im|) := by
  rcases le_or_gt i 1 with hi1 | hi2
  · interval_cases i
    · have h0 : (fun w : ℂ ↦ fejerTerm w 0) = fun _ ↦ 0 := funext fun w ↦ by simp
      rw [h0, deriv_const, norm_zero]; positivity
    · have h1 : (fun w : ℂ ↦ fejerTerm w 1) = fun _ ↦ 1 := funext fun w ↦ by simp
      rw [h1, deriv_const, norm_zero]; positivity
  · have hi1 : 1 ≤ i := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    let c : ℕ → ℂ := fun k ↦ 2 * (π : ℂ) * (k : ℂ) / (i : ℂ)
    let g : ℕ → ℂ → ℂ := fun k w ↦
      (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (c k * w)
    have hfun : (fun w ↦ fejerTerm w i) = fun w ↦
        (1 / (i : ℂ)) + (2 / (i : ℂ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1), g k w := by
      ext w
      rw [fejerTerm_def, fejerKernel_eq_cosine_sum w hi1]
      have hsum : ∑ k ∈ Finset.Icc 1 (i - 1), g k w = ∑ k ∈ Finset.Icc 1 (i - 1),
          (((i - k : ℕ) : ℝ) : ℂ) * Complex.cos (2 * (π : ℂ) * (k : ℂ) * w / (i : ℂ)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [g, c]
          rw [show 2 * (π : ℂ) * (k : ℂ) / (i : ℂ) * w =
            2 * (π : ℂ) * (k : ℂ) * w / (i : ℂ) by ring]
      rw [hsum]
      have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi0]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; ring
    have hg_hd : ∀ k ∈ Finset.Icc 1 (i - 1),
        HasDerivAt (g k) (-(((i - k : ℕ) : ℝ) : ℂ) * c k * Complex.sin (c k * z)) z :=
      fun k _ ↦ by
        have hl : HasDerivAt (fun w : ℂ ↦ c k * w) (c k) z := by
          simpa using (hasDerivAt_id' z).const_mul (c k)
        have hcos : HasDerivAt (fun w : ℂ ↦ Complex.cos (c k * w))
            (-Complex.sin (c k * z) * c k) z :=
          (Complex.hasDerivAt_cos (c k * z)).comp z hl
        have hmul := hcos.const_mul ((((i - k : ℕ) : ℝ) : ℂ))
        exact hmul.congr_deriv (by ring)
    have hsum_hd : HasDerivAt (fun w ↦ ∑ k ∈ Finset.Icc 1 (i - 1), g k w)
        (∑ k ∈ Finset.Icc 1 (i - 1),
          -(((i - k : ℕ) : ℝ) : ℂ) * c k * Complex.sin (c k * z)) z :=
      HasDerivAt.fun_sum fun k hk ↦ hg_hd k hk
    have hft_hd : HasDerivAt (fun w ↦ fejerTerm w i)
        ((2 / (i : ℂ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1),
          -(((i - k : ℕ) : ℝ) : ℂ) * c k * Complex.sin (c k * z)) z := by
      rw [hfun]
      simpa using (hasDerivAt_const z (1 / (i : ℂ))).fun_add
        (hsum_hd.const_mul (2 / (i : ℂ) ^ 2))
    rw [hft_hd.deriv, norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hterm_le : ∀ k ∈ Finset.Icc 1 (i - 1),
        ‖-(((i - k : ℕ) : ℝ) : ℂ) * c k * Complex.sin (c k * z)‖ ≤
          ((i - k : ℕ) : ℝ) * (2 * π) * Real.cosh (2 * π * |z.im|) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hc_le : ‖c k‖ ≤ 2 * π := by
        dsimp [c]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast, Complex.norm_natCast]
        have hk_le : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : k ≤ i)
        calc 2 * π * (k : ℝ) / (i : ℝ) ≤ 2 * π * (i : ℝ) / (i : ℝ) := by gcongr
          _ = 2 * π := by field_simp [hi_pos.ne']
      have hsin_le : ‖Complex.sin (c k * z)‖ ≤ Real.cosh (2 * π * |z.im|) := by
        refine (PaperLib.Complex.norm_sin_le_cosh_im _).trans ?_
        have him : (c k * z).im = (2 * π * (k : ℝ) / (i : ℝ)) * z.im := by
          have h : c k = ((2 * π * (k : ℝ) / (i : ℝ) : ℝ) : ℂ) := by
            dsimp [c]; push_cast; rfl
          rw [h, Complex.im_ofReal_mul]
        rw [him, Real.cosh_le_cosh, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ 2 * π * (k : ℝ) / (i : ℝ) by positivity),
          abs_of_nonneg (show 0 ≤ 2 * π by positivity), abs_abs]
        have hratio : 2 * π * (k : ℝ) / (i : ℝ) ≤ 2 * π := by
          rw [div_le_iff₀ hi_pos]
          have hk_le : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : k ≤ i)
          nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      calc ((i - k : ℕ) : ℝ) * ‖c k‖ * ‖Complex.sin (c k * z)‖
        _ ≤ ((i - k : ℕ) : ℝ) * (2 * π) * Real.cosh (2 * π * |z.im|) := by gcongr
    have hsum_bd : ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 / 2 := by
      have h2 : ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) = ∑ k ∈ Finset.Icc 1 (i - 1), k :=
        Finset.sum_nbij' (fun k ↦ i - k) (fun k ↦ i - k)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
          (fun _ _ ↦ rfl)
      have hadd : 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k) = i * (i - 1) := by
        calc 2 * ∑ k ∈ Finset.Icc 1 (i - 1), (i - k)
          _ = ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k) + k) := by
                rw [two_mul, Finset.sum_add_distrib]; nth_rw 2 [h2]
          _ = ∑ _ ∈ Finset.Icc 1 (i - 1), i :=
                Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
          _ = (i - 1) * i := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul,
                  show i - 1 + 1 - 1 = i - 1 by omega]
          _ = i * (i - 1) := by ring
      have hcast2 : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ) =
          (i : ℝ) * ((i - 1 : ℕ) : ℝ) := by exact_mod_cast hadd
      have hle : (i : ℝ) * ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) ^ 2 := by
        rw [Nat.cast_sub hi1]; nlinarith
      linarith
    calc (2 / (i : ℝ) ^ 2) * ‖∑ k ∈ Finset.Icc 1 (i - 1),
            -(((i - k : ℕ) : ℝ) : ℂ) * c k * Complex.sin (c k * z)‖
      _ ≤ (2 / (i : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (i - 1),
            ((i - k : ℕ) : ℝ) * (2 * π) * Real.cosh (2 * π * |z.im|) := by
            gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = (2 / (i : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 (i - 1), ((i - k : ℕ) : ℝ)) *
            (2 * π) * Real.cosh (2 * π * |z.im|) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (2 / (i : ℝ) ^ 2) * ((i : ℝ) ^ 2 / 2) * (2 * π) * Real.cosh (2 * π * |z.im|) := by
            gcongr
      _ = 2 * π * Real.cosh (2 * π * |z.im|) := by field_simp [hi_pos.ne']

private lemma hasDerivAt_fejerTerm_intCast (i : ℕ) (m : ℤ) :
    HasDerivAt (fun w ↦ fejerTerm w i) 0 (m : ℂ) := by
  have hr := ((contDiff_phiReal i (n := 1)).differentiable (by decide) (m : ℝ)).hasDerivAt
  rw [deriv_phiReal_intCast] at hr
  have hg_real : HasDerivAt (fun t : ℝ ↦ (phiReal t i : ℂ)) 0 (m : ℝ) := by
    simpa using hr.ofReal_comp
  have hc_real : HasDerivAt (fun t : ℝ ↦ fejerTerm (t : ℂ) i) 0 (m : ℝ) :=
    hg_real.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (ofReal_phiReal t i).symm)
  have hdiff : DifferentiableAt ℂ (fun w ↦ fejerTerm w i) ((m : ℝ) : ℂ) :=
    (differentiable_fejerTerm i) ((m : ℝ) : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ fejerTerm (t : ℂ) i)
      (deriv (fun w ↦ fejerTerm w i) ((m : ℝ) : ℂ)) (m : ℝ) :=
    hdiff.hasDerivAt.comp_ofReal
  have hderiv_eq : deriv (fun w ↦ fejerTerm w i) ((m : ℝ) : ℂ) = 0 := hcomp.unique hc_real
  have hm_cast : (((m : ℝ) : ℂ)) = (m : ℂ) := by simp
  rw [← hm_cast, ← hderiv_eq]
  exact hdiff.hasDerivAt

/-- At every integer $m \in \mathbb{Z}$, the complex derivative of `fejerSum q` vanishes for
`|q| > 1`: $\mathfrak{S}'(m, q) = 0$. -/
theorem hasDerivAt_fejerSum_intCast {q : ℂ} (hq : 1 < ‖q‖) (m : ℤ) :
    HasDerivAt (fejerSum q) 0 (m : ℂ) := by
  let U : Set ℂ := Metric.ball (m : ℂ) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hmU : (m : ℂ) ∈ U := Metric.mem_ball_self zero_lt_one
  let g : ℕ → ℂ → ℂ := fun i w ↦ primeWeight q i * fejerTerm w i
  let g' : ℕ → ℂ → ℂ := fun i w ↦ primeWeight q i * deriv (fun t ↦ fejerTerm t i) w
  let R : ℝ := 1
  let u : ℕ → ℝ := fun i ↦ ‖primeWeight q i‖ * (2 * π * Real.cosh (2 * π * R))
  have hu : Summable u :=
    ((summable_norm_iff_succ (primeWeight q)).mp (summable_norm_primeWeight_succ hq)).mul_right _
  have hg : ∀ i w, w ∈ U → HasDerivAt (g i) (g' i w) w := fun i w _ ↦ by
    dsimp [g, g']
    exact ((differentiable_fejerTerm i) w).hasDerivAt.const_mul (primeWeight q i)
  have hg' : ∀ i w, w ∈ U → ‖g' i w‖ ≤ u i := fun i w hw ↦ by
    dsimp [g', u]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_deriv_fejerTerm_le w i).trans ?_) (norm_nonneg _)
    have hw_im : |w.im| ≤ R := by
      have hdist : |w.im| = |(w - (m : ℂ)).im| := by simp
      calc |w.im| = |(w - (m : ℂ)).im| := hdist
        _ ≤ ‖w - (m : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ R := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
    have hcosh : Real.cosh (2 * π * |w.im|) ≤ Real.cosh (2 * π * R) := by
      simp only [Real.cosh_le_cosh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_abs, abs_of_pos (show 0 < R from by norm_num)]
      exact mul_le_mul_of_nonneg_left hw_im (by positivity)
    exact mul_le_mul_of_nonneg_left hcosh (by positivity)
  have hg_sum : Summable (fun i ↦ g i (m : ℂ)) := by
    refine ((summable_norm_iff_succ (primeWeight q)).mp
      (summable_norm_primeWeight_succ hq)).of_norm_bounded_eventually ?_
    filter_upwards with i
    dsimp [g]; rw [norm_mul]
    have hft : ‖fejerTerm (m : ℂ) i‖ ≤ 1 := by
      have hm_eq : (m : ℂ) = (((m : ℝ) : ℂ)) := by simp
      rw [hm_eq, ← ofReal_phiReal (m : ℝ) i, Complex.norm_real, Real.norm_eq_abs]
      exact abs_phiReal_le_one _ _
    simpa using mul_le_mul_of_nonneg_left hft (norm_nonneg (primeWeight q i))
  have htsum := hasDerivAt_tsum_of_isPreconnected hu hU_open (convex_ball (m : ℂ) 1).isPreconnected
    hg hg' hmU hg_sum hmU
  have hzero : ∀ i : ℕ, g' i (m : ℂ) = 0 := fun i ↦ by
    dsimp [g']; rw [(hasDerivAt_fejerTerm_intCast i m).deriv, mul_zero]
  simp_rw [hzero, tsum_zero] at htsum
  have hfn : fejerSum q = fun w ↦ ∑' i : ℕ, g i w := funext fun w ↦ by
    rw [fejerSum_eq_fdLift, fdLift_def]
  simpa [hfn] using htsum

/-- At every integer $m \in \mathbb{Z}$, the complex derivative of `sharpCorrector q` vanishes for
`q ≠ 0`. -/
theorem hasDerivAt_sharpCorrector_intCast {q : ℂ} (hq : q ≠ 0) (m : ℤ) :
    HasDerivAt (sharpCorrector q) 0 (m : ℂ) := by
  have hpow : HasDerivAt (fun z : ℂ ↦ q ^ (-z)) (-Complex.log q * q ^ (-(m : ℂ))) (m : ℂ) := by
    have h : HasDerivAt (fun z : ℂ ↦ q ^ (-z)) (q ^ (-(m : ℂ)) * Complex.log q * -1) (m : ℂ) :=
      (hasDerivAt_neg (m : ℂ)).const_cpow (Or.inl hq)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hbr : HasDerivAt (fun z : ℂ ↦ 1 + Complex.log q * periodicNormalizerC z)
      (Complex.log q) (m : ℂ) := by
    have hS := hasDerivAt_periodicNormalizerC (m : ℂ)
    rw [cos_two_mul_int_mul_pi_C] at hS
    simpa using (hasDerivAt_const (m : ℂ) (1 : ℂ)).fun_add (hS.const_mul (Complex.log q))
  have hprod := hpow.fun_mul hbr
  have hm_val : (1 + Complex.log q * periodicNormalizerC (m : ℂ)) = 1 := by simp
  rw [hm_val, mul_one,
    show (-Complex.log q * q ^ (-(m : ℂ)) + q ^ (-(m : ℂ)) * Complex.log q) = 0 by ring] at hprod
  have hfun : sharpCorrector q = fun z ↦
      ((q - 1) * q) * (q ^ (-z) * (1 + Complex.log q * periodicNormalizerC z)) :=
    funext fun z ↦ by rw [sharpCorrector_def]; ring
  rw [hfun]
  simpa using hprod.const_mul ((q - 1) * q)

/-- Tangent matching (`lem:int-tangent` and Remark on $q = -Q$): for every complex $q$ with
`|q| > 1` and every integer $m \in \mathbb{Z}$, $\mathfrak{F}^{\sharp}'(m, q) = 0$. -/
theorem hasDerivAt_sharpIndicator_intCast {q : ℂ} (hq : 1 < ‖q‖) (m : ℤ) :
    HasDerivAt (sharpIndicator q) 0 (m : ℂ) := by
  obtain ⟨hq0, _⟩ := ne_zero_of_one_lt_norm_pn hq
  have hfun : sharpIndicator q = fun z ↦ fejerSum q z - sharpCorrector q z :=
    funext (sharpIndicator_def q)
  rw [hfun]
  simpa using (hasDerivAt_fejerSum_intCast hq m).fun_sub (hasDerivAt_sharpCorrector_intCast hq0 m)

/-- Vanishing complex derivative of `sharpIndicator q` at every integer $m \in \mathbb{Z}$. -/
@[simp] theorem deriv_sharpIndicator_intCast {q : ℂ} (hq : 1 < ‖q‖) (m : ℤ) :
    deriv (sharpIndicator q) (m : ℂ) = 0 :=
  (hasDerivAt_sharpIndicator_intCast hq m).deriv

/-- Real tangent matching (`lem:int-tangent`, `lem:int-values`): for every real $q > 1$ and
integer $m \in \mathbb{Z}$, `HasDerivAt (sharpIndicatorReal q) 0 m`. -/
theorem hasDerivAt_sharpIndicatorReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    HasDerivAt (sharpIndicatorReal q) 0 (m : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq
  have hm_cast : (m : ℂ) = (((m : ℝ) : ℂ)) := by simp
  have hd : HasDerivAt (sharpIndicator (q : ℂ)) 0 ((m : ℝ) : ℂ) := by
    rw [← hm_cast]; exact hasDerivAt_sharpIndicator_intCast hq1 m
  have hc : HasDerivAt (fun x : ℝ ↦ sharpIndicator (q : ℂ) (x : ℂ)) 0 (m : ℝ) := hd.comp_ofReal
  have hbridge : (fun x : ℝ ↦ (sharpIndicatorReal q x : ℂ)) =
      fun x : ℝ ↦ sharpIndicator (q : ℂ) (x : ℂ) := funext (ofReal_sharpIndicatorReal hq)
  rw [← hbridge] at hc
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (m : ℝ) hc
  simpa [Function.comp_def] using hre

/-- Vanishing real derivative of `sharpIndicatorReal q` at every integer $m \in \mathbb{Z}$. -/
@[simp] theorem deriv_sharpIndicatorReal_intCast {q : ℝ} (hq : 1 < q) (m : ℤ) :
    deriv (sharpIndicatorReal q) (m : ℝ) = 0 :=
  (hasDerivAt_sharpIndicatorReal_intCast hq m).deriv

/-! ### Global Bounds for the Periodic Corrector (`lem:corrector-deriv-bounds`) -/

/-- Exact exponential bound eq. `eq:corrector-exp-bound`:
$q^{-x} \exp((\log q) S_1(x)) \le q^{-x} q^{1/(2\pi)}$ for $q > 1$ and $x \in \mathbb{R}$. -/
theorem rpow_neg_mul_exp_periodicNormalizer_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    q ^ (-x) * Real.exp (Real.log q * periodicNormalizer x) ≤ q ^ (-x) * q ^ (1 / (2 * π)) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  have hS1 : periodicNormalizer x ≤ 1 / (2 * π) :=
    le_trans (le_abs_self _) (abs_periodicNormalizer_le x)
  have hexp : Real.exp (Real.log q * periodicNormalizer x) ≤ q ^ (1 / (2 * π)) := by
    rw [Real.rpow_def_of_pos hq0]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS1 hlog)
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hq0.le _)

/-- First bound of `lem:corrector-deriv-bounds`:
$|q^{-x}(1 + (\log q) S_1(x))| \le q^{-x} \Lambda_{\sin}(q)$ for $q > 1$. -/
theorem abs_correctorUnitReal_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |q ^ (-x) * (1 + Real.log q * periodicNormalizer x)| ≤ q ^ (-x) * LambdaSin q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hq0.le _)
  calc |1 + Real.log q * periodicNormalizer x|
    _ ≤ |1| + |Real.log q * periodicNormalizer x| := abs_add_le _ _
    _ = 1 + Real.log q * |periodicNormalizer x| := by rw [abs_one, abs_mul, abs_of_nonneg hlog]
    _ ≤ 1 + Real.log q * (1 / (2 * π)) := by gcongr; exact abs_periodicNormalizer_le x
    _ = LambdaSin q := by rw [LambdaSin_def]; ring

private lemma rpow_neg_contDiff {q : ℝ} (hq : 0 < q) {n : ℕ∞} :
    ContDiff ℝ n (fun t : ℝ ↦ q ^ (-t)) := by
  have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
    ext t; rw [Real.rpow_def_of_pos hq]; ring_nf
  rw [h]; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma rpow_neg_iteratedDeriv {q : ℝ} (hq : 0 < q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ q ^ (-t)) x = (-Real.log q) ^ n * q ^ (-x) := by
  have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
    ext t; rw [Real.rpow_def_of_pos hq]; ring_nf
  rw [h, congrFun (iteratedDeriv_exp_const_mul n (-Real.log q)) x]
  congr 1; rw [Real.rpow_def_of_pos hq]; ring_nf

/-- Second bound of `lem:corrector-deriv-bounds`:
$|\frac{d}{dx}(q^{-x}(1 + (\log q) S_1(x)))| \le q^{-x} (\log q) (1 + \Lambda_{\sin}(q))$
for $q > 1$. -/
theorem abs_deriv_correctorUnitReal_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |deriv (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤
      q ^ (-x) * Real.log q * (1 + LambdaSin q) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  have hpow : HasDerivAt (fun t : ℝ ↦ q ^ (-t)) (-Real.log q * q ^ (-x)) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_neg x).const_rpow hq0
  have hbr : HasDerivAt (fun t : ℝ ↦ 1 + Real.log q * periodicNormalizer t)
      (Real.log q * Real.cos (2 * π * x)) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add
      ((hasDerivAt_periodicNormalizer x).const_mul (Real.log q))
  have hprod := (hpow.fun_mul hbr).deriv
  rw [hprod]
  have hid : (-Real.log q * q ^ (-x)) * (1 + Real.log q * periodicNormalizer x) +
      q ^ (-x) * (Real.log q * Real.cos (2 * π * x)) =
      -(Real.log q * (q ^ (-x) * (1 + Real.log q * periodicNormalizer x))) +
        q ^ (-x) * Real.log q * Real.cos (2 * π * x) := by ring
  rw [hid]
  have hb1 : |-(Real.log q * (q ^ (-x) * (1 + Real.log q * periodicNormalizer x)))| ≤
      q ^ (-x) * Real.log q * LambdaSin q := by
    rw [abs_neg, abs_mul, abs_of_nonneg hlog]
    calc Real.log q * |q ^ (-x) * (1 + Real.log q * periodicNormalizer x)|
      _ ≤ Real.log q * (q ^ (-x) * LambdaSin q) :=
            mul_le_mul_of_nonneg_left (abs_correctorUnitReal_le hq x) hlog
      _ = q ^ (-x) * Real.log q * LambdaSin q := by ring
  have hb2 : |q ^ (-x) * Real.log q * Real.cos (2 * π * x)| ≤ q ^ (-x) * Real.log q := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) hlog)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hq0.le _) hlog)
      (Real.abs_cos_le_one _)
  calc |-(Real.log q * (q ^ (-x) * (1 + Real.log q * periodicNormalizer x))) +
          q ^ (-x) * Real.log q * Real.cos (2 * π * x)|
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ q ^ (-x) * Real.log q * LambdaSin q + q ^ (-x) * Real.log q := add_le_add hb1 hb2
    _ = q ^ (-x) * Real.log q * (1 + LambdaSin q) := by ring

/-- Third bound of `lem:corrector-deriv-bounds`:
$|\frac{d^2}{dx^2}(q^{-x}(1 + (\log q) S_1(x)))| \le
q^{-x}\bigl(\frac{(\log q)^3}{2\pi} + 3(\log q)^2 + 2\pi\log q\bigr)$ for $q > 1$. -/
theorem abs_iteratedDeriv_two_correctorUnitReal_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |iteratedDeriv 2 (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤
      q ^ (-x) * ((Real.log q) ^ 3 / (2 * π) + 3 * (Real.log q) ^ 2 + 2 * π * Real.log q) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  let f : ℝ → ℝ := fun t ↦ q ^ (-t)
  let g : ℝ → ℝ := fun t ↦ 1 + Real.log q * periodicNormalizer t
  have hf_cd : ContDiffAt ℝ 2 f x := (rpow_neg_contDiff hq0).contDiffAt
  have hg_cd : ContDiffAt ℝ 2 g x :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt))
  change |iteratedDeriv 2 (fun t ↦ f t * g t) x| ≤ _
  rw [iteratedDeriv_fun_mul hf_cd hg_cd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hf0 : iteratedDeriv 0 f x = q ^ (-x) := by simp [f]
  have hf1 : iteratedDeriv 1 f x = -Real.log q * q ^ (-x) := by
    simpa [f] using rpow_neg_iteratedDeriv hq0 1 x
  have hf2 : iteratedDeriv 2 f x = (Real.log q) ^ 2 * q ^ (-x) := by
    simpa [f] using rpow_neg_iteratedDeriv hq0 2 x
  have hg0 : iteratedDeriv 0 g x = 1 + Real.log q * periodicNormalizer x := by simp [g]
  have hg1 : iteratedDeriv 1 g x = Real.log q * deriv periodicNormalizer x := by
    rw [iteratedDeriv_one]
    change deriv (fun t ↦ 1 + Real.log q * periodicNormalizer t) x = _
    rw [deriv_const_add, deriv_const_mul _
      (hasDerivAt_periodicNormalizer x).differentiableAt]
  have hg2 : iteratedDeriv 2 g x = Real.log q * iteratedDeriv 2 periodicNormalizer x := by
    have hfun : g = (fun _ ↦ 1) + fun t ↦ Real.log q * periodicNormalizer t := rfl
    rw [hfun, iteratedDeriv_add contDiffAt_const
      (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt), iteratedDeriv_const,
      ite_eq_right (by decide : 2 ≠ 0), zero_add, iteratedDeriv_const_mul_field]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right,
    show (2 : ℕ).choose 2 = 1 by decide, Nat.cast_ofNat, hf0, hf1, hf2, hg0, hg1, hg2]
  have hb0 : |(Real.log q) ^ 2 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x)| ≤
      q ^ (-x) * ((Real.log q) ^ 2 * (1 + Real.log q / (2 * π))) := by
    rw [show (Real.log q) ^ 2 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x) =
      (Real.log q) ^ 2 * (q ^ (-x) * (1 + Real.log q * periodicNormalizer x)) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (Real.log q) ^ 2 * |q ^ (-x) * (1 + Real.log q * periodicNormalizer x)|
      _ ≤ (Real.log q) ^ 2 * (q ^ (-x) * LambdaSin q) :=
            mul_le_mul_of_nonneg_left (abs_correctorUnitReal_le hq x) (sq_nonneg _)
      _ = q ^ (-x) * ((Real.log q) ^ 2 * (1 + Real.log q / (2 * π))) := by
            rw [LambdaSin_def]; ring
  have hb1 : |(2 : ℝ) * (-Real.log q * q ^ (-x)) * (Real.log q * deriv periodicNormalizer x)| ≤
      q ^ (-x) * (2 * (Real.log q) ^ 2) := by
    rw [show (2 : ℝ) * (-Real.log q * q ^ (-x)) * (Real.log q * deriv periodicNormalizer x) =
      -(q ^ (-x) * (2 * (Real.log q) ^ 2)) * deriv periodicNormalizer x by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_deriv_periodicNormalizer_le x).1
  have hb2 : |q ^ (-x) * (Real.log q * iteratedDeriv 2 periodicNormalizer x)| ≤
      q ^ (-x) * (2 * π * Real.log q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0.le _), abs_of_nonneg hlog]
    calc q ^ (-x) * (Real.log q * |iteratedDeriv 2 periodicNormalizer x|)
      _ ≤ q ^ (-x) * (Real.log q * (2 * π)) := by
            gcongr; exact (abs_deriv_periodicNormalizer_le x).2.1
      _ = q ^ (-x) * (2 * π * Real.log q) := by ring
  set s0 := (Real.log q) ^ 2 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x)
  set s1 := (2 : ℝ) * (-Real.log q * q ^ (-x)) * (Real.log q * deriv periodicNormalizer x)
  set s2 := q ^ (-x) * (Real.log q * iteratedDeriv 2 periodicNormalizer x)
  calc |s2 + s1 + s0|
    _ ≤ |s2 + s1| + |s0| := abs_add_le _ _
    _ ≤ (|s2| + |s1|) + |s0| := by gcongr; exact abs_add_le _ _
    _ ≤ (q ^ (-x) * (2 * π * Real.log q) + q ^ (-x) * (2 * (Real.log q) ^ 2)) +
          q ^ (-x) * ((Real.log q) ^ 2 * (1 + Real.log q / (2 * π))) :=
          add_le_add (add_le_add hb2 hb1) hb0
    _ = q ^ (-x) * ((Real.log q) ^ 3 / (2 * π) + 3 * (Real.log q) ^ 2 + 2 * π * Real.log q) := by
          ring

/-- Third-derivative bound for the periodic corrector (`def:delta-sin-explicit`):
$|\frac{d^3}{dx^3}(q^{-x}(1 + (\log q) S_1(x)))| \le
q^{-x}\bigl((\log q)^3 (4 + \frac{\log q}{2\pi}) + 6\pi (\log q)^2 + 4\pi^2 \log q\bigr)$. -/
theorem abs_iteratedDeriv_three_correctorUnitReal_le {q : ℝ} (hq : 1 < q) (x : ℝ) :
    |iteratedDeriv 3 (fun t ↦ q ^ (-t) * (1 + Real.log q * periodicNormalizer t)) x| ≤
      q ^ (-x) * ((Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
        6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  let f : ℝ → ℝ := fun t ↦ q ^ (-t)
  let g : ℝ → ℝ := fun t ↦ 1 + Real.log q * periodicNormalizer t
  have hf_cd : ContDiffAt ℝ 3 f x := (rpow_neg_contDiff hq0).contDiffAt
  have hg_cd : ContDiffAt ℝ 3 g x :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt))
  change |iteratedDeriv 3 (fun t ↦ f t * g t) x| ≤ _
  rw [iteratedDeriv_fun_mul hf_cd hg_cd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : iteratedDeriv 0 f x = q ^ (-x) := by simp [f]
  have hf1 : iteratedDeriv 1 f x = -Real.log q * q ^ (-x) := by
    simpa [f] using rpow_neg_iteratedDeriv hq0 1 x
  have hf2 : iteratedDeriv 2 f x = (Real.log q) ^ 2 * q ^ (-x) := by
    simpa [f] using rpow_neg_iteratedDeriv hq0 2 x
  have hf3 : iteratedDeriv 3 f x = -(Real.log q) ^ 3 * q ^ (-x) := by
    change iteratedDeriv 3 (fun t ↦ q ^ (-t)) x = _
    rw [rpow_neg_iteratedDeriv hq0 3 x]; ring
  have hg0 : iteratedDeriv 0 g x = 1 + Real.log q * periodicNormalizer x := by simp [g]
  have hg1 : iteratedDeriv 1 g x = Real.log q * deriv periodicNormalizer x := by
    rw [iteratedDeriv_one]
    change deriv (fun t ↦ 1 + Real.log q * periodicNormalizer t) x = _
    rw [deriv_const_add, deriv_const_mul _
      (hasDerivAt_periodicNormalizer x).differentiableAt]
  have hg2 : iteratedDeriv 2 g x = Real.log q * iteratedDeriv 2 periodicNormalizer x := by
    have hfun : g = (fun _ ↦ 1) + fun t ↦ Real.log q * periodicNormalizer t := rfl
    rw [hfun, iteratedDeriv_add contDiffAt_const
      (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt), iteratedDeriv_const,
      ite_eq_right (by decide : 2 ≠ 0), zero_add, iteratedDeriv_const_mul_field]
  have hg3 : iteratedDeriv 3 g x = Real.log q * iteratedDeriv 3 periodicNormalizer x := by
    have hfun : g = (fun _ ↦ 1) + fun t ↦ Real.log q * periodicNormalizer t := rfl
    rw [hfun, iteratedDeriv_add contDiffAt_const
      (contDiffAt_const.mul contDiff_periodicNormalizer.contDiffAt), iteratedDeriv_const,
      ite_eq_right (by decide : 3 ≠ 0), zero_add, iteratedDeriv_const_mul_field]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
    show (3 : ℕ).choose 1 = 3 by decide, show (3 : ℕ).choose 2 = 3 by decide,
    show (3 : ℕ).choose 3 = 1 by decide, Nat.cast_ofNat,
    hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3]
  have hb0 : |-(Real.log q) ^ 3 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x)| ≤
      q ^ (-x) * ((Real.log q) ^ 3 * (1 + Real.log q / (2 * π))) := by
    rw [show -(Real.log q) ^ 3 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x) =
      -((Real.log q) ^ 3 * (q ^ (-x) * (1 + Real.log q * periodicNormalizer x))) by ring,
      abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hlog 3)]
    calc (Real.log q) ^ 3 * |q ^ (-x) * (1 + Real.log q * periodicNormalizer x)|
      _ ≤ (Real.log q) ^ 3 * (q ^ (-x) * LambdaSin q) :=
            mul_le_mul_of_nonneg_left (abs_correctorUnitReal_le hq x) (pow_nonneg hlog 3)
      _ = q ^ (-x) * ((Real.log q) ^ 3 * (1 + Real.log q / (2 * π))) := by
            rw [LambdaSin_def]; ring
  have hb1 : |(3 : ℝ) * ((Real.log q) ^ 2 * q ^ (-x)) *
      (Real.log q * deriv periodicNormalizer x)| ≤ q ^ (-x) * (3 * (Real.log q) ^ 3) := by
    rw [show (3 : ℝ) * ((Real.log q) ^ 2 * q ^ (-x)) * (Real.log q * deriv periodicNormalizer x) =
      (q ^ (-x) * (3 * (Real.log q) ^ 3)) * deriv periodicNormalizer x by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_deriv_periodicNormalizer_le x).1
  have hb2 : |(3 : ℝ) * (-Real.log q * q ^ (-x)) *
      (Real.log q * iteratedDeriv 2 periodicNormalizer x)| ≤
      q ^ (-x) * (6 * π * (Real.log q) ^ 2) := by
    rw [show (3 : ℝ) * (-Real.log q * q ^ (-x)) *
        (Real.log q * iteratedDeriv 2 periodicNormalizer x) =
      -(q ^ (-x) * (3 * (Real.log q) ^ 2)) * iteratedDeriv 2 periodicNormalizer x by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc q ^ (-x) * (3 * (Real.log q) ^ 2) * |iteratedDeriv 2 periodicNormalizer x|
      _ ≤ q ^ (-x) * (3 * (Real.log q) ^ 2) * (2 * π) := by
            gcongr; exact (abs_deriv_periodicNormalizer_le x).2.1
      _ = q ^ (-x) * (6 * π * (Real.log q) ^ 2) := by ring
  have hb3 : |q ^ (-x) * (Real.log q * iteratedDeriv 3 periodicNormalizer x)| ≤
      q ^ (-x) * (4 * π ^ 2 * Real.log q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0.le _), abs_of_nonneg hlog]
    calc q ^ (-x) * (Real.log q * |iteratedDeriv 3 periodicNormalizer x|)
      _ ≤ q ^ (-x) * (Real.log q * (4 * π ^ 2)) := by
            gcongr; exact (abs_deriv_periodicNormalizer_le x).2.2
      _ = q ^ (-x) * (4 * π ^ 2 * Real.log q) := by ring
  set t0 := -(Real.log q) ^ 3 * q ^ (-x) * (1 + Real.log q * periodicNormalizer x)
  set t1 := (3 : ℝ) * ((Real.log q) ^ 2 * q ^ (-x)) * (Real.log q * deriv periodicNormalizer x)
  set t2 := (3 : ℝ) * (-Real.log q * q ^ (-x)) *
    (Real.log q * iteratedDeriv 2 periodicNormalizer x)
  set t3 := q ^ (-x) * (Real.log q * iteratedDeriv 3 periodicNormalizer x)
  calc |t3 + t2 + t1 + t0|
    _ ≤ |t3 + t2 + t1| + |t0| := abs_add_le _ _
    _ ≤ (|t3 + t2| + |t1|) + |t0| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|t3| + |t2|) + |t1|) + |t0| := by gcongr; exact abs_add_le _ _
    _ ≤ ((q ^ (-x) * (4 * π ^ 2 * Real.log q) + q ^ (-x) * (6 * π * (Real.log q) ^ 2)) +
          q ^ (-x) * (3 * (Real.log q) ^ 3)) +
          q ^ (-x) * ((Real.log q) ^ 3 * (1 + Real.log q / (2 * π))) :=
          add_le_add (add_le_add (add_le_add hb3 hb2) hb1) hb0
    _ = q ^ (-x) * ((Real.log q) ^ 3 * (4 + Real.log q / (2 * π)) +
          6 * π * (Real.log q) ^ 2 + 4 * π ^ 2 * Real.log q) := by ring

end Papers.arxiv_2509_12297
